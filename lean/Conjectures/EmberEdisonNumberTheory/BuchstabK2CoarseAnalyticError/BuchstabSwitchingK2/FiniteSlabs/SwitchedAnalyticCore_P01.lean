import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget_P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedRemainder
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.MellinDirichletIdentity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical Topology

open Complex MeasureTheory Set Filter ArithmeticFunction

noncomputable section

theorem modeVolumeX_eq_weightNormalizer (mode : WeightMode) (N : ℝ) :
    modeVolumeX mode N = weightNormalizer mode N := by
  cases mode <;> rfl

theorem prime_triple_unique {q₁ r₁ s₁ q₂ r₂ s₂ : ℕ}
    (hq₁ : q₁.Prime) (hr₁ : r₁.Prime) (hs₁ : s₁.Prime)
    (hq₂ : q₂.Prime) (hr₂ : r₂.Prime) (hs₂ : s₂.Prime)
    (h12 : q₁ < r₁) (h23 : r₁ < s₁) (h12' : q₂ < r₂) (h23' : r₂ < s₂)
    (heq : q₁ * r₁ * s₁ = q₂ * r₂ * s₂) :
    q₁ = q₂ ∧ r₁ = r₂ ∧ s₁ = s₂ := by
  have hdvd_mem : ∀ {p a b c : ℕ}, p.Prime → a.Prime → b.Prime → c.Prime →
      p ∣ a * b * c → p = a ∨ p = b ∨ p = c := by
    intro p a b c hp ha hb hc h
    rcases hp.dvd_mul.mp h with hab | hpc
    · rcases hp.dvd_mul.mp hab with hpa | hpb
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp ha).mp hpa)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hb).mp hpb))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hc).mp hpc))
  have hq₁_mem : q₁ = q₂ ∨ q₁ = r₂ ∨ q₁ = s₂ :=
    hdvd_mem hq₁ hq₂ hr₂ hs₂ (heq ▸ dvd_mul_of_dvd_left (dvd_mul_right q₁ r₁) s₁)
  have hq₂_mem : q₂ = q₁ ∨ q₂ = r₁ ∨ q₂ = s₁ :=
    hdvd_mem hq₂ hq₁ hr₁ hs₁ (heq.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right q₂ r₂) s₂)
  have hq : q₁ = q₂ := by
    rcases hq₁_mem with h | h | h <;> rcases hq₂_mem with h' | h' | h' <;> lia
  subst hq
  have heq2 : r₁ * s₁ = r₂ * s₂ := by
    have hmul : q₁ * (r₁ * s₁) = q₁ * (r₂ * s₂) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hq₁.pos hmul
  have hr₁_mem : r₁ = r₂ ∨ r₁ = s₂ := by
    rcases hr₁.dvd_mul.mp (heq2 ▸ dvd_mul_right r₁ s₁) with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr₁ hr₂).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr₁ hs₂).mp h)
  have hr₂_mem : r₂ = r₁ ∨ r₂ = s₁ := by
    rcases hr₂.dvd_mul.mp (heq2.symm ▸ dvd_mul_right r₂ s₂) with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr₂ hr₁).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr₂ hs₁).mp h)
  have hr : r₁ = r₂ := by
    rcases hr₁_mem with h | h <;> rcases hr₂_mem with h' | h' <;> lia
  subst hr
  have hs : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left hr₁.pos heq2
  exact ⟨rfl, rfl, hs⟩

def oneMedTriples (N : ℕ) (Z Y : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).image
    (fun x => (x.1.1, x.1.2, x.2))).filter fun t =>
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      ¬ t.1 ∣ N ∧ ¬ t.2.1 ∣ N ∧ ¬ t.2.2 ∣ N ∧
      Z < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ Y ∧ Y < (t.2.1 : ℝ) ∧ t.2.1 < t.2.2 ∧
      t.1 * t.2.1 * t.2.2 < N ∧
      (N - t.1 * t.2.1 * t.2.2).Prime ∧ ¬ (N - t.1 * t.2.1 * t.2.2) ∣ N

def zeroMedTriples (N : ℕ) (Y : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (((Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N).image
    (fun x => (x.1.1, x.1.2, x.2))).filter fun t =>
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      ¬ t.1 ∣ N ∧ ¬ t.2.1 ∣ N ∧ ¬ t.2.2 ∣ N ∧
      Y < (t.1 : ℝ) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      t.1 * t.2.1 * t.2.2 < N ∧
      (N - t.1 * t.2.1 * t.2.2).Prime ∧ ¬ (N - t.1 * t.2.1 * t.2.2) ∣ N

lemma mem_oneMedTriples_iff {N : ℕ} {Z Y : ℝ} {t : ℕ × ℕ × ℕ} :
    t ∈ oneMedTriples N Z Y ↔
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      ¬ t.1 ∣ N ∧ ¬ t.2.1 ∣ N ∧ ¬ t.2.2 ∣ N ∧
      Z < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ Y ∧ Y < (t.2.1 : ℝ) ∧ t.2.1 < t.2.2 ∧
      t.1 * t.2.1 * t.2.2 < N ∧
      (N - t.1 * t.2.1 * t.2.2).Prime ∧ ¬ (N - t.1 * t.2.1 * t.2.2) ∣ N := by
  unfold oneMedTriples
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨hq, hr, hs, _, _, _, _, _, _, _, hprod, _, _⟩
  have h1 : t.1 < N :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_right t.1 hr.pos).trans (Nat.le_mul_of_pos_right _ hs.pos)) hprod
  have h2 : t.2.1 < N :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_left t.2.1 hq.pos).trans (Nat.le_mul_of_pos_right _ hs.pos)) hprod
  have h3 : t.2.2 < N :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left t.2.2 (Nat.mul_pos hq.pos hr.pos)) hprod
  exact Finset.mem_image.mpr ⟨((t.1, t.2.1), t.2.2),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩,
      Finset.mem_range.mpr h3⟩, rfl⟩

lemma mem_zeroMedTriples_iff {N : ℕ} {Y : ℝ} {t : ℕ × ℕ × ℕ} :
    t ∈ zeroMedTriples N Y ↔
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      ¬ t.1 ∣ N ∧ ¬ t.2.1 ∣ N ∧ ¬ t.2.2 ∣ N ∧
      Y < (t.1 : ℝ) ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      t.1 * t.2.1 * t.2.2 < N ∧
      (N - t.1 * t.2.1 * t.2.2).Prime ∧ ¬ (N - t.1 * t.2.1 * t.2.2) ∣ N := by
  unfold zeroMedTriples
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨hq, hr, hs, _, _, _, _, _, _, hprod, _, _⟩
  have h1 : t.1 < N :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_right t.1 hr.pos).trans (Nat.le_mul_of_pos_right _ hs.pos)) hprod
  have h2 : t.2.1 < N :=
    lt_of_le_of_lt ((Nat.le_mul_of_pos_left t.2.1 hq.pos).trans (Nat.le_mul_of_pos_right _ hs.pos)) hprod
  have h3 : t.2.2 < N :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left t.2.2 (Nat.mul_pos hq.pos hr.pos)) hprod
  exact Finset.mem_image.mpr ⟨((t.1, t.2.1), t.2.2),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩,
      Finset.mem_range.mpr h3⟩, rfl⟩

lemma oneMedTriples_disjoint_zeroMedTriples (N : ℕ) (Z Y : ℝ) :
    Disjoint (oneMedTriples N Z Y) (zeroMedTriples N Y) := by
  refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
  have hle : (t.1 : ℝ) ≤ Y := (mem_oneMedTriples_iff.mp h1).2.2.2.2.2.2.2.1
  have hgt : Y < (t.1 : ℝ) := (mem_zeroMedTriples_iff.mp h2).2.2.2.2.2.2.1
  linarith

private lemma not_dvd_of_prime_dvd_sub {N p q : ℕ} (hpN : p < N) (hp : p.Prime)
    (hpnd : ¬ p ∣ N) (hq : q.Prime) (hqd : q ∣ N - p) : ¬ q ∣ N := by
  intro hqN
  have hqp : q ∣ p := by
    have hsub : N - (N - p) = p := Nat.sub_sub_self hpN.le
    rw [← hsub]
    exact Nat.dvd_sub hqN hqd
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  exact hpnd (heq ▸ hqN)

theorem switchedTripleSum_eq_triple_sum (mode : WeightMode) (N : ℕ) {Z Y : ℝ} (hZY : Z ≤ Y) :
    switchedTripleSum mode N Z Y =
      (1 / 2 : ℝ) * ∑ t ∈ oneMedTriples N Z Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) +
      ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) := by
  unfold switchedTripleSum
  congr 1
  · congr 1
    symm
    refine Finset.sum_nbij (fun t => N - t.1 * t.2.1 * t.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      rcases mem_oneMedTriples_iff.mp ht with
        ⟨hq, hr, hs, _, _, _, hZq, hqY, hYr, hrs, hprod, hp_pr, hp_nd⟩
      have hpos : 0 < t.1 * t.2.1 * t.2.2 := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos
      rw [Finset.mem_filter, sievedPrimesReal, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨by lia, hp_pr, hp_nd, ?_⟩, ?_⟩
      · intro l hl hlZ hld
        have hsub : N - (N - t.1 * t.2.1 * t.2.2) = t.1 * t.2.1 * t.2.2 := Nat.sub_sub_self hprod.le
        rw [hsub] at hld
        rcases hl.dvd_mul.mp hld with hab | hls
        · rcases hl.dvd_mul.mp hab with hlq | hlr
          · have heq := (Nat.prime_dvd_prime_iff_eq hl hq).mp hlq; subst heq; linarith
          · have heq := (Nat.prime_dvd_prime_iff_eq hl hr).mp hlr; subst heq; linarith
        · have heq := (Nat.prime_dvd_prime_iff_eq hl hs).mp hls; subst heq
          have : (t.2.1 : ℝ) < (t.2.2 : ℝ) := by exact_mod_cast hrs
          linarith
      · refine ⟨t.1, t.2.1, t.2.2, hq, hr, hs, hZq, hqY, hYr, hrs, Nat.sub_sub_self hprod.le⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rcases mem_oneMedTriples_iff.mp ht₁ with ⟨hq₁, hr₁, hs₁, _, _, _, _, hqY₁, hYr₁, hrs₁, hprod₁, _, _⟩
      rcases mem_oneMedTriples_iff.mp ht₂ with ⟨hq₂, hr₂, hs₂, _, _, _, _, hqY₂, hYr₂, hrs₂, hprod₂, _, _⟩
      have hqr₁ : t₁.1 < t₁.2.1 := by exact_mod_cast (lt_of_le_of_lt hqY₁ hYr₁)
      have hqr₂ : t₂.1 < t₂.2.1 := by exact_mod_cast (lt_of_le_of_lt hqY₂ hYr₂)
      have hpeq : t₁.1 * t₁.2.1 * t₁.2.2 = t₂.1 * t₂.2.1 * t₂.2.2 := by lia
      rcases prime_triple_unique hq₁ hr₁ hs₁ hq₂ hr₂ hs₂ hqr₁ hrs₁ hqr₂ hrs₂ hpeq with ⟨h1, h2, h3⟩
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨⟨hpN, hp_pr, hp_nd, _⟩, ⟨q, r, s, hq, hr, hs, hZq, hqY, hYr, hrs, hNp⟩⟩
      have hprod : q * r * s < N := by
        have hp_pos : 0 < p := hp_pr.pos
        lia
      have hsub : N - q * r * s = p := by lia
      have hq_nd : ¬ q ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hq (hNp ▸ dvd_mul_of_dvd_left (dvd_mul_right q r) s)
      have hr_nd : ¬ r ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hr (hNp ▸ dvd_mul_of_dvd_left (dvd_mul_left r q) s)
      have hs_nd : ¬ s ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hs (hNp ▸ dvd_mul_left s (q * r))
      refine ⟨(q, r, s), Finset.mem_coe.mpr (mem_oneMedTriples_iff.mpr ?_), hsub⟩
      exact ⟨hq, hr, hs, hq_nd, hr_nd, hs_nd, hZq, hqY, hYr, hrs, hprod, hsub ▸ hp_pr, hsub ▸ hp_nd⟩
  · symm
    refine Finset.sum_nbij (fun t => N - t.1 * t.2.1 * t.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      rcases mem_zeroMedTriples_iff.mp ht with
        ⟨hq, hr, hs, _, _, _, hYq, hqr, hrs, hprod, hp_pr, hp_nd⟩
      have hpos : 0 < t.1 * t.2.1 * t.2.2 := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos
      rw [Finset.mem_filter, sievedPrimesReal, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨by lia, hp_pr, hp_nd, ?_⟩, ?_⟩
      · intro l hl hlZ hld
        have hsub : N - (N - t.1 * t.2.1 * t.2.2) = t.1 * t.2.1 * t.2.2 := Nat.sub_sub_self hprod.le
        rw [hsub] at hld
        have hqrR : (t.1 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hqr
        have hrsR : (t.2.1 : ℝ) < (t.2.2 : ℝ) := by exact_mod_cast hrs
        rcases hl.dvd_mul.mp hld with hab | hls
        · rcases hl.dvd_mul.mp hab with hlq | hlr
          · have heq := (Nat.prime_dvd_prime_iff_eq hl hq).mp hlq; subst heq; linarith
          · have heq := (Nat.prime_dvd_prime_iff_eq hl hr).mp hlr; subst heq; linarith
        · have heq := (Nat.prime_dvd_prime_iff_eq hl hs).mp hls; subst heq; linarith
      · refine ⟨t.1, t.2.1, t.2.2, hq, hr, hs, hYq, hqr, hrs, Nat.sub_sub_self hprod.le⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rcases mem_zeroMedTriples_iff.mp ht₁ with ⟨hq₁, hr₁, hs₁, _, _, _, _, hqr₁, hrs₁, hprod₁, _, _⟩
      rcases mem_zeroMedTriples_iff.mp ht₂ with ⟨hq₂, hr₂, hs₂, _, _, _, _, hqr₂, hrs₂, hprod₂, _, _⟩
      have hpeq : t₁.1 * t₁.2.1 * t₁.2.2 = t₂.1 * t₂.2.1 * t₂.2.2 := by lia
      rcases prime_triple_unique hq₁ hr₁ hs₁ hq₂ hr₂ hs₂ hqr₁ hrs₁ hqr₂ hrs₂ hpeq with ⟨h1, h2, h3⟩
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨⟨hpN, hp_pr, hp_nd, _⟩, ⟨q, r, s, hq, hr, hs, hYq, hqr, hrs, hNp⟩⟩
      have hprod : q * r * s < N := by
        have hp_pos : 0 < p := hp_pr.pos
        lia
      have hsub : N - q * r * s = p := by lia
      have hq_nd : ¬ q ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hq (hNp ▸ dvd_mul_of_dvd_left (dvd_mul_right q r) s)
      have hr_nd : ¬ r ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hr (hNp ▸ dvd_mul_of_dvd_left (dvd_mul_left r q) s)
      have hs_nd : ¬ s ∣ N :=
        not_dvd_of_prime_dvd_sub hpN hp_pr hp_nd hs (hNp ▸ dvd_mul_left s (q * r))
      refine ⟨(q, r, s), Finset.mem_coe.mpr (mem_zeroMedTriples_iff.mpr ?_), hsub⟩
      exact ⟨hq, hr, hs, hq_nd, hr_nd, hs_nd, hYq, hqr, hrs, hprod, hsub ▸ hp_pr, hsub ▸ hp_nd⟩

def oneMedTriplesIn (N : ℕ) (Z Y Qlo Qhi : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (oneMedTriples N Z Y).filter fun t => Qlo < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ Qhi

def groupTripleSum (mode : WeightMode) (N : ℕ) (Z Y Qlo Qhi : ℝ) (incZero : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ oneMedTriplesIn N Z Y Qlo Qhi, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) +
  if incZero then ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0

def groupEndpointSum (mode : WeightMode) (N : ℕ) (Z Y Qlo Qhi zs : ℝ) (incZero : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ (oneMedTriplesIn N Z Y Qlo Qhi).filter (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs),
      primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) +
  if incZero then
    ∑ t ∈ (zeroMedTriples N Y).filter (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs),
      primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2)
  else 0

def groupSievedSum (mode : WeightMode) (N : ℕ) (Z Y Qlo Qhi zs : ℝ) (incZero : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ (oneMedTriplesIn N Z Y Qlo Qhi).filter (fun t => zs < ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)),
      primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) +
  if incZero then
    ∑ t ∈ (zeroMedTriples N Y).filter (fun t => zs < ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)),
      primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2)
  else 0

theorem groupTripleSum_eq_endpoint_add_sieved (mode : WeightMode) (N : ℕ) (Z Y Qlo Qhi zs : ℝ)
    (incZero : Bool) :
    groupTripleSum mode N Z Y Qlo Qhi incZero =
      groupEndpointSum mode N Z Y Qlo Qhi zs incZero +
      groupSievedSum mode N Z Y Qlo Qhi zs incZero := by
  have hsplit : ∀ (S : Finset (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → ℝ),
      ∑ t ∈ S, f t =
        (∑ t ∈ S.filter (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs), f t) +
        (∑ t ∈ S.filter (fun t => zs < ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)), f t) := by
    intro S f
    have hcomp := Finset.sum_filter_add_sum_filter_not S
      (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs) f
    rw [← hcomp]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_filter, not_le]
  unfold groupTripleSum groupEndpointSum groupSievedSum
  rw [hsplit (oneMedTriplesIn N Z Y Qlo Qhi)]
  cases incZero
  · simp; ring
  · simp only [↓reduceIte]
    rw [hsplit (zeroMedTriples N Y)]
    ring

theorem switchedTripleSum_le_sum_groups {α : Type*} (mode : WeightMode) (N : ℕ) {Z Y : ℝ}
    (hZY : Z ≤ Y) (gs : List α)
    (qLo qHi : α → ℝ) (incZero : α → Bool)
    (hCoverOne : ∀ t ∈ oneMedTriples N Z Y, ∃ g ∈ gs, qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g)
    (hCoverZero : (zeroMedTriples N Y).Nonempty → ∃ g ∈ gs, incZero g = true) :
    switchedTripleSum mode N Z Y ≤
      (gs.map (fun g => groupTripleSum mode N Z Y (qLo g) (qHi g) (incZero g))).sum := by
  rw [switchedTripleSum_eq_triple_sum mode N hZY]
  have hterm_nn : ∀ t : ℕ × ℕ × ℕ, t.1 * t.2.1 * t.2.2 < N → (N - t.1 * t.2.1 * t.2.2).Prime →
      0 ≤ primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) := fun t _ hp =>
    primeShiftWeight_nonneg mode hp.one_lt.le (Nat.sub_le N _)
  have h1 :
      ∑ t ∈ oneMedTriples N Z Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) ≤
        (gs.map (fun g => ∑ t ∈ oneMedTriplesIn N Z Y (qLo g) (qHi g),
          primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2))).sum := by
    have haux : ∀ (l : List α) (S : Finset (ℕ × ℕ × ℕ)),
        (∀ t ∈ S, 0 ≤ primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2)) →
        (∀ t ∈ S, ∃ g ∈ l, qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g) →
        ∑ t ∈ S, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) ≤
          (l.map (fun g => ∑ t ∈ S.filter (fun t => qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g),
            primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2))).sum := by
      intro l
      induction l with
      | nil =>
        intro S _ hcov
        have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
          obtain ⟨_, hg, _⟩ := hcov t ht; simp at hg
        simp [hS]
      | cons g rest ih =>
        intro S hnn hcov
        simp only [List.map_cons, List.sum_cons]
        let S1 := S.filter (fun t => qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g)
        let S2 := S.filter (fun t => ¬ (qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g))
        have hsplit : ∑ t ∈ S, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) =
            (∑ t ∈ S1, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2)) +
            (∑ t ∈ S2, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2)) :=
          (Finset.sum_filter_add_sum_filter_not S _ _).symm
        rw [hsplit]
        refine add_le_add le_rfl ?_
        have hS2_le := ih S2 (fun t ht => hnn t (Finset.mem_filter.mp ht).1) (fun t ht => by
          obtain ⟨htS, hnot⟩ := Finset.mem_filter.mp ht
          obtain ⟨g', hg', hbounds⟩ := hcov t htS
          rcases List.mem_cons.mp hg' with rfl | hg'_rest
          · exact absurd hbounds hnot
          · exact ⟨g', hg'_rest, hbounds⟩)
        refine hS2_le.trans ?_
        have hmono : ∀ l' : List α,
            (l'.map (fun g' => ∑ t ∈ S2.filter (fun t => qLo g' < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g'),
              primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2))).sum ≤
            (l'.map (fun g' => ∑ t ∈ S.filter (fun t => qLo g' < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g'),
              primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2))).sum := by
          intro l'
          induction l' with
          | nil => simp
          | cons g' tl iht =>
            simp only [List.map_cons, List.sum_cons]
            refine add_le_add ?_ iht
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t ht _ => hnn t (Finset.mem_filter.mp ht).1)
            intro t ht
            simp only [S2, Finset.mem_filter] at ht ⊢
            exact ⟨ht.1.1, ht.2⟩
        exact hmono rest
    exact haux gs (oneMedTriples N Z Y)
      (fun t ht => by
        have h := mem_oneMedTriples_iff.mp ht
        exact hterm_nn t h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1)
      hCoverOne
  have h2 :
      ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) ≤
        (gs.map (fun g => if incZero g then
          ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0)).sum := by
    by_cases hne : (zeroMedTriples N Y).Nonempty
    · obtain ⟨g₀, hg₀, hinc⟩ := hCoverZero hne
      have hsum_nn : 0 ≤ ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) :=
        Finset.sum_nonneg fun t ht => by
          have h := mem_zeroMedTriples_iff.mp ht
          exact hterm_nn t h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
      have hle : ∀ l : List α, g₀ ∈ l →
          ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) ≤
            (l.map (fun g => if incZero g then
              ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0)).sum := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons g tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have htl_nn : 0 ≤ (tl.map (fun g' => if incZero g' then
              ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0)).sum :=
            List.sum_nonneg fun x hx => by
              obtain ⟨g', _, rfl⟩ := List.mem_map.mp hx
              split_ifs <;> linarith
          rcases List.mem_cons.mp hl with rfl | htl
          · simp only [hinc, ↓reduceIte]; linarith
          · have hg_nn : 0 ≤ (if incZero g then
              ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0) := by
              split_ifs <;> linarith
            linarith [ih htl]
      exact hle gs hg₀
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨g', _, rfl⟩ := List.mem_map.mp hx
        simp
  have hsum_eq :
      (gs.map (fun g => groupTripleSum mode N Z Y (qLo g) (qHi g) (incZero g))).sum =
        (1 / 2 : ℝ) * (gs.map (fun g => ∑ t ∈ oneMedTriplesIn N Z Y (qLo g) (qHi g),
          primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2))).sum +
        (gs.map (fun g => if incZero g then
          ∑ t ∈ zeroMedTriples N Y, primeShiftWeight mode N (N - t.1 * t.2.1 * t.2.2) else 0)).sum := by
    clear hCoverOne hCoverZero h1 h2
    induction gs with
    | nil => simp
    | cons g tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold groupTripleSum
      ring
  rw [hsum_eq]
  linarith

theorem groupEndpointSum_le (mode : WeightMode) {N : ℕ} (heven : Even N) (hN_pos : 0 < N)
    {Z Y Qlo Qhi logZs a b v : ℝ} (incZero : Bool)
    (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hv_pos : 0 < v) (hv : v ≤ sieveVolume N Z) :
    let zs := Real.exp logZs
    let endCoeff : ℝ := match mode with
      | .quad => (6 * b / v) * Real.exp (2 * (logZs - a))
      | .linear => (2 * b / v) * Real.exp (logZs - a)
    groupEndpointSum mode N Z Y Qlo Qhi zs incZero ≤
      endCoeff * (weightNormalizer mode (N : ℝ) * sieveVolume N Z) := by
  intro zs endCoeff
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hzs_pos : 0 < zs := Real.exp_pos logZs
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hb_nn : 0 ≤ b := le_trans (Real.log_nonneg (by exact_mod_cast hN_pos)) hhi
  have hexpa_le_N : Real.exp a ≤ (N : ℝ) := by
    have := Real.exp_le_exp.mpr hlo
    rwa [Real.exp_log hNR] at this
  let Pend : Finset ℕ := (Finset.Icc 1 (Nat.floor zs)).filter (fun p => p.Prime ∧ p < N)
  let S1 : Finset (ℕ × ℕ × ℕ) :=
    (oneMedTriplesIn N Z Y Qlo Qhi).filter (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs)
  let S0 : Finset (ℕ × ℕ × ℕ) :=
    (zeroMedTriples N Y).filter (fun t => ((N - t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ zs)

  let φ : ℕ × ℕ × ℕ → ℕ := fun t => N - t.1 * t.2.1 * t.2.2
  have hS1_img : S1.image φ ⊆ Pend := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ht1, hle⟩ := Finset.mem_filter.mp ht
    have hm := mem_oneMedTriples_iff.mp (Finset.mem_filter.mp ht1).1
    have hp_pr : (φ t).Prime := hm.2.2.2.2.2.2.2.2.2.2.2.1
    have hprod : t.1 * t.2.1 * t.2.2 < N := hm.2.2.2.2.2.2.2.2.2.2.1
    have hq_pos : 0 < t.1 * t.2.1 * t.2.2 :=
      Nat.mul_pos (Nat.mul_pos hm.1.pos hm.2.1.pos) hm.2.2.1.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_lt.le, Nat.le_floor hle⟩,
      hp_pr, by dsimp [φ]; lia⟩
  have hS0_img : S0.image φ ⊆ Pend := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ht0, hle⟩ := Finset.mem_filter.mp ht
    have hm := mem_zeroMedTriples_iff.mp ht0
    have hp_pr : (φ t).Prime := hm.2.2.2.2.2.2.2.2.2.2.1
    have hprod : t.1 * t.2.1 * t.2.2 < N := hm.2.2.2.2.2.2.2.2.2.1
    have hq_pos : 0 < t.1 * t.2.1 * t.2.2 :=
      Nat.mul_pos (Nat.mul_pos hm.1.pos hm.2.1.pos) hm.2.2.1.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_lt.le, Nat.le_floor hle⟩,
      hp_pr, by dsimp [φ]; lia⟩
  have hS1_inj : Set.InjOn φ S1 := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases mem_oneMedTriples_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1 with
      ⟨hq₁, hr₁, hs₁, _, _, _, _, hqY₁, hYr₁, hrs₁, hp1, _, _⟩
    rcases mem_oneMedTriples_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1 with
      ⟨hq₂, hr₂, hs₂, _, _, _, _, hqY₂, hYr₂, hrs₂, hp2, _, _⟩
    have hqr₁ : t₁.1 < t₁.2.1 := by exact_mod_cast (lt_of_le_of_lt hqY₁ hYr₁)
    have hqr₂ : t₂.1 < t₂.2.1 := by exact_mod_cast (lt_of_le_of_lt hqY₂ hYr₂)
    have hpeq : t₁.1 * t₁.2.1 * t₁.2.2 = t₂.1 * t₂.2.1 * t₂.2.2 := by dsimp [φ] at heq; lia
    rcases prime_triple_unique hq₁ hr₁ hs₁ hq₂ hr₂ hs₂ hqr₁ hrs₁ hqr₂ hrs₂ hpeq with ⟨e1, e2, e3⟩
    exact Prod.ext e1 (Prod.ext e2 e3)
  have hS0_inj : Set.InjOn φ S0 := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases mem_zeroMedTriples_iff.mp (Finset.mem_filter.mp ht₁).1 with
      ⟨hq₁, hr₁, hs₁, _, _, _, _, hqr₁, hrs₁, hp1, _, _⟩
    rcases mem_zeroMedTriples_iff.mp (Finset.mem_filter.mp ht₂).1 with
      ⟨hq₂, hr₂, hs₂, _, _, _, _, hqr₂, hrs₂, hp2, _, _⟩
    have hpeq : t₁.1 * t₁.2.1 * t₁.2.2 = t₂.1 * t₂.2.1 * t₂.2.2 := by dsimp [φ] at heq; lia
    rcases prime_triple_unique hq₁ hr₁ hs₁ hq₂ hr₂ hs₂ hqr₁ hrs₁ hqr₂ hrs₂ hpeq with ⟨e1, e2, e3⟩
    exact Prod.ext e1 (Prod.ext e2 e3)
  have hdisj_img : Disjoint (S1.image φ) (S0.image φ) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp0 => ?_
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hp0
    rcases mem_oneMedTriples_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1 with
      ⟨hq₁, hr₁, hs₁, _, _, _, _, hleY, hYr₁, hrs₁, hp1', _, _⟩
    rcases mem_zeroMedTriples_iff.mp (Finset.mem_filter.mp ht₂).1 with
      ⟨hq₂, hr₂, hs₂, _, _, _, hgtY, hqr₂, hrs₂, hp2', _, _⟩
    have hqr₁ : t₁.1 < t₁.2.1 := by exact_mod_cast (lt_of_le_of_lt hleY hYr₁)
    have hpeq : t₁.1 * t₁.2.1 * t₁.2.2 = t₂.1 * t₂.2.1 * t₂.2.2 := by dsimp [φ] at heq; lia
    rcases prime_triple_unique hq₁ hr₁ hs₁ hq₂ hr₂ hs₂ hqr₁ hrs₁ hqr₂ hrs₂ hpeq with ⟨e1, _, _⟩
    rw [e1] at hleY; linarith
  have hPend_nn : ∀ p ∈ Pend, 0 ≤ primeShiftWeight mode N p := fun p hp => by
    obtain ⟨_, hpr, hpN⟩ := Finset.mem_filter.mp hp
    exact primeShiftWeight_nonneg mode hpr.one_lt.le hpN.le

  have hstep1 : groupEndpointSum mode N Z Y Qlo Qhi zs incZero ≤
      ∑ p ∈ Pend, primeShiftWeight mode N p := by
    unfold groupEndpointSum
    have hsum1 : ∑ t ∈ S1, primeShiftWeight mode N (φ t) =
        ∑ p ∈ S1.image φ, primeShiftWeight mode N p :=
      (Finset.sum_image (fun x hx y hy h => hS1_inj hx hy h)).symm
    have hsum0 : ∑ t ∈ S0, primeShiftWeight mode N (φ t) =
        ∑ p ∈ S0.image φ, primeShiftWeight mode N p :=
      (Finset.sum_image (fun x hx y hy h => hS0_inj hx hy h)).symm
    have hsum1_nn : 0 ≤ ∑ p ∈ S1.image φ, primeShiftWeight mode N p :=
      Finset.sum_nonneg fun p hp => hPend_nn p (hS1_img hp)
    have hsum0_nn : 0 ≤ ∑ p ∈ S0.image φ, primeShiftWeight mode N p :=
      Finset.sum_nonneg fun p hp => hPend_nn p (hS0_img hp)
    have hunion_le :
        (∑ p ∈ S1.image φ, primeShiftWeight mode N p) +
        (∑ p ∈ S0.image φ, primeShiftWeight mode N p) ≤
        ∑ p ∈ Pend, primeShiftWeight mode N p := by
      rw [← Finset.sum_union hdisj_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hS1_img hS0_img)
        (fun p hp _ => hPend_nn p hp)
    change (1 / 2 : ℝ) * ∑ t ∈ S1, primeShiftWeight mode N (φ t) +
        (if incZero then ∑ t ∈ S0, primeShiftWeight mode N (φ t) else 0) ≤ _
    rw [hsum1, hsum0]
    cases incZero
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      linarith
    · simp only [↓reduceIte]
      linarith

  have hcard_le : (Pend.card : ℝ) ≤ zs := by
    have hsub : Pend ⊆ Finset.Icc 1 (Nat.floor zs) := Finset.filter_subset _ _
    have hc : Pend.card ≤ Nat.floor zs := by
      have := Finset.card_le_card hsub
      simpa using this
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hzs_pos.le)

  cases mode with
  | quad =>
    have hpt : ∀ p ∈ Pend, primeShiftWeight .quad N p ≤ b * (zs / (N : ℝ)) := by
      intro p hp
      obtain ⟨hIcc, hpr, hpN⟩ := Finset.mem_filter.mp hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
      have hp_le_zs : (p : ℝ) ≤ zs :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le hzs_pos.le)
      have hlog_le : Real.log (p : ℝ) ≤ b :=
        (Real.log_le_log (by linarith) (by exact_mod_cast hpN.le)).trans hhi
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
      have hw_le : modeWeight .quad ((p : ℝ) / (N : ℝ)) ≤ zs / (N : ℝ) := by
        dsimp [modeWeight]
        have hdiv_nn : 0 ≤ (p : ℝ) / (N : ℝ) := div_nonneg (by linarith) hNR.le
        have h1 : (p : ℝ) / (N : ℝ) * (1 - (p : ℝ) / (N : ℝ)) ≤ (p : ℝ) / (N : ℝ) := by
          nlinarith
        exact h1.trans (div_le_div_of_nonneg_right hp_le_zs hNR.le)
      unfold primeShiftWeight
      exact mul_le_mul hlog_le hw_le
        (modeWeight_nonneg .quad (div_nonneg (by linarith) hNR.le)
          ((div_le_one hNR).mpr (by exact_mod_cast hpN.le)))
        hb_nn
    have hsum_le : ∑ p ∈ Pend, primeShiftWeight .quad N p ≤ b * zs ^ 2 / (N : ℝ) := by
      calc ∑ p ∈ Pend, primeShiftWeight .quad N p
          ≤ ∑ _p ∈ Pend, (b * (zs / (N : ℝ))) := Finset.sum_le_sum hpt
        _ = (Pend.card : ℝ) * (b * (zs / (N : ℝ))) := by simp
        _ ≤ zs * (b * (zs / (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = b * zs ^ 2 / (N : ℝ) := by ring
    refine hstep1.trans (hsum_le.trans ?_)
    dsimp [endCoeff, weightNormalizer]
    have hsq_exp : Real.exp (2 * (logZs - a)) = zs ^ 2 / Real.exp a ^ 2 := by
      rw [mul_sub, Real.exp_sub,
        show (2 : ℝ) * logZs = ((2 : ℕ) : ℝ) * logZs by norm_num,
        show (2 : ℝ) * a = ((2 : ℕ) : ℝ) * a by norm_num,
        Real.exp_nat_mul, Real.exp_nat_mul]
    rw [hsq_exp]
    have h1 : 1 / (N : ℝ) ≤ (N : ℝ) / Real.exp a ^ 2 := by
      rw [div_le_div_iff₀ hNR (pow_pos (Real.exp_pos a) 2)]
      nlinarith [hexpa_le_N, Real.exp_pos a]
    have h2 : (1 : ℝ) ≤ sieveVolume N Z / v := (one_le_div hv_pos).mpr hv
    have hrew : ((6 * b / v) * (zs ^ 2 / Real.exp a ^ 2)) * ((N : ℝ) / 6 * sieveVolume N Z) =
        (b * zs ^ 2) * ((N : ℝ) / Real.exp a ^ 2) * (sieveVolume N Z / v) := by
      field_simp [hv_pos.ne', (Real.exp_pos a).ne']
    rw [hrew]
    calc b * zs ^ 2 / (N : ℝ)
        = (b * zs ^ 2) * (1 / (N : ℝ)) * 1 := by ring
      _ ≤ (b * zs ^ 2) * ((N : ℝ) / Real.exp a ^ 2) * (sieveVolume N Z / v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 zero_le_one (by positivity)
  | linear =>
    have hpt : ∀ p ∈ Pend, primeShiftWeight .linear N p ≤ b := by
      intro p hp
      obtain ⟨_, hpr, hpN⟩ := Finset.mem_filter.mp hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
      have hlog_le : Real.log (p : ℝ) ≤ b :=
        (Real.log_le_log (by linarith) (by exact_mod_cast hpN.le)).trans hhi
      have hw_le : modeWeight .linear ((p : ℝ) / (N : ℝ)) ≤ 1 := by
        dsimp [modeWeight]; linarith [div_nonneg (show (0 : ℝ) ≤ (p : ℝ) by linarith) hNR.le]
      unfold primeShiftWeight
      exact (mul_le_mul hlog_le hw_le
        (modeWeight_nonneg .linear (div_nonneg (by linarith) hNR.le)
          ((div_le_one hNR).mpr (by exact_mod_cast hpN.le)))
        hb_nn).trans_eq (mul_one b)
    have hsum_le : ∑ p ∈ Pend, primeShiftWeight .linear N p ≤ b * zs := by
      calc ∑ p ∈ Pend, primeShiftWeight .linear N p
          ≤ ∑ _p ∈ Pend, b := Finset.sum_le_sum hpt
        _ = (Pend.card : ℝ) * b := by simp
        _ ≤ zs * b := mul_le_mul_of_nonneg_right hcard_le hb_nn
        _ = b * zs := mul_comm _ _
    refine hstep1.trans (hsum_le.trans ?_)
    dsimp [endCoeff, weightNormalizer]
    rw [Real.exp_sub]
    have h1 : (1 : ℝ) ≤ (N : ℝ) / Real.exp a := (one_le_div (Real.exp_pos a)).mpr hexpa_le_N
    have h2 : (1 : ℝ) ≤ sieveVolume N Z / v := (one_le_div hv_pos).mpr hv
    have hrew : ((2 * b / v) * (zs / Real.exp a)) * ((N : ℝ) / 2 * sieveVolume N Z) =
        (b * zs) * ((N : ℝ) / Real.exp a) * (sieveVolume N Z / v) := by
      field_simp [hv_pos.ne', (Real.exp_pos a).ne']
    rw [hrew]
    calc b * zs
        = (b * zs) * 1 * 1 := by ring
      _ ≤ (b * zs) * ((N : ℝ) / Real.exp a) * (sieveVolume N Z / v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 zero_le_one (by positivity)

theorem quadMajorant_eq_L_mul_re_kernel (J : ℕ) {L x : ℝ} (hL : 0 < L) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    quadMajorant J L x = L * (quadMajorantKernelC J L x).re := by
  have hx_mem : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hcpow_nat : ∀ k : ℕ, ((x : ℂ) ^ ((k : ℕ) : ℂ)) = ((x ^ k : ℝ) : ℂ) := fun k => by
    rw [Complex.cpow_natCast, Complex.ofReal_pow]
  have hker_eq :
      quadMajorantKernelC J L x =
        (((x * (1 - x) - (1 / L) * ∑ j ∈ Finset.Icc 1 J,
            (1 / (j : ℝ)) * (x ^ (j + 1) - x ^ (j + 2)) : ℝ) : ℂ)) := by
    unfold quadMajorantKernelC
    rw [quadKernelC_eq_of_pos hx0]
    simp only [hx1, ↓reduceIte, Set.indicator_of_mem hx_mem]
    have hsum_cast :
        ∑ j ∈ Finset.Icc 1 J,
          (1 / (j : ℂ)) * ((x : ℂ) ^ ((j + 1 : ℕ) : ℂ) - (x : ℂ) ^ ((j + 2 : ℕ) : ℂ)) =
        ((∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * (x ^ (j + 1) - x ^ (j + 2)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((j : ℂ) + 1) = (((j + 1 : ℕ) : ℂ)) by push_cast; rfl,
          show ((j : ℂ) + 2) = (((j + 2 : ℕ) : ℂ)) by push_cast; rfl,
          hcpow_nat (j + 1), hcpow_nat (j + 2)]
      push_cast; ring
    rw [hsum_cast]
    push_cast; ring
  rw [hker_eq, Complex.ofReal_re]
  unfold quadMajorant
  have hterm : ∑ j ∈ Finset.Icc 1 J, 1 / (j : ℝ) * (x ^ (j + 1) - x ^ (j + 2)) =
      x * (1 - x) * ∑ j ∈ Finset.Icc 1 J, x ^ j / (j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, pow_succ]; ring
  rw [hterm]
  field_simp [hL.ne']

theorem linearMajorant_le_sum_re_logSmooth (K : ℕ) {N m L Δ : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hΔ : 0 < Δ) (hL : 0 < L) (hK : (K : ℝ) * Real.log 2 ≤ L) :
    linearMajorant K L (m / N) ≤
      L * ∑ i ∈ Finset.range (K + 1),
        linearProfileCoeff K L i * linearProfileScale i *
          (logSmoothLinearKernelC Δ (m / (linearProfileScale i * N))).re := by
  unfold linearMajorant
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hL.le
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (linearProfileCoeff_nonneg hL hK i)
  have hci_pos : 0 < linearProfileScale i := linearProfileScale_pos i
  set u : ℝ := m / (linearProfileScale i * N)
  have hu_pos : 0 < u := div_pos hm (mul_pos hci_pos hN)
  have hu_re : (logSmoothLinearKernelC Δ u).re =
      if u ≤ 1 then u else if u ≤ Real.exp Δ then u * (1 - Real.log u / Δ) else 0 := by
    unfold logSmoothLinearKernelC
    simp only [hu_pos, ↓reduceIte]
    split_ifs <;> simp
  rw [hu_re]
  by_cases hle : m / N ≤ linearProfileScale i
  · have hu1 : u ≤ 1 := by
      dsimp [u]
      rw [div_le_one (mul_pos hci_pos hN)]
      exact (div_le_iff₀ hN).mp hle
    simp only [hle, hu1, ↓reduceIte]
    dsimp [u]
    field_simp [hci_pos.ne', hN.ne']
    exact le_rfl
  · have hu1 : ¬ u ≤ 1 := by
      intro h1
      apply hle
      rw [div_le_iff₀ hN]
      exact (div_le_one (mul_pos hci_pos hN)).mp h1
    simp only [hle, hu1, ↓reduceIte]
    split_ifs with hu2
    · have hlog_le : Real.log u ≤ Δ := by
        have := Real.log_le_log hu_pos hu2
        rwa [Real.log_exp] at this
      have hdiv_le : Real.log u / Δ ≤ 1 := (div_le_one hΔ).mpr hlog_le
      exact mul_nonneg hci_pos.le (mul_nonneg hu_pos.le (by linarith))
    · simp

theorem primeShiftWeight_le_quad_kernel (J : ℕ) {N m : ℕ}
    (hm_pos : 0 < m) (hmN : m < N) (hN2 : 2 ≤ N) :
    primeShiftWeight .quad N (N - m) ≤
      Real.log (N : ℝ) * (quadMajorantKernelC J (Real.log (N : ℝ)) ((m : ℝ) / (N : ℝ))).re := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmNR : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
  have hcast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hmN.le
  unfold primeShiftWeight
  rw [hcast]
  change Real.log ((N : ℝ) - (m : ℝ)) * quadWeight (((N : ℝ) - (m : ℝ)) / (N : ℝ)) ≤ _
  have hmaj := quadMajorant_bounds_log_mul_weight J hmR hmNR
  rw [quadMajorant_eq_L_mul_re_kernel J hL_pos (div_pos hmR hNR) ((div_le_one hNR).mpr hmNR.le)] at hmaj
  exact hmaj

theorem primeShiftWeight_le_linear_kernel (K : ℕ) {N m : ℕ} {Δ : ℝ}
    (hm_pos : 0 < m) (hmN : m < N) (hN2 : 2 ≤ N) (hΔ : 0 < Δ)
    (hK : (K : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    primeShiftWeight .linear N (N - m) ≤
      Real.log (N : ℝ) * ∑ i ∈ Finset.range (K + 1),
        linearProfileCoeff K (Real.log (N : ℝ)) i * linearProfileScale i *
          (logSmoothLinearKernelC Δ ((m : ℝ) / (linearProfileScale i * (N : ℝ)))).re := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmNR : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
  have hcast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hmN.le
  unfold primeShiftWeight
  rw [hcast]
  change Real.log ((N : ℝ) - (m : ℝ)) * linearWeight (((N : ℝ) - (m : ℝ)) / (N : ℝ)) ≤ _
  exact (linearMajorant_bounds_log_mul_weight K hmR hmNR le_rfl hL_pos).trans
    (linearMajorant_le_sum_re_logSmooth K hmR hNR hΔ hL_pos hK)

theorem log_mul_exp_neg_half_antitone {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * Real.exp (-y / 2) ≤ x * Real.exp (-x / 2) := by
  have hdiff : 0 ≤ (y - x) / 2 := by linarith
  have hexp := Real.add_one_le_exp ((y - x) / 2)
  have hmul : y ≤ x * Real.exp ((y - x) / 2) := by
    calc y = x + (y - x) := by ring
      _ ≤ x + x * ((y - x) / 2) := by nlinarith
      _ = x * ((y - x) / 2 + 1) := by ring
      _ ≤ x * Real.exp ((y - x) / 2) := mul_le_mul_of_nonneg_left hexp (by linarith)
  have hpos := Real.exp_pos (-y / 2)
  calc y * Real.exp (-y / 2)
      ≤ (x * Real.exp ((y - x) / 2)) * Real.exp (-y / 2) :=
        mul_le_mul_of_nonneg_right hmul hpos.le
    _ = x * (Real.exp ((y - x) / 2) * Real.exp (-y / 2)) := by ring
    _ = x * Real.exp ((y - x) / 2 + -y / 2) := by rw [Real.exp_add]
    _ = x * Real.exp (-x / 2) := by ring_nf

theorem betaLogMellinBound_mono_L {J : ℕ} (hJ : J ≤ 4) {L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) (hHL : harmonicSum J ≤ L₁) (hL : L₁ ≤ L₂) :
    betaLogMellinBound L₁ J ≤ betaLogMellinBound L₂ J := by
  unfold betaLogMellinBound
  simp only [hJ, ↓reduceIte]
  have hL₂ : 0 < L₂ := lt_of_lt_of_le hL₁ hL
  set C : ℝ := ∑ j ∈ Finset.Icc 1 J, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => by positivity
  have hH_nn : 0 ≤ harmonicSum J := by
    unfold harmonicSum; exact Finset.sum_nonneg fun j _ => by positivity

  have hkey : (1 - harmonicSum J / (2 * L₂)) / L₂ ≤ (1 - harmonicSum J / (2 * L₁)) / L₁ := by
    have hrew1 : (1 - harmonicSum J / (2 * L₁)) / L₁ = 1 / L₁ - harmonicSum J / (2 * L₁ ^ 2) := by
      field_simp [hL₁.ne']
    have hrew2 : (1 - harmonicSum J / (2 * L₂)) / L₂ = 1 / L₂ - harmonicSum J / (2 * L₂ ^ 2) := by
      field_simp [hL₂.ne']
    rw [hrew1, hrew2]
    have hdiff :
        (1 / L₁ - harmonicSum J / (2 * L₁ ^ 2)) - (1 / L₂ - harmonicSum J / (2 * L₂ ^ 2)) =
        (L₂ - L₁) / (2 * L₁ ^ 2 * L₂ ^ 2) * (2 * L₁ * L₂ - harmonicSum J * (L₁ + L₂)) := by
      field_simp [hL₁.ne', hL₂.ne']
      ring
    have hpos_fac : 0 ≤ 2 * L₁ * L₂ - harmonicSum J * (L₁ + L₂) := by
      nlinarith
    have hnn : 0 ≤ (L₂ - L₁) / (2 * L₁ ^ 2 * L₂ ^ 2) * (2 * L₁ * L₂ - harmonicSum J * (L₁ + L₂)) :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) hpos_fac
    linarith
  have hmul := mul_le_mul_of_nonneg_right hkey hC_nn
  have h1 : (1 - harmonicSum J / (2 * L₂)) * C / L₂ = (1 - harmonicSum J / (2 * L₂)) / L₂ * C := by ring
  have h2 : (1 - harmonicSum J / (2 * L₁)) * C / L₁ = (1 - harmonicSum J / (2 * L₁)) / L₁ * C := by ring
  linarith

theorem linearMellinScale_le_of_bounds (K : ℕ) {L₁ L₂ l2Lo : ℝ}
    (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) (_hl2_nn : 0 ≤ l2Lo) (hl2 : l2Lo ≤ Real.log 2) :
    ∑ i ∈ Finset.range (K + 1), linearProfileCoeff K L₁ i * linearProfileScale i ≤
      (1 - (K : ℝ) * (l2Lo / L₂)) * 1 +
        ∑ i ∈ Finset.Icc 1 K, (l2Lo / L₂) * (1 - (1 / 2 : ℝ) ^ i) := by
  have hL₂ : 0 < L₂ := lt_of_lt_of_le hL₁ hL
  have hrew : ∀ (α : ℝ),
      (1 - (K : ℝ) * α) * 1 + ∑ i ∈ Finset.Icc 1 K, α * (1 - (1 / 2 : ℝ) ^ i) =
        1 - α * ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i := by
    intro α
    have hsum1 : ∑ i ∈ Finset.Icc 1 K, α * (1 - (1 / 2 : ℝ) ^ i) =
        (K : ℝ) * α - α * ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i := by
      have hcard : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by simp
      calc ∑ i ∈ Finset.Icc 1 K, α * (1 - (1 / 2 : ℝ) ^ i)
          = ∑ i ∈ Finset.Icc 1 K, (α - α * (1 / 2 : ℝ) ^ i) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ _i ∈ Finset.Icc 1 K, α) - ∑ i ∈ Finset.Icc 1 K, α * (1 / 2 : ℝ) ^ i :=
            Finset.sum_sub_distrib _ _
        _ = (K : ℝ) * α - α * ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
    linarith
  have hlhs_eq :
      ∑ i ∈ Finset.range (K + 1), linearProfileCoeff K L₁ i * linearProfileScale i =
        (1 - (K : ℝ) * (Real.log 2 / L₁)) * 1 +
          ∑ i ∈ Finset.Icc 1 K, (Real.log 2 / L₁) * (1 - (1 / 2 : ℝ) ^ i) := by
    rw [Finset.sum_range_succ']
    have h0 : linearProfileCoeff K L₁ 0 * linearProfileScale 0 = (1 - (K : ℝ) * (Real.log 2 / L₁)) * 1 := by
      simp [linearProfileCoeff, linearProfileScale]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hi⟩
    · intro i₁ _ i₂ _ h; lia
    · intro j hj
      obtain ⟨h1, hK⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
      exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by lia)), by lia⟩
    · intro i _
      simp [linearProfileCoeff, linearProfileScale]
  rw [hlhs_eq, hrew (Real.log 2 / L₁), hrew (l2Lo / L₂)]
  have hgeom_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hdiv : l2Lo / L₂ ≤ Real.log 2 / L₁ := by
    calc l2Lo / L₂ ≤ Real.log 2 / L₂ := div_le_div_of_nonneg_right hl2 hL₂.le
      _ ≤ Real.log 2 / L₁ := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hL₁ hL
  linarith [mul_le_mul_of_nonneg_right hdiv hgeom_nn]

theorem sieveVolume_eq_mul_mid {N : ℕ} {Z zs : ℝ} (hZ0 : 0 ≤ Z) (hZzs : Z ≤ zs) :
    sieveVolume N zs =
      sieveVolume N Z *
        ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ Z < (p : ℝ)),
          (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
  unfold sieveVolume
  have hfl : Nat.floor Z ≤ Nat.floor zs := Nat.floor_mono hZzs
  have hdisj : Disjoint
      ((Finset.range (Nat.floor Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N))
      ((Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ Z < (p : ℝ))) := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have hp1 : p ≤ Nat.floor Z := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h1).1)
    have hp2 : Z < (p : ℝ) := (Finset.mem_filter.mp h2).2.2.2
    have hle : (p : ℝ) ≤ Z := (Nat.cast_le.mpr hp1).trans (Nat.floor_le hZ0)
    linarith
  have hunion :
      (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N) =
      (Finset.range (Nat.floor Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N) ∪
      (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ Z < (p : ℝ)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hpr, hnd⟩
      by_cases hle : (p : ℝ) ≤ Z
      · left; exact ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hle), hpr, hnd⟩
      · right; exact ⟨hlt, hpr, hnd, not_le.mp hle⟩
    · rintro (⟨hlt, hpr, hnd⟩ | ⟨hlt, hpr, hnd, _⟩)
      · exact ⟨by lia, hpr, hnd⟩
      · exact ⟨hlt, hpr, hnd⟩
  rw [hunion, Finset.prod_union hdisj]

theorem sieveVolume_ratio_split {N : ℕ} (heven : Even N) {Z zs : ℝ} (hZ2 : 2 ≤ Z) (hZzs : Z ≤ zs) :
    sieveVolume N zs / sieveVolume N Z =
      (∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ Z < (p : ℝ)),
        (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  rw [sieveVolume_eq_mul_mid (by linarith) hZzs, mul_div_cancel_left₀ _ hVN_pos.ne']
  set S_all := (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ Z < (p : ℝ))
  set S_nd := (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ N ∧ Z < (p : ℝ))
  set S_d := (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ))
  have hdisj : Disjoint S_nd S_d := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_filter.mp h1).2.2.1 (Finset.mem_filter.mp h2).2.2.2.1
  have hunion : S_all = S_nd ∪ S_d := by
    ext p
    simp only [S_all, S_nd, S_d, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hpr, hp3, hZp⟩
      by_cases hd : p ∣ N
      · exact Or.inr ⟨hlt, hpr, hp3, hd, hZp⟩
      · exact Or.inl ⟨hlt, hpr, hd, hZp⟩
    · rintro (⟨hlt, hpr, _, hZp⟩ | ⟨hlt, hpr, hp3, _, hZp⟩)
      · have hp3 : 3 ≤ p := by
          have : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hZ2 hZp
          have : 2 < p := by exact_mod_cast this
          lia
        exact ⟨hlt, hpr, hp3, hZp⟩
      · exact ⟨hlt, hpr, hp3, hZp⟩
  rw [hunion, Finset.prod_union hdisj, mul_assoc]
  have hcancel :
      (∏ p ∈ S_d, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ S_d, ((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  rw [hcancel, mul_one]

lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

theorem missing_factor_analytic_bound {N : ℕ} (hN_pos : 0 < N) {zlog zs b : ℝ}
    (hzlog : Real.log 2 < zlog) (hlogN : Real.log (N : ℝ) ≤ b) :
    let Z := Real.exp zlog
    ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
    Real.exp ((b / zlog) * (Real.exp (-zlog) / (1 - 2 * Real.exp (-zlog)))) := by
  intro Z
  set S := (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ))
  have hzlog_pos : 0 < zlog := lt_trans (Real.log_pos one_lt_two) hzlog
  have hZ_gt2 : (2 : ℝ) < Z := by
    dsimp [Z]; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_exp.mpr hzlog
  have h2sz : 2 * Real.exp (-zlog) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos zlog)]
    exact hZ_gt2
  have hZ_sub2_pos : 0 < Z - 2 := by linarith

  have hprod_dvd : (∏ p ∈ S, p) ∣ N := by
    have hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime p q := fun p hp q hq hne =>
      (Nat.coprime_primes (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1).mpr hne
    have haux : ∀ T : Finset ℕ, T ⊆ S → (∏ p ∈ T, p) ∣ N := by
      intro T hTS
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p T hpT ih =>
        rw [Finset.prod_insert hpT]
        have hpS : p ∈ S := hTS (Finset.mem_insert_self p T)
        have hT_sub : T ⊆ S := fun q hq => hTS (Finset.mem_insert_of_mem hq)
        have hcop_p : Nat.Coprime p (∏ q ∈ T, q) :=
          Nat.Coprime.prod_right fun q hq => hcop p hpS q (hT_sub hq) (fun heq => hpT (heq ▸ hq))
        exact hcop_p.mul_dvd_of_dvd_of_dvd (Finset.mem_filter.mp hpS).2.2.2.1 (ih hT_sub)
    exact haux S (Finset.Subset.refl S)
  have hprod_le_N : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hN_pos hprod_dvd
  have hZ_pow_le : Z ^ S.card ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, ← Finset.prod_const (s := S) (b := Z)]
    gcongr with p hp
    exact (Finset.mem_filter.mp hp).2.2.2.2.le
  have hcard_le : (S.card : ℝ) ≤ b / zlog := by
    rw [le_div_iff₀ hzlog_pos]
    have hlog := Real.log_le_log (pow_pos (Real.exp_pos zlog) S.card) (hZ_pow_le.trans hprod_le_N)
    rw [Real.log_pow, Real.log_exp] at hlog
    linarith

  have hfac_eq : 1 / (Z - 2) = Real.exp (-zlog) / (1 - 2 * Real.exp (-zlog)) := by
    dsimp [Z]
    rw [Real.exp_neg]
    have hexp_ne : Real.exp zlog ≠ 0 := (Real.exp_pos zlog).ne'
    have hden_ne : 1 - 2 * (Real.exp zlog)⁻¹ ≠ 0 := by
      have := h2sz; rw [Real.exp_neg] at this; linarith
    field_simp [hexp_ne, hZ_sub2_pos.ne', hden_ne]
  have hpt : ∀ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ Real.exp (1 / (Z - 2)) := by
    intro p hp
    have hZp : Z < (p : ℝ) := (Finset.mem_filter.mp hp).2.2.2.2
    have hp2_pos : 0 < (p : ℝ) - 2 := by linarith
    have hrew : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 / ((p : ℝ) - 2) + 1 := by
      field_simp [hp2_pos.ne']; ring
    rw [hrew]
    have hinv : 1 / ((p : ℝ) - 2) ≤ 1 / (Z - 2) := one_div_le_one_div_of_le hZ_sub2_pos (by linarith)
    linarith [Real.add_one_le_exp (1 / (Z - 2))]
  calc ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ _p ∈ S, Real.exp (1 / (Z - 2)) :=
        prod_le_prod_real S
          (fun p hp => by
            have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
            exact div_nonneg (by linarith) (by linarith))
          (fun p hp => hpt p hp)
    _ = Real.exp ((S.card : ℝ) * (1 / (Z - 2))) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp ((b / zlog) * (1 / (Z - 2))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    _ = Real.exp ((b / zlog) * (Real.exp (-zlog) / (1 - 2 * Real.exp (-zlog)))) := by rw [hfac_eq]

def rosserSubsetWeight : Bool → ℕ → List (ℕ × ℕ) → Finset ℕ → ℝ
  | _, _, [], D => if D = ∅ then 1 else 0
  | false, cap, (p, cost) :: rest, D =>
    if p ∈ D then
      if cost ≤ cap ∧ 3 * cost < cap then
        -rosserSubsetWeight true (cap - cost) rest (D.erase p)
      else 0
    else
      rosserSubsetWeight false cap rest D
  | true, cap, (p, cost) :: rest, D =>
    if p ∈ D then
      if cost ≤ cap then
        -rosserSubsetWeight false (cap - cost) rest (D.erase p)
      else 0
    else
      rosserSubsetWeight true cap rest D

theorem rosserDivisorSum_eq_sum_powerset (f : ℕ → ℝ) (side : Bool) (cap : ℕ)
    (primes : List (ℕ × ℕ)) (hnodup : (primes.map Prod.fst).Nodup) :
    rosserDivisorSum f side cap primes =
      ∑ D ∈ (primes.map Prod.fst).toFinset.powerset,
        rosserSubsetWeight side cap primes D * f (∏ p ∈ D, p) := by
  induction primes generalizing f side cap with
  | nil =>
    simp [rosserDivisorSum, rosserSubsetWeight]
  | cons hd rest ih =>
    rcases hd with ⟨p, cost⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hp_not_mem, hnodup_rest⟩ := hnodup
    set E := (rest.map Prod.fst).toFinset
    have hpE : p ∉ E := by simpa [E] using hp_not_mem
    have htoFin : (((p, cost) :: rest).map Prod.fst).toFinset = insert p E := by
      simp [E]
    rw [htoFin, Finset.powerset_insert]
    have hdisj : Disjoint E.powerset (E.powerset.image (insert p)) := by
      refine Finset.disjoint_left.mpr fun D h1 h2 => ?_
      obtain ⟨D', _, rfl⟩ := Finset.mem_image.mp h2
      exact hpE ((Finset.mem_powerset.mp h1) (Finset.mem_insert_self p D'))
    have hinj : Set.InjOn (insert p) (E.powerset : Set (Finset ℕ)) := by
      intro D₁ h₁ D₂ h₂ heq
      have h1 : p ∉ D₁ := fun h => hpE ((Finset.mem_powerset.mp (Finset.mem_coe.mp h₁)) h)
      have h2 : p ∉ D₂ := fun h => hpE ((Finset.mem_powerset.mp (Finset.mem_coe.mp h₂)) h)
      have := congrArg (fun s : Finset ℕ => s.erase p) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)]
    have h1 : ∀ D ∈ E.powerset, p ∉ D := fun D hD h => hpE ((Finset.mem_powerset.mp hD) h)
    have h2 : ∀ D ∈ E.powerset, (insert p D).erase p = D := fun D hD =>
      Finset.erase_insert (h1 D hD)
    have hprod_ins : ∀ D ∈ E.powerset, (∏ q ∈ insert p D, q) = p * (∏ q ∈ D, q) := fun D hD =>
      Finset.prod_insert (h1 D hD)
    cases side with
    | false =>
      simp only [rosserDivisorSum]
      have hpart1 :
          ∑ D ∈ E.powerset, rosserSubsetWeight false cap ((p, cost) :: rest) D * f (∏ q ∈ D, q) =
          rosserDivisorSum f false cap rest := by
        rw [ih f false cap hnodup_rest]
        refine Finset.sum_congr rfl fun D hD => ?_
        simp only [rosserSubsetWeight, h1 D hD, ↓reduceIte]
      have hpart2 :
          ∑ D ∈ E.powerset,
            rosserSubsetWeight false cap ((p, cost) :: rest) (insert p D) * f (∏ q ∈ insert p D, q) =
          -(if cost ≤ cap ∧ 3 * cost < cap then
              rosserDivisorSum (fun d => f (p * d)) true (cap - cost) rest else 0) := by
        split_ifs with hcond
        · rw [ih (fun d => f (p * d)) true (cap - cost) hnodup_rest, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun D hD => ?_
          simp only [rosserSubsetWeight, Finset.mem_insert_self, hcond, and_self, ↓reduceIte,
            h2 D hD, hprod_ins D hD]
          ring
        · simp only [neg_zero]
          refine Finset.sum_eq_zero fun D _ => ?_
          simp only [rosserSubsetWeight, Finset.mem_insert_self, hcond, ↓reduceIte, zero_mul]
      rw [hpart1, hpart2]; ring
    | true =>
      simp only [rosserDivisorSum]
      have hpart1 :
          ∑ D ∈ E.powerset, rosserSubsetWeight true cap ((p, cost) :: rest) D * f (∏ q ∈ D, q) =
          rosserDivisorSum f true cap rest := by
        rw [ih f true cap hnodup_rest]
        refine Finset.sum_congr rfl fun D hD => ?_
        simp only [rosserSubsetWeight, h1 D hD, ↓reduceIte]
      have hpart2 :
          ∑ D ∈ E.powerset,
            rosserSubsetWeight true cap ((p, cost) :: rest) (insert p D) * f (∏ q ∈ insert p D, q) =
          -(if cost ≤ cap then
              rosserDivisorSum (fun d => f (p * d)) false (cap - cost) rest else 0) := by
        split_ifs with hcond
        · rw [ih (fun d => f (p * d)) false (cap - cost) hnodup_rest, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun D hD => ?_
          simp only [rosserSubsetWeight, Finset.mem_insert_self, hcond, ↓reduceIte,
            h2 D hD, hprod_ins D hD]
          ring
        · simp only [neg_zero]
          refine Finset.sum_eq_zero fun D _ => ?_
          simp only [rosserSubsetWeight, Finset.mem_insert_self, hcond, ↓reduceIte, zero_mul]
      rw [hpart1, hpart2]; ring

theorem rosser_upper_indicator_le {N m cap : ℕ} {zs : ℝ}
    (hp : (N - m).Prime) (hp_gt : zs < ((N - m : ℕ) : ℝ))
    {primesNq : List (ℕ × ℕ)} (hsorted : SortedCosts primesNq)
    (hpr : ∀ q ∈ primesNq, q.1.Prime) (hnodup : (primesNq.map Prod.fst).Nodup)
    (hle : ∀ q ∈ primesNq, (q.1 : ℝ) ≤ zs) :
    (1 : ℝ) ≤ ∑ D ∈ (primesNq.map Prod.fst).toFinset.powerset,
      rosserSubsetWeight false cap primesNq D *
        (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) := by
  rw [← rosserDivisorSum_eq_sum_powerset (fun d => if d ∣ N - m then (1 : ℝ) else 0) false cap primesNq hnodup]
  have hS_empty : ∀ q ∈ primesNq, q.1 ∈ (∅ : Finset ℕ) ↔ q.1 ∣ N - m := by
    intro q hq
    simp only [Finset.notMem_empty, false_iff]
    intro hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq (hpr q hq) hp).mp hdvd
    have h1 := hle q hq
    rw [heq] at h1
    linarith
  have heval := rosserDivisorSum_eval_eq_rosserWeight primesNq hpr hnodup (N - m) ∅ hS_empty
    false cap 1 (one_dvd _) (fun _ _ => Nat.coprime_one_right _)
  simp only [one_mul] at heval
  rw [heval]
  have hsand := (rosser_sandwich primesNq hsorted ∅).1 cap
  have hind : unsievedIndicator primesNq ∅ = 1 := by simp [unsievedIndicator]
  rw [hind] at hsand
  exact_mod_cast hsand

theorem rosser_principal_sum_le {N q cap : ℕ} {zs : ℝ} (heven : Even N)
    (hq_prime : q.Prime) (hq_nd : ¬ q ∣ N) (hq3 : 3 ≤ q)
    {allPrimes : List (ℕ × ℕ)} (hsorted : SortedCosts allPrimes)
    (hpr : ∀ l ∈ allPrimes, l.1.Prime ∧ 3 ≤ l.1)
    (hnodup : (allPrimes.map Prod.fst).Nodup)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ zs ↔ r ∈ allPrimes.map Prod.fst))
    (_hcap : maxPrimeCost allPrimes ≤ cap) :
    let primesNq := allPrimes.filter (fun l => decide (¬ l.1 ∣ N ∧ l.1 ≠ q))
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    ∑ D ∈ (primesNq.map Prod.fst).toFinset.powerset,
      rosserSubsetWeight false cap primesNq D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) ≤
      (sieveVolume N zs * (if (q : ℝ) ≤ zs then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1)) *
        (1 + (rosserExpectedGap gAll allPrimes).1 cap) := by
  intro primesNq gAll
  have hsub : primesNq.Sublist allPrimes := List.filter_sublist
  have hnodupNq : (primesNq.map Prod.fst).Nodup := hnodup.sublist (hsub.map Prod.fst)
  have hprNq : ∀ l ∈ primesNq, l.1.Prime ∧ 3 ≤ l.1 := fun l hl => hpr l (List.mem_of_mem_filter hl)
  have hf_eq :
      ∑ D ∈ (primesNq.map Prod.fst).toFinset.powerset,
        rosserSubsetWeight false cap primesNq D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) =
      rosserDivisorSum (fun d => (1 : ℝ) / (Nat.totient d : ℝ)) false cap primesNq := by
    rw [rosserDivisorSum_eq_sum_powerset _ false cap primesNq hnodupNq]
    refine Finset.sum_congr rfl fun D _ => by ring
  rw [hf_eq]
  have hmult :
      rosserDivisorSum (fun d => (1 : ℝ) / (Nat.totient d : ℝ)) false cap primesNq =
      (∏ l ∈ primesNq.map Prod.fst |>.toFinset, (1 - gAll l)) *
        (1 + (rosserExpectedGap gAll primesNq).1 cap) := by
    have hprod_eq : (primesNq.map fun q => 1 - gAll q.1).prod =
        ∏ l ∈ (primesNq.map Prod.fst).toFinset, (1 - gAll l) := by
      have h1 : (primesNq.map fun q => 1 - gAll q.1) = (primesNq.map Prod.fst).map (fun l => 1 - gAll l) := by
        rw [List.map_map]; rfl
      rw [h1, ← List.prod_toFinset _ hnodupNq]
    rw [← hprod_eq]
    have hrec := rosserDivisorSum_mult_eq_expectedGap gAll primesNq
      (sortedCosts_filter hsorted).1
      (fun l hl => (hprNq l hl).1) hnodupNq
      (fun l hl => by
        have h3 : (3 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast (hprNq l hl).2
        dsimp [gAll]
        exact ⟨div_nonneg zero_le_one (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩)
      (fun d => (1 : ℝ) / (Nat.totient d : ℝ)) 1
      (fun _ _ => Nat.coprime_one_right _)
      (fun l hl d hcop => by
        rw [Nat.totient_mul hcop, Nat.totient_prime (hprNq l hl).1]
        push_cast
        have h1 : 1 ≤ l.1 := (hprNq l hl).1.one_lt.le
        rw [Nat.cast_sub h1, Nat.cast_one]
        dsimp [gAll]
        rw [one_div, one_div, one_div, ← mul_inv, mul_sub_right_distrib, one_mul])
    simpa only [one_mul, Nat.totient_one, Nat.cast_one, div_one] using hrec.1 cap
  rw [hmult]

  have hvol_eq :
      (∏ l ∈ (primesNq.map Prod.fst).toFinset, (1 - gAll l)) =
      sieveVolume N zs * (if (q : ℝ) ≤ zs then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) := by
    set S_N := (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N)
    have hset_eq : (primesNq.map Prod.fst).toFinset = S_N.erase q := by
      ext r
      simp only [primesNq, S_N, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨p, cost⟩, ⟨hmem, hnd, hne⟩, rfl⟩
        have hpr_p := (hpr (p, cost) hmem).1
        have hle_zs : (p : ℝ) ≤ zs := (hcover p hpr_p hnd).mpr (List.mem_map.mpr ⟨(p, cost), hmem, rfl⟩)
        exact ⟨hne, Nat.lt_succ_iff.mpr (Nat.le_floor hle_zs), hpr_p, hnd⟩
      · rintro ⟨hne, hlt, hpr_r, hnd⟩
        have hle_zs : (r : ℝ) ≤ zs := by
          have hz_nn : 0 ≤ zs := by
            by_contra hneg
            have hfl0 : Nat.floor zs = 0 := Nat.floor_eq_zero.mpr (lt_of_lt_of_le (not_le.mp hneg) zero_le_one)
            rw [hfl0] at hlt
            have := hpr_r.two_le; lia
          exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)).trans (Nat.floor_le hz_nn)
        obtain ⟨x, hx, hxr⟩ := List.mem_map.mp ((hcover r hpr_r hnd).mp hle_zs)
        exact ⟨x, ⟨hx, hxr.symm ▸ hnd, hxr.symm ▸ hne⟩, hxr⟩
    rw [hset_eq]
    unfold sieveVolume
    change (∏ l ∈ S_N.erase q, (1 - 1 / ((l : ℝ) - 1))) =
      (∏ l ∈ S_N, (1 - 1 / ((l : ℝ) - 1))) *
        (if (q : ℝ) ≤ zs then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1)
    by_cases hq_le : (q : ℝ) ≤ zs
    · have hq_mem : q ∈ S_N := by
        simp only [S_N, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hq_le), hq_prime, hq_nd⟩
      simp only [hq_le, ↓reduceIte]
      rw [← Finset.mul_prod_erase S_N _ hq_mem]
      have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (q : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    · have hq_not_mem : q ∉ S_N := by
        intro hm
        have hlt := (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
        have hle : q ≤ Nat.floor zs := Nat.lt_succ_iff.mp hlt
        have hz_nn : 0 ≤ zs := by
          by_contra hneg
          have hfl0 : Nat.floor zs = 0 := Nat.floor_eq_zero.mpr (lt_of_lt_of_le (not_le.mp hneg) zero_le_one)
          have := hq_prime.two_le; lia
        exact hq_le ((Nat.cast_le.mpr hle).trans (Nat.floor_le hz_nn))
      simp only [hq_le, ↓reduceIte, mul_one, Finset.erase_eq_of_notMem hq_not_mem]
  rw [hvol_eq]

  have hdel_gap : (rosserExpectedGap gAll primesNq).1 cap ≤ (rosserExpectedGap gAll allPrimes).1 cap := by
    have hfilt := rosserExpectedGap_deletion_eq_filter gAll (fun p => decide (¬ p ∣ N ∧ p ≠ q)) allPrimes
    have hmono := rosserExpectedGap_le_one_and_deletion_mono
      (g₁ := fun p => if decide (¬ p ∣ N ∧ p ≠ q) then gAll p else 0)
      (g₂ := gAll) allPrimes hsorted
      (fun l hl => by
        have h3 : (3 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast (hpr l hl).2
        have hpos_g : 0 ≤ 1 / ((l.1 : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have hlt_g : 1 / ((l.1 : ℝ) - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        dsimp [gAll]
        split_ifs
        · exact ⟨Or.inr rfl, hpos_g, hlt_g⟩
        · exact ⟨Or.inl rfl, hpos_g, hlt_g⟩)
    have h1 := hmono.1 cap
    change (rosserExpectedGap (fun p => if decide (¬ p ∣ N ∧ p ≠ q) then gAll p else 0) allPrimes).1 cap ≤ _ at h1
    rw [hfilt] at h1
    exact h1
  have hvol_nn : 0 ≤ sieveVolume N zs * (if (q : ℝ) ≤ zs then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) := by
    have hVN := (sieveVolume_pos_of_even heven zs).le
    have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    split_ifs
    · exact mul_nonneg hVN (div_nonneg (by linarith) (by linarith))
    · exact mul_nonneg hVN zero_le_one
  exact mul_le_mul_of_nonneg_left (by linarith) hvol_nn

theorem indicator_dvd_sub_eq_char_sum {d N m : ℕ} [NeZero d] (hmN : m ≤ N)
    (hcopN : Nat.Coprime N d) (hcopM : Nat.Coprime m d) :
    (if d ∣ N - m then (1 : ℂ) else 0) =
      (1 / (Nat.totient d : ℂ)) *
        (1 + ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
               χ (N : ZMod d)⁻¹ * χ (m : ZMod d)) := by
  have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.mpr (NeZero.pos d)
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos.ne'
  have hN_unit : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcopN
  have hm_unit : IsUnit (m : ZMod d) := (ZMod.isUnit_iff_coprime m d).mpr hcopM
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hN_unit (m : ZMod d)
  have hsplit :
      (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * χ (m : ZMod d)) =
      1 + ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ * χ (m : ZMod d) := by
    have h1 : (1 : DirichletCharacter ℂ d) (N : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (m : ZMod d) = 1 := by
      have hN_inv_unit : IsUnit ((N : ZMod d)⁻¹) := by
        obtain ⟨u, hu⟩ := hN_unit
        rw [← hu, ZMod.inv_coe_unit]
        exact u⁻¹.isUnit
      rw [MulChar.one_apply hN_inv_unit, MulChar.one_apply hm_unit, one_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d)), h1]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext χ; simp
  rw [← hsplit, horth]
  have hdvd_iff : d ∣ N - m ↔ (N : ZMod d) = (m : ZMod d) := by
    rw [← Nat.modEq_iff_dvd' hmN, ← ZMod.natCast_eq_natCast_iff, eq_comm]
  by_cases h : d ∣ N - m
  · have heq : (N : ZMod d) = (m : ZMod d) := hdvd_iff.mp h
    simp only [h, heq, ↓reduceIte, one_div, inv_mul_cancel₀ hphi_ne]
  · have hne : (N : ZMod d) ≠ (m : ZMod d) := fun heq => h (hdvd_iff.mpr heq)
    simp only [h, hne, ↓reduceIte, mul_zero]

lemma prod_primes_pos {D : Finset ℕ} (hD : ∀ ℓ ∈ D, ℓ.Prime) : 0 < ∏ ℓ ∈ D, ℓ :=
  Finset.prod_pos fun ℓ hℓ => (hD ℓ hℓ).pos

lemma coprime_prod_primes_of_not_dvd {D : Finset ℕ} (hD : ∀ ℓ ∈ D, ℓ.Prime) {n : ℕ}
    (hnd : ∀ ℓ ∈ D, ¬ ℓ ∣ n) : Nat.Coprime n (∏ ℓ ∈ D, ℓ) :=
  Nat.Coprime.prod_right fun ℓ hℓ => ((hD ℓ hℓ).coprime_iff_not_dvd.mpr (hnd ℓ hℓ)).symm

lemma prod_dvd_prod_of_subset {U D : Finset ℕ} (hUD : U ⊆ D) :
    (∏ ℓ ∈ U, ℓ) ∣ (∏ ℓ ∈ D, ℓ) :=
  Finset.prod_dvd_prod_of_subset U D id hUD

private lemma divisor_eq_prod_filter_of_primes {D : Finset ℕ} (hD : ∀ ℓ ∈ D, ℓ.Prime) {u : ℕ}
    (hu_dvd : u ∣ ∏ ℓ ∈ D, ℓ) : u = ∏ ℓ ∈ D.filter (fun ℓ => ℓ ∣ u), ℓ := by
  induction D using Finset.induction_on generalizing u with
  | empty =>
    simp only [Finset.prod_empty, Finset.filter_empty] at hu_dvd ⊢
    exact Nat.dvd_one.mp hu_dvd
  | @insert p s hps ih =>
    have hp : p.Prime := hD p (Finset.mem_insert_self p s)
    have hs : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => hD ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop_ps : Nat.Coprime p (∏ ℓ ∈ s, ℓ) :=
      Nat.Coprime.prod_right fun ℓ hℓ =>
        (Nat.coprime_primes hp (hs ℓ hℓ)).mpr (fun heq => hps (heq ▸ hℓ))
    rw [Finset.prod_insert hps] at hu_dvd
    by_cases hpu : p ∣ u
    · obtain ⟨v, rfl⟩ := hpu
      have hv_dvd : v ∣ ∏ ℓ ∈ s, ℓ := (mul_dvd_mul_iff_left hp.ne_zero).mp hu_dvd
      have hnpv : ¬ p ∣ v := fun h => by
        have hps_dvd : p ∣ ∏ ℓ ∈ s, ℓ := dvd_trans h hv_dvd
        have hp1 : p ∣ 1 := hcop_ps.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hps_dvd
        exact hp.ne_one (Nat.dvd_one.mp hp1)
      have hfilt : (insert p s).filter (fun ℓ => ℓ ∣ p * v) =
          insert p (s.filter (fun ℓ => ℓ ∣ v)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hℓs, hℓd⟩
          · exact Or.inl rfl
          · right
            refine ⟨hℓs, ?_⟩
            have hcop_l : Nat.Coprime ℓ p :=
              (Nat.coprime_primes (hs ℓ hℓs) hp).mpr (fun heq => hps (heq ▸ hℓs))
            exact hcop_l.dvd_of_dvd_mul_left hℓd
        · rintro (rfl | ⟨hℓs, hℓv⟩)
          · exact ⟨Or.inl rfl, dvd_mul_right _ v⟩
          · exact ⟨Or.inr hℓs, dvd_mul_of_dvd_right hℓv _⟩
      rw [hfilt, Finset.prod_insert (fun h => hps (Finset.mem_filter.mp h).1)]
      congr 1
      exact ih hs hv_dvd
    · have hu_s : u ∣ ∏ ℓ ∈ s, ℓ := (hp.coprime_iff_not_dvd.mpr hpu).symm.dvd_of_dvd_mul_left hu_dvd
      have hfilt : (insert p s).filter (fun ℓ => ℓ ∣ u) = s.filter (fun ℓ => ℓ ∣ u) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hℓs, hℓu⟩
          · exact absurd hℓu hpu
          · exact ⟨hℓs, hℓu⟩
        · rintro ⟨hℓs, hℓu⟩
          exact ⟨Or.inr hℓs, hℓu⟩
      rw [hfilt]
      exact ih hs hu_s

theorem primitive_conductor_regrouping (E : Finset ℕ) (hE : ∀ ℓ ∈ E, ℓ.Prime)
    (w : Finset ℕ → ℝ) {N m : ℕ} (hmN : m ≤ N)
    (hcopN : ∀ ℓ ∈ E, ¬ ℓ ∣ N) (hcopM : ∀ ℓ ∈ E, ¬ ℓ ∣ m) :
    ((∑ D ∈ E.powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((∑ D ∈ E.powerset, w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ) : ℝ) : ℂ) +
      ∑ U ∈ E.powerset.filter Finset.Nonempty,
        (upperConductorCoeff (fun D => w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ)) E U : ℂ) *
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => ψ.IsPrimitive),
            ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ * ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) := by
  let coeff : Finset ℕ → ℝ := fun D => w D / (Nat.totient (∏ ℓ ∈ D, ℓ) : ℝ)

  have hstep1 :
      ((∑ D ∈ E.powerset, w D * (if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((∑ D ∈ E.powerset, coeff D : ℝ) : ℂ) +
      ∑ D ∈ E.powerset, (coeff D : ℂ) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (∏ ℓ ∈ D, ℓ) => χ ≠ 1),
          χ (N : ZMod (∏ ℓ ∈ D, ℓ))⁻¹ * χ (m : ZMod (∏ ℓ ∈ D, ℓ)) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D hD => ?_
    have hDE : D ⊆ E := Finset.mem_powerset.mp hD
    have hD_pr : ∀ ℓ ∈ D, ℓ.Prime := fun ℓ hℓ => hE ℓ (hDE hℓ)
    have : NeZero (∏ ℓ ∈ D, ℓ) := ⟨(prod_primes_pos hD_pr).ne'⟩
    have horth := indicator_dvd_sub_eq_char_sum (d := ∏ ℓ ∈ D, ℓ) hmN
      (coprime_prod_primes_of_not_dvd hD_pr (fun ℓ hℓ => hcopN ℓ (hDE hℓ)))
      (coprime_prod_primes_of_not_dvd hD_pr (fun ℓ hℓ => hcopM ℓ (hDE hℓ)))
    have hcast_ite : ((if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℝ) else 0 : ℝ) : ℂ) =
        if (∏ ℓ ∈ D, ℓ) ∣ N - m then (1 : ℂ) else 0 := by split_ifs <;> simp
    rw [hcast_ite, horth]
    dsimp [coeff]
    push_cast
    ring
  rw [hstep1]
  congr 1

  have hinner : ∀ D ∈ E.powerset,
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (∏ ℓ ∈ D, ℓ) => χ ≠ 1),
        χ (N : ZMod (∏ ℓ ∈ D, ℓ))⁻¹ * χ (m : ZMod (∏ ℓ ∈ D, ℓ)) =
      ∑ U ∈ D.powerset.filter Finset.Nonempty,
        ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => ψ.IsPrimitive),
          ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ * ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) := by
    intro D hD
    have hDE : D ⊆ E := Finset.mem_powerset.mp hD
    have hD_pr : ∀ ℓ ∈ D, ℓ.Prime := fun ℓ hℓ => hE ℓ (hDE hℓ)
    set d := ∏ ℓ ∈ D, ℓ
    have : NeZero d := ⟨(prod_primes_pos hD_pr).ne'⟩
    have hcopN_d : Nat.Coprime N d := coprime_prod_primes_of_not_dvd hD_pr (fun ℓ hℓ => hcopN ℓ (hDE hℓ))
    have hcopM_d : Nat.Coprime m d := coprime_prod_primes_of_not_dvd hD_pr (fun ℓ hℓ => hcopM ℓ (hDE hℓ))

    have hfib :
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (N : ZMod d)⁻¹ * χ (m : ZMod d) =
        ∑ U ∈ D.powerset.filter Finset.Nonempty,
          ∑ χ ∈ (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).filter
              (fun χ => D.filter (fun ℓ => ℓ ∣ χ.conductor) = U),
            χ (N : ZMod d)⁻¹ * χ (m : ZMod d) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (g := fun χ : DirichletCharacter ℂ d =>
        D.filter (fun ℓ => ℓ ∣ χ.conductor)) ?_ _
      intro χ hχ
      have hχ_ne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hc1 : χ.conductor = 1 := by
        have := divisor_eq_prod_filter_of_primes hD_pr χ.conductor_dvd_level
        rw [hempty, Finset.prod_empty] at this
        exact this
      exact hχ_ne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1)
    rw [hfib]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUD : U ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hU_ne : U.Nonempty := (Finset.mem_filter.mp hU).2
    have hU_pr : ∀ ℓ ∈ U, ℓ.Prime := fun ℓ hℓ => hD_pr ℓ (hUD hℓ)
    have hu_dvd : (∏ ℓ ∈ U, ℓ) ∣ d := prod_dvd_prod_of_subset hUD
    have hu_gt1 : 1 < ∏ ℓ ∈ U, ℓ := by
      obtain ⟨p₀, hp₀⟩ := hU_ne
      have hp₀_gt1 : 1 < p₀ := (hU_pr p₀ hp₀).one_lt
      have hrest_pos : 0 < ∏ ℓ ∈ U.erase p₀, ℓ :=
        prod_primes_pos fun ℓ hℓ => hU_pr ℓ (Finset.mem_of_mem_erase hℓ)
      have hprod_eq : p₀ * ∏ ℓ ∈ U.erase p₀, ℓ = ∏ ℓ ∈ U, ℓ := Finset.mul_prod_erase U (fun ℓ => ℓ) hp₀
      have hle : p₀ ≤ ∏ ℓ ∈ U, ℓ := hprod_eq ▸ Nat.le_mul_of_pos_right p₀ hrest_pos
      lia

    symm
    refine Finset.sum_nbij (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => DirichletCharacter.changeLevel hu_dvd ψ)
      ?_ ?_ ?_ ?_
    · intro ψ hψ
      have hprim : ψ.conductor = ∏ ℓ ∈ U, ℓ := (Finset.mem_filter.mp hψ).2
      have hcond : (DirichletCharacter.changeLevel hu_dvd ψ).conductor = ∏ ℓ ∈ U, ℓ := by
        rw [DirichletCharacter.conductor_changeLevel ψ hu_dvd, hprim]
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun h1 => ?_⟩, ?_⟩
      · have h1c : (DirichletCharacter.changeLevel hu_dvd ψ).conductor = 1 :=
          DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
        lia
      · rw [hcond]
        ext ℓ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hℓD, hℓu⟩
          have hℓ_pr := hD_pr ℓ hℓD
          by_contra hnot
          have hcop_lu : Nat.Coprime ℓ (∏ q ∈ U, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hℓ_pr (hU_pr q hq)).mpr (fun heq => hnot (heq ▸ hq))
          have hℓ1 : ℓ ∣ 1 := hcop_lu.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl ℓ) hℓu
          exact hℓ_pr.ne_one (Nat.dvd_one.mp hℓ1)
        · intro hℓU
          exact ⟨hUD hℓU, Finset.dvd_prod_of_mem _ hℓU⟩
    · intro ψ₁ _ ψ₂ _ heq
      exact DirichletCharacter.changeLevel_injective hu_dvd heq
    · intro χ hχ
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hχ
      obtain ⟨⟨_, _⟩, hfilt_eq⟩ := hχ
      have hcond_eq : χ.conductor = ∏ ℓ ∈ U, ℓ := by
        have := divisor_eq_prod_filter_of_primes hD_pr χ.conductor_dvd_level
        rw [hfilt_eq] at this
        exact this
      have hcast_prim : ∃ ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ),
          ψ.IsPrimitive ∧ DirichletCharacter.changeLevel hu_dvd ψ = χ := by
        have hstep : ∀ {c : ℕ} (hc : c = ∏ ℓ ∈ U, ℓ) (hcd : c ∣ d)
            (ψ₀ : DirichletCharacter ℂ c), ψ₀.IsPrimitive →
            DirichletCharacter.changeLevel hcd ψ₀ = χ →
            ∃ ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ),
              ψ.IsPrimitive ∧ DirichletCharacter.changeLevel hu_dvd ψ = χ := by
          intro c hc hcd ψ₀ hpr₀ heq₀
          subst hc
          exact ⟨ψ₀, hpr₀, heq₀⟩
        exact hstep hcond_eq χ.conductor_dvd_level χ.primitiveCharacter
          χ.primitiveCharacter_isPrimitive χ.changeLevel_primitiveCharacter
      obtain ⟨ψ, hψ_pr, hψ_eq⟩ := hcast_prim
      exact ⟨ψ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ_pr⟩), hψ_eq⟩
    · intro ψ _
      have hN_u : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcopN_d
      have hN_u' : IsUnit (N : ZMod (∏ ℓ ∈ U, ℓ)) := (ZMod.isUnit_iff_coprime N (∏ ℓ ∈ U, ℓ)).mpr
        (coprime_prod_primes_of_not_dvd hU_pr (fun ℓ hℓ => hcopN ℓ (hDE (hUD hℓ))))
      have hcl_N : (DirichletCharacter.changeLevel hu_dvd ψ) (N : ZMod d) = ψ (N : ZMod (∏ ℓ ∈ U, ℓ)) := by
        obtain ⟨v, hv⟩ := hN_u
        rw [← hv, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hu_dvd v, hv, ZMod.cast_natCast hu_dvd]
      have hN_inv : (DirichletCharacter.changeLevel hu_dvd ψ) (N : ZMod d)⁻¹ =
          ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ := by
        have hinv1 : (DirichletCharacter.changeLevel hu_dvd ψ) (N : ZMod d)⁻¹ =
            ((DirichletCharacter.changeLevel hu_dvd ψ) (N : ZMod d))⁻¹ := by
          obtain ⟨v, hv⟩ := hN_u
          rw [← hv, ZMod.inv_coe_unit]
          exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
        have hinv2 : ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ = (ψ (N : ZMod (∏ ℓ ∈ U, ℓ)))⁻¹ := by
          obtain ⟨v, hv⟩ := hN_u'
          rw [← hv, ZMod.inv_coe_unit]
          exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
        rw [hinv1, hinv2, hcl_N]
      have hm_eq : (DirichletCharacter.changeLevel hu_dvd ψ) (m : ZMod d) = ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) := by
        obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime m d).mpr hcopM_d
        rw [← hv, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hu_dvd v, hv, ZMod.cast_natCast hu_dvd]
      rw [hN_inv, hm_eq]

  calc ∑ D ∈ E.powerset, (coeff D : ℂ) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (∏ ℓ ∈ D, ℓ) => χ ≠ 1),
            χ (N : ZMod (∏ ℓ ∈ D, ℓ))⁻¹ * χ (m : ZMod (∏ ℓ ∈ D, ℓ))
      = ∑ D ∈ E.powerset, (coeff D : ℂ) *
          ∑ U ∈ D.powerset.filter Finset.Nonempty,
            ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => ψ.IsPrimitive),
              ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ * ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) :=
        Finset.sum_congr rfl fun D hD => by rw [hinner D hD]
    _ = ∑ D ∈ E.powerset, ∑ U ∈ E.powerset.filter Finset.Nonempty,
          (if U ⊆ D then (coeff D : ℂ) else 0) *
            ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => ψ.IsPrimitive),
              ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ * ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) := by
        refine Finset.sum_congr rfl fun D hD => ?_
        rw [Finset.mul_sum]
        have hsub_pow : D.powerset.filter Finset.Nonempty =
            (E.powerset.filter Finset.Nonempty).filter (fun U => U ⊆ D) := by
          ext U
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun ⟨hUD, hne⟩ => ⟨⟨hUD.trans (Finset.mem_powerset.mp hD), hne⟩, hUD⟩,
            fun ⟨⟨_, hne⟩, hUD⟩ => ⟨hUD, hne⟩⟩
        rw [hsub_pow, Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ => by split_ifs <;> simp
    _ = ∑ U ∈ E.powerset.filter Finset.Nonempty,
          (upperConductorCoeff coeff E U : ℂ) *
            ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ) => ψ.IsPrimitive),
              ψ (N : ZMod (∏ ℓ ∈ U, ℓ))⁻¹ * ψ (m : ZMod (∏ ℓ ∈ U, ℓ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        unfold upperConductorCoeff
        push_cast
        refine Finset.sum_congr rfl fun D _ => by split_ifs <;> simp

def trapezoidPrimeSum (a b wLo wHi : ℝ) (N : ℕ) {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (b + wHi)))).filter (fun p => p.Prime ∧ ¬ p ∣ N),
    ((trapezoidWindow a b wLo wHi (Real.log (p : ℝ)) : ℝ) : ℂ) *
      ψ (p : ZMod f) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))

def trapezoidPsiSum (a b wLo wHi : ℝ) {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 (Nat.floor (Real.exp (b + wHi))),
    (((Λ n / Real.log (n : ℝ)) * trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) : ℝ) : ℂ) *
      ψ (n : ZMod f) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))

def higherPrimePowerFeeReal (lo : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (3 : ℕ) 24,
    let half : ℝ := (k : ℝ) / 2
    let start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
    (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ)) +
  (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) /
    (25 * (1 - Real.exp (-Real.log 2 / 2)))

private lemma sum_Icc_rpow_neg_le_integral {m₀ M : ℕ} {α : ℝ} (hm₀ : 1 ≤ m₀) (hα : 1 < α) :
    ∑ m ∈ Finset.Icc m₀ M, ((m : ℝ) ^ (-α)) ≤
      (m₀ : ℝ) ^ (-α) + (m₀ : ℝ) ^ (1 - α) / (α - 1) := by
  by_cases hle : m₀ ≤ M
  · have hstep : ∀ k : ℕ, 1 ≤ k →
        ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-α) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hmono : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ x ^ (-α) := by
        intro x hx
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos hx.1) hx.2 (by linarith)
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
        exact (Real.continuousAt_rpow_const x (-α) (Or.inl (lt_of_lt_of_le hk_pos hx.1).ne')).continuousWithinAt
      have hle_int := intervalIntegral.integral_mono_on (by push_cast; linarith)
        intervalIntegrable_const hint (fun x hx => hmono x (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]; exact hx))
      simpa [intervalIntegral.integral_const] using hle_int

    have hsplit : ∑ m ∈ Finset.Icc m₀ M, (m : ℝ) ^ (-α) =
        (m₀ : ℝ) ^ (-α) + ∑ m ∈ Finset.Icc (m₀ + 1) M, (m : ℝ) ^ (-α) := by
      have hm₀_mem : m₀ ∈ Finset.Icc m₀ M := Finset.mem_Icc.mpr ⟨le_rfl, hle⟩
      rw [← Finset.add_sum_erase _ _ hm₀_mem]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; lia
    rw [hsplit]
    refine add_le_add le_rfl ?_
    have hsum_int :
        ∑ m ∈ Finset.Icc (m₀ + 1) M, (m : ℝ) ^ (-α) ≤
          ∫ x in (m₀ : ℝ)..(M : ℝ), x ^ (-α) := by
      have hrew : ∑ m ∈ Finset.Icc (m₀ + 1) M, (m : ℝ) ^ (-α) =
          ∑ k ∈ Finset.range (M - m₀), (((m₀ + k) + 1 : ℕ) : ℝ) ^ (-α) := by
        refine Finset.sum_nbij (fun m => m - (m₀ + 1)) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by lia)
        · intro a ha b hb h
          rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; lia
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨m₀ + k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by lia, by lia⟩), by lia⟩
        · intro m hm
          rw [Finset.mem_Icc] at hm
          congr 1; exact_mod_cast (by lia : m = m₀ + (m - (m₀ + 1)) + 1)
      rw [hrew]
      have htel :
          ∑ k ∈ Finset.range (M - m₀), ∫ x in ((m₀ + k : ℕ) : ℝ)..(((m₀ + k) + 1 : ℕ) : ℝ), x ^ (-α) =
            ∫ x in (m₀ : ℝ)..(M : ℝ), x ^ (-α) := by
        have h1 : ∀ n : ℕ,
            ∑ k ∈ Finset.range n, ∫ x in ((m₀ + k : ℕ) : ℝ)..(((m₀ + k) + 1 : ℕ) : ℝ), x ^ (-α) =
              ∫ x in (m₀ : ℝ)..((m₀ + n : ℕ) : ℝ), x ^ (-α) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            have ha_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
            have hint1 : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume (m₀ : ℝ) ((m₀ + n : ℕ) : ℝ) := by
              refine ContinuousOn.intervalIntegrable fun x hx => ?_
              rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right m₀ n)] at hx
              exact (Real.continuousAt_rpow_const x (-α) (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt
            have hint2 : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume ((m₀ + n : ℕ) : ℝ) (((m₀ + n) + 1 : ℕ) : ℝ) := by
              refine ContinuousOn.intervalIntegrable fun x hx => ?_
              rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
              have hb_pos : (0 : ℝ) < ((m₀ + n : ℕ) : ℝ) := by exact_mod_cast (by lia : 0 < m₀ + n)
              exact (Real.continuousAt_rpow_const x (-α) (Or.inl (lt_of_lt_of_le hb_pos hx.1).ne')).continuousWithinAt
            rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
            push_cast
            rw [add_assoc]
        have := h1 (M - m₀)
        have hadd : m₀ + (M - m₀) = M := by lia
        rwa [hadd] at this
      rw [← htel]
      exact Finset.sum_le_sum fun k _ => hstep (m₀ + k) (by lia)

    have hval : ∫ x in (m₀ : ℝ)..(M : ℝ), x ^ (-α) =
        ((M : ℝ) ^ (1 - α) - (m₀ : ℝ) ^ (1 - α)) / (1 - α) := by
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm₀ hle)
      have h0_nmem : (0 : ℝ) ∉ Set.uIcc (m₀ : ℝ) (M : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hle), Set.mem_Icc]
        rintro ⟨h1, _⟩; linarith
      have heval := integral_rpow (a := (m₀ : ℝ)) (b := (M : ℝ)) (r := -α) (Or.inr ⟨by linarith, h0_nmem⟩)
      rw [show -α + 1 = 1 - α by ring] at heval
      exact heval
    refine hsum_int.trans ?_
    rw [hval]
    have hM_nn : 0 ≤ (M : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg M) _
    have hrew : ((M : ℝ) ^ (1 - α) - (m₀ : ℝ) ^ (1 - α)) / (1 - α) =
        ((m₀ : ℝ) ^ (1 - α) - (M : ℝ) ^ (1 - α)) / (α - 1) := by
      field_simp [(show (1 : ℝ) - α ≠ 0 by linarith), (show α - 1 ≠ 0 by linarith)]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · have hemp : Finset.Icc m₀ M = ∅ := Finset.Icc_eq_empty hle
    rw [hemp, Finset.sum_empty]
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
    positivity

theorem norm_trapezoidPrimeSum_sub_psi_le {a b wLo wHi bCell : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 1 ≤ a - wLo) (hab : a ≤ b)
    {N : ℕ} (hN_pos : 0 < N) (hlogN : Real.log (N : ℝ) ≤ bCell)
    {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    let lo := a - wLo
    let hi := b + wHi
    ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ ≤
      bCell * (Real.exp (-lo / 2) / lo) +
      (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
            (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
      higherPrimePowerFeeReal lo := by
  intro lo hi
  set M : ℕ := Nat.floor (Real.exp hi)
  have hlo_pos : 0 < lo := by linarith
  have hhi_ge_lo : lo ≤ hi := by dsimp [lo, hi]; linarith
  let term : ℕ → ℂ := fun n =>
    (((Λ n / Real.log (n : ℝ)) * trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) : ℝ) : ℂ) *
      ψ (n : ZMod f) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))

  have hprime_eq :
      trapezoidPrimeSum a b wLo wHi N ψ t =
      ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N), term p := by
    unfold trapezoidPrimeSum
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
    dsimp [term]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlog_ne, one_mul]

  have hdiff_eq :
      trapezoidPsiSum a b wLo wHi ψ t - trapezoidPrimeSum a b wLo wHi N ψ t =
      (∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p) +
      (∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n) := by
    rw [hprime_eq]
    unfold trapezoidPsiSum
    change (∑ n ∈ Finset.Icc 2 M, term n) - ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N), term p = _
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 M) (fun n => n.Prime) term).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not ((Finset.Icc 2 M).filter Nat.Prime) (fun p => ¬ p ∣ N) term).symm
    have hf1 : ((Finset.Icc 2 M).filter Nat.Prime).filter (fun p => ¬ p ∣ N) =
        (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by
      ext p; simp [and_assoc]
    have hf2 : ((Finset.Icc 2 M).filter Nat.Prime).filter (fun p => ¬ ¬ p ∣ N) =
        (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N) := by
      ext p; simp [and_assoc]
    rw [hf1, hf2] at hsplit2
    rw [hsplit1, hsplit2]; ring
  rw [norm_sub_rev, hdiff_eq]

  have hterm_norm : ∀ n : ℕ, 2 ≤ n →
      ‖term n‖ ≤ (Λ n / Real.log (n : ℝ)) * trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro n hn
    have hn_pos : 0 < n := by lia
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < n))
    have hfac_nn : 0 ≤ (Λ n / Real.log (n : ℝ)) * trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) :=
      mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le)
        (trapezoidWindow_nonneg _ _ _ _ _)
    dsimp [term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_nn,
      Complex.norm_natCast_cpow_of_pos hn_pos]
    have hre : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
    rw [hre]
    calc _ ≤ ((Λ n / Real.log (n : ℝ)) * trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) * 1) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hfac_nn)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = _ := by ring

  have homit :
      ‖∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p‖ ≤
        bCell * (Real.exp (-lo / 2) / lo) := by
    set S_om := (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N ∧ lo < Real.log (p : ℝ))
    have hsum_eq :
        ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p =
        ∑ p ∈ S_om, term p := by
      symm
      refine Finset.sum_subset (fun p hp => by
        simp only [S_om, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩) fun p hp hnot => ?_
      have hle : Real.log (p : ℝ) ≤ lo := by
        by_contra hgt
        exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
          (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2, not_le.mp hgt⟩)
      dsimp [term]
      rw [trapezoidWindow_eq_zero_of_le hle]
      simp
    rw [hsum_eq]
    have hprod_dvd : (∏ p ∈ S_om, p) ∣ N := by
      have haux : ∀ T : Finset ℕ, T ⊆ S_om → (∏ p ∈ T, p) ∣ N := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p T hpT ih =>
          rw [Finset.prod_insert hpT]
          have hpS := hT (Finset.mem_insert_self p T)
          have hT' : T ⊆ S_om := fun q hq => hT (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes (Finset.mem_filter.mp hpS).2.1
                (Finset.mem_filter.mp (hT' hq)).2.1).mpr (fun h => hpT (h ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd (Finset.mem_filter.mp hpS).2.2.1 (ih hT')
      exact haux S_om (Finset.Subset.refl _)
    have hcard_om : (S_om.card : ℝ) ≤ bCell / lo := by
      rw [le_div_iff₀ hlo_pos]
      have hprod_le : ((∏ p ∈ S_om, p : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hN_pos hprod_dvd
      have hexp_le : (Real.exp lo) ^ S_om.card ≤ ((∏ p ∈ S_om, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, ← Finset.prod_const (s := S_om) (b := Real.exp lo)]
        refine prod_le_prod_real S_om (fun _ _ => (Real.exp_pos lo).le) fun p hp => ?_
        have hlt := (Finset.mem_filter.mp hp).2.2.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.1.pos
        have := Real.exp_le_exp.mpr hlt.le
        rwa [Real.exp_log hp_pos] at this
      have hlog := Real.log_le_log (pow_pos (Real.exp_pos lo) S_om.card) (hexp_le.trans hprod_le)
      rw [Real.log_pow, Real.log_exp] at hlog
      linarith
    calc ‖∑ p ∈ S_om, term p‖
        ≤ ∑ p ∈ S_om, ‖term p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S_om, Real.exp (-lo / 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := (Finset.mem_filter.mp hp).2.1
          have hlog_gt := (Finset.mem_filter.mp hp).2.2.2
          have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
          refine (hterm_norm p hp_pr.two_le).trans ?_
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlog_ne, one_mul]
          have hw1 := trapezoidWindow_le_one a b wLo wHi (Real.log (p : ℝ))
          have hp_rpow : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-lo / 2) := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
            rw [Real.rpow_def_of_pos hp_pos]
            exact Real.exp_le_exp.mpr (by linarith)
          exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _) hw1).trans hp_rpow
      _ = (S_om.card : ℝ) * Real.exp (-lo / 2) := by simp
      _ ≤ (bCell / lo) * Real.exp (-lo / 2) := mul_le_mul_of_nonneg_right hcard_om (Real.exp_pos _).le
      _ = bCell * (Real.exp (-lo / 2) / lo) := by ring

  have hpp :
      ‖∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n‖ ≤
        (1 / 2 : ℝ) *
          (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
              (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
        higherPrimePowerFeeReal lo := by
    let S_pp : Finset ℕ := (Finset.Icc 2 M).filter (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime ∧ lo < Real.log (n : ℝ))
    have hsum_pp :
        ∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n = ∑ n ∈ S_pp, term n := by
      symm
      refine Finset.sum_subset (fun n hn => by
        simp only [S_pp, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2.1⟩) fun n hn hnot => ?_
      obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hn
      by_cases hpp_n : IsPrimePow n
      · have hle : Real.log (n : ℝ) ≤ lo := by
          by_contra hgt
          exact hnot (Finset.mem_filter.mpr ⟨hnI, hpp_n, hnp, not_le.mp hgt⟩)
        dsimp [term]
        rw [trapezoidWindow_eq_zero_of_le hle]; simp
      · dsimp [term]
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp_n]; simp
    rw [hsum_pp]

    let Kmax : ℕ := max 24 M
    let pairSet : Finset (ℕ × ℕ) :=
      (Finset.Icc 2 M ×ˢ Finset.Icc 2 Kmax).filter fun pk =>
        pk.1.Prime ∧ pk.1 ^ pk.2 ∈ S_pp
    have hbij : ∑ n ∈ S_pp, ‖term n‖ = ∑ pk ∈ pairSet, ‖term (pk.1 ^ pk.2)‖ := by
      symm
      refine Finset.sum_nbij (fun pk => pk.1 ^ pk.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro pk hpk; exact (Finset.mem_filter.mp hpk).2.2
      · intro pk₁ h₁ pk₂ h₂ heq
        dsimp only at heq
        have hp₁ := (Finset.mem_filter.mp h₁).2.1
        have hp₂ := (Finset.mem_filter.mp h₂).2.1
        have hk₁ : 1 ≤ pk₁.2 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2).1; lia
        have hk₂ : 1 ≤ pk₂.2 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2).1; lia
        have hp_eq : pk₁.1 = pk₂.1 := by
          have hdvd : pk₁.1 ∣ pk₂.1 ^ pk₂.2 := heq ▸ dvd_pow_self pk₁.1 (by lia)
          exact (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
        have hk_eq : pk₁.2 = pk₂.2 := by
          rw [hp_eq] at heq
          exact Nat.pow_right_injective hp₂.two_le heq
        exact Prod.ext hp_eq hk_eq
      · intro n hn
        obtain ⟨hnI, hpp_n, hnp, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
        obtain ⟨p, k, hp_pr, hk_pos, hpk⟩ := (isPrimePow_nat_iff n).mp hpp_n
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by lia
          subst hk1; rw [pow_one] at hpk; exact hnp (hpk ▸ hp_pr)
        have hpM : p ≤ M := by
          have : p ≤ p ^ k := Nat.le_self_pow (by lia) p
          have hleM := (Finset.mem_Icc.mp hnI).2
          lia
        have hkM : k ≤ Kmax := by
          have h2k : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
          have hpk_ge : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_pr.two_le k
          have hleM := (Finset.mem_Icc.mp hnI).2
          have : k ≤ M := by lia
          exact le_trans this (le_max_right 24 M)
        refine ⟨(p, k), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hpM⟩, Finset.mem_Icc.mpr ⟨hk2, hkM⟩⟩, hp_pr, ?_⟩), hpk⟩
        rwa [hpk]

    have hsplit_k :
        ∑ pk ∈ pairSet, ‖term (pk.1 ^ pk.2)‖ =
        (∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), ‖term (pk.1 ^ pk.2)‖) +
        (∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), ‖term (pk.1 ^ pk.2)‖) := by
      have h := (Finset.sum_filter_add_sum_filter_not pairSet (fun pk => pk.2 = 2) (fun pk => ‖term (pk.1 ^ pk.2)‖)).symm
      rw [h]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext pk
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hpk, hne⟩ => ⟨hpk, ?_⟩, fun ⟨hpk, hge⟩ => ⟨hpk, by lia⟩⟩
      have hk2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpk).1).2).1
      lia

    have hpk_bound : ∀ p k : ℕ, p.Prime → 2 ≤ k →
        ‖term (p ^ k)‖ ≤ (1 / (k : ℝ)) * (p : ℝ) ^ (-((k : ℝ) / 2)) := by
      intro p k hp hk
      have hpk_ge2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by lia) p)
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      have hlogpk : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have hlam : Λ (p ^ k) / Real.log ((p ^ k : ℕ) : ℝ) = 1 / (k : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by lia),
          ArithmeticFunction.vonMangoldt_apply_prime hp, hlogpk]
        field_simp [hlogp_pos.ne', (show (k : ℝ) ≠ 0 by positivity)]
      have hrpow : ((p ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (p : ℝ) ^ (-((k : ℝ) / 2)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p)]
        congr 1; ring
      refine (hterm_norm (p ^ k) hpk_ge2).trans ?_
      rw [hlam, hrpow]
      have hw1 := trapezoidWindow_le_one a b wLo wHi (Real.log ((p ^ k : ℕ) : ℝ))
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (by positivity) hw1))
        (Real.rpow_nonneg (Nat.cast_nonneg p) _)

    have hsq_le :
        ∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), ‖term (pk.1 ^ pk.2)‖ ≤
          (1 / 2 : ℝ) *
            ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
                (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      let P2 : Finset ℕ := (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
        (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ))
      have hinj2 : Set.InjOn Prod.fst ((pairSet.filter (fun pk => pk.2 = 2)) : Set (ℕ × ℕ)) := by
        intro x hx y hy h
        have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        exact Prod.ext h (hx2.trans hy2.symm)
      have himg2 : (pairSet.filter (fun pk => pk.2 = 2)).image Prod.fst ⊆ P2 := by
        intro p hp
        obtain ⟨⟨p', k'⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hpair, hk2⟩ := Finset.mem_filter.mp hmem
        dsimp at hk2; subst hk2
        obtain ⟨_, hp_pr, hS⟩ := Finset.mem_filter.mp hpair
        obtain ⟨hnI, _, _, hlog_gt⟩ := Finset.mem_filter.mp hS
        have hp_le_M : p' ^ 2 ≤ M := (Finset.mem_Icc.mp hnI).2
        have hp2_le_exp : ((p' : ℝ) ^ 2) ≤ Real.exp hi := by
          have : ((p' ^ 2 : ℕ) : ℝ) ≤ Real.exp hi :=
            (Nat.cast_le.mpr hp_le_M).trans (Nat.floor_le (Real.exp_pos hi).le)
          simpa [Nat.cast_pow] using this
        have hp_le_exp_half : (p' : ℝ) ≤ Real.exp (hi / 2) := by
          have hsq : Real.exp (hi / 2) ^ 2 = Real.exp hi := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          nlinarith [Real.exp_pos (hi / 2), Nat.cast_nonneg (α := ℝ) p']
        have hlog_ge : lo / 2 ≤ Real.log (p' : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow] at hlog_gt
          push_cast at hlog_gt; linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, Nat.le_floor hp_le_exp_half⟩,
          hp_pr, hlog_ge⟩
      calc ∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), ‖term (pk.1 ^ pk.2)‖
          ≤ ∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), (1 / 2 : ℝ) * ((1 : ℝ) / (pk.1 : ℝ)) := by
            refine Finset.sum_le_sum fun pk hpk => ?_
            obtain ⟨hpair, hk2⟩ := Finset.mem_filter.mp hpk
            have hp_pr := (Finset.mem_filter.mp hpair).2.1
            rw [hk2]
            refine (hpk_bound pk.1 2 hp_pr le_rfl).trans_eq ?_
            have hexp : -(((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) := by norm_num
            rw [hexp, Real.rpow_neg_one, one_div]
            push_cast; ring
        _ = ∑ p ∈ (pairSet.filter (fun pk => pk.2 = 2)).image Prod.fst, (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) :=
            (Finset.sum_image (f := fun p : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)))
              (fun x hx y hy h => hinj2 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)).symm
        _ ≤ ∑ p ∈ P2, (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg2 (fun _ _ _ => by positivity)

    have hhi_le :
        ∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), ‖term (pk.1 ^ pk.2)‖ ≤
          higherPrimePowerFeeReal lo := by

      have hper_k : ∀ k ∈ Finset.Icc 3 Kmax,
          ∑ p ∈ (Finset.Icc 2 M).filter (fun p : ℕ => p.Prime ∧ p ^ k ∈ S_pp),
              (1 / (k : ℝ)) * (p : ℝ) ^ (-((k : ℝ) / 2)) ≤
            let half : ℝ := (k : ℝ) / 2
            let start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
            (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ) := by
        intro k hk
        dsimp only
        set half : ℝ := (k : ℝ) / 2
        set start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
        have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        have hhalf : 1 < half := by
          have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          dsimp [half]; linarith
        set m₀ : ℕ := Nat.ceil (Real.exp start)
        have hstart_ge2 : Real.log 2 ≤ start := le_max_right _ _
        have hexp_start_ge2 : (2 : ℝ) ≤ Real.exp start := by
          have := Real.exp_le_exp.mpr hstart_ge2
          rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
        have hm₀_ge2 : 2 ≤ m₀ := by
          have : (2 : ℝ) ≤ (m₀ : ℝ) := hexp_start_ge2.trans (Nat.le_ceil _)
          exact_mod_cast this
        have hm₀_ge_exp : Real.exp start ≤ (m₀ : ℝ) := Nat.le_ceil _
        have hsub_m : (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ^ k ∈ S_pp) ⊆ Finset.Icc m₀ M := by
          intro p hp
          obtain ⟨hpI, hp_pr, hS⟩ := Finset.mem_filter.mp hp
          have hlog_gt := (Finset.mem_filter.mp hS).2.2.2
          rw [Nat.cast_pow, Real.log_pow] at hlog_gt
          have hlogp_ge1 : lo / (k : ℝ) ≤ Real.log (p : ℝ) := by
            rw [div_le_iff₀ (by exact_mod_cast (by lia : 0 < k))]; linarith
          have hlogp_ge2 : Real.log 2 ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast hp_pr.two_le)
          have hstart_le : start ≤ Real.log (p : ℝ) := max_le hlogp_ge1 hlogp_ge2
          have hexp_le : Real.exp start ≤ (p : ℝ) := by
            have := Real.exp_le_exp.mpr hstart_le
            rwa [Real.exp_log (Nat.cast_pos.mpr hp_pr.pos)] at this
          exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hexp_le, (Finset.mem_Icc.mp hpI).2⟩
        rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1 : ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ^ k ∈ S_pp), (p : ℝ) ^ (-half) ≤
            ∑ m ∈ Finset.Icc m₀ M, (m : ℝ) ^ (-half) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have h2 := sum_Icc_rpow_neg_le_integral (M := M) (α := half) (by lia : 1 ≤ m₀) hhalf
        have hr1 : (m₀ : ℝ) ^ (-half) ≤ Real.exp (-half * start) := by
          have := Real.rpow_le_rpow_of_nonpos (Real.exp_pos start) hm₀_ge_exp (by linarith : -half ≤ 0)
          rwa [← Real.exp_mul, mul_comm start (-half)] at this
        have hr2 : (m₀ : ℝ) ^ (1 - half) ≤ Real.exp ((1 - half) * start) := by
          have := Real.rpow_le_rpow_of_nonpos (Real.exp_pos start) hm₀_ge_exp (by linarith : 1 - half ≤ 0)
          rwa [← Real.exp_mul, mul_comm start (1 - half)] at this
        exact h1.trans (h2.trans (add_le_add hr1 (div_le_div_of_nonneg_right hr2 (by linarith))))

      have hgroup :
          ∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), ‖term (pk.1 ^ pk.2)‖ ≤
            ∑ k ∈ Finset.Icc 3 Kmax,
              let half : ℝ := (k : ℝ) / 2
              let start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
              (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ) := by
        have hle1 :
            ∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), ‖term (pk.1 ^ pk.2)‖ ≤
            ∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), (1 / (pk.2 : ℝ)) * (pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2)) :=
          Finset.sum_le_sum fun pk hpk => by
            obtain ⟨hpair, hk3⟩ := Finset.mem_filter.mp hpk
            exact hpk_bound pk.1 pk.2 (Finset.mem_filter.mp hpair).2.1 (by lia)
        have hswap :
            ∑ pk ∈ pairSet.filter (fun pk => 3 ≤ pk.2), (1 / (pk.2 : ℝ)) * (pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2)) =
            ∑ k ∈ Finset.Icc 3 Kmax,
              ∑ p ∈ (Finset.Icc 2 M).filter (fun p : ℕ => p.Prime ∧ p ^ k ∈ S_pp),
                (1 / (k : ℝ)) * (p : ℝ) ^ (-((k : ℝ) / 2)) := by
          have hset : pairSet.filter (fun pk => 3 ≤ pk.2) =
              (Finset.Icc 3 Kmax).biUnion (fun k =>
                ((Finset.Icc 2 M).filter (fun p : ℕ => p.Prime ∧ p ^ k ∈ S_pp)).map
                  ⟨fun p => (p, k), fun _ _ h => (Prod.mk.inj h).1⟩) := by
            ext ⟨p, k⟩
            simp only [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_biUnion, Finset.mem_map]
            constructor
            · rintro ⟨⟨⟨⟨hp2, hpM⟩, ⟨_, hkK⟩⟩, hp_pr, hS⟩, hk3⟩
              exact ⟨k, ⟨hk3, hkK⟩, p, ⟨⟨hp2, hpM⟩, hp_pr, hS⟩, rfl⟩
            · rintro ⟨k', ⟨hk3, hkK⟩, p', ⟨⟨hp2, hpM⟩, hp_pr, hS⟩, hmk⟩
              rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
              exact ⟨⟨⟨⟨hp2, hpM⟩, ⟨by lia, hkK⟩⟩, hp_pr, hS⟩, hk3⟩
          rw [hset, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_map]; rfl
          · intro k₁ _ k₂ _ hne
            refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
            obtain ⟨_, _, h2'⟩ := Finset.mem_map.mp h2
            exact hne (Prod.mk.inj h2').2.symm
        exact hle1.trans (hswap ▸ Finset.sum_le_sum hper_k)

      have hK24 : 24 ≤ Kmax := le_max_left 24 M
      have hsplit24 :
          (Finset.Icc 3 Kmax) = Finset.Icc 3 24 ∪ Finset.Icc 25 Kmax := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; lia
      have hdisj24 : Disjoint (Finset.Icc 3 24) (Finset.Icc 25 Kmax) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; lia
      refine hgroup.trans ?_
      rw [hsplit24, Finset.sum_union hdisj24]
      unfold higherPrimePowerFeeReal
      refine add_le_add le_rfl ?_

      set r : ℝ := Real.exp (-Real.log 2 / 2)
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_lt1 : r < 1 := by
        dsimp [r]; rw [Real.exp_lt_one_iff]
        have := Real.log_pos one_lt_two; linarith
      have hterm25 : ∀ k ∈ Finset.Icc 25 Kmax,
          (let half : ℝ := (k : ℝ) / 2
           let start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
           (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ)) ≤
          ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / 25) *
            r ^ (k - 25) := by
        intro k hk
        have hk25 : 25 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk25R : (25 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk25
        set half : ℝ := (k : ℝ) / 2
        set start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
        have hst : Real.log 2 ≤ start := le_max_right _ _
        have hhalf25 : (25 : ℝ) / 2 ≤ half := by dsimp [half]; linarith
        have he1 : Real.exp (-half * start) ≤ Real.exp (-half * Real.log 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have he2 : Real.exp ((1 - half) * start) ≤ Real.exp ((1 - half) * Real.log 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have he2_eq : Real.exp ((1 - half) * Real.log 2) = 2 * Real.exp (-half * Real.log 2) := by
          rw [show (1 - half) * Real.log 2 = Real.log 2 + (-half * Real.log 2) by ring,
            Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        have hpow_eq : Real.exp (-half * Real.log 2) = Real.exp (-((25 : ℝ) / 2) * Real.log 2) * r ^ (k - 25) := by
          dsimp [r, half]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          have hsub : ((k - 25 : ℕ) : ℝ) = (k : ℝ) - 25 := Nat.cast_sub hk25
          rw [hsub]; ring
        have hdiv_half : 2 / (half - 1) ≤ 2 / ((25 : ℝ) / 2 - 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have hnum : Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1) ≤
            (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-half * Real.log 2) := by
          calc Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)
              ≤ Real.exp (-half * Real.log 2) + (2 * Real.exp (-half * Real.log 2)) / (half - 1) := add_le_add he1 (div_le_div_of_nonneg_right (he2.trans_eq he2_eq) (by linarith))
            _ = (1 + 2 / (half - 1)) * Real.exp (-half * Real.log 2) := by ring
            _ ≤ (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-half * Real.log 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        calc (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ)
            ≤ ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-half * Real.log 2)) / 25 :=
              div_le_div₀ (by positivity) hnum (by norm_num) hk25R
          _ = ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / 25) * r ^ (k - 25) := by
              rw [hpow_eq]; ring
      have hgeom : ∑ k ∈ Finset.Icc 25 Kmax, r ^ (k - 25) ≤ 1 / (1 - r) := by
        by_cases h25 : 25 ≤ Kmax
        · have hrew : ∑ k ∈ Finset.Icc 25 Kmax, r ^ (k - 25) =
              ∑ j ∈ Finset.range (Kmax - 25 + 1), r ^ j := by
            refine Finset.sum_nbij (fun k => k - 25) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by lia)
            · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; lia
            · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
              exact ⟨j + 25, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by lia, by lia⟩), by lia⟩
          rw [hrew, geom_sum_eq hr_lt1.ne]
          have h1 : (r ^ (Kmax - 25 + 1) - 1) / (r - 1) = (1 - r ^ (Kmax - 25 + 1)) / (1 - r) := by
            have hne1 : r - 1 ≠ 0 := by linarith
            have hne2 : (1 : ℝ) - r ≠ 0 := by linarith
            field_simp [hne1, hne2]; ring
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (Kmax - 25 + 1)]) (by linarith)
        · have hemp : Finset.Icc 25 Kmax = ∅ := Finset.Icc_eq_empty h25
          rw [hemp, Finset.sum_empty]
          exact div_nonneg zero_le_one (by linarith)
      calc ∑ k ∈ Finset.Icc 25 Kmax,
              (let half : ℝ := (k : ℝ) / 2
               let start : ℝ := max (lo / (k : ℝ)) (Real.log 2)
               (Real.exp (-half * start) + Real.exp ((1 - half) * start) / (half - 1)) / (k : ℝ))
          ≤ ∑ k ∈ Finset.Icc 25 Kmax,
              ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / 25) * r ^ (k - 25) :=
            Finset.sum_le_sum hterm25
        _ = ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / 25) *
              ∑ k ∈ Finset.Icc 25 Kmax, r ^ (k - 25) := by rw [← Finset.mul_sum]
        _ ≤ ((1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / 25) * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) / (25 * (1 - r)) := by
            have hne2 : (1 : ℝ) - r ≠ 0 := by linarith
            field_simp [hne2]
        _ = (1 + 2 / ((25 : ℝ) / 2 - 1)) * Real.exp (-((25 : ℝ) / 2) * Real.log 2) /
              (25 * (1 - Real.exp (-Real.log 2 / 2))) := rfl
    exact (norm_sum_le _ _).trans (by rw [hbij, hsplit_k]; exact add_le_add hsq_le hhi_le)
  exact (norm_add_le _ _).trans (by linarith)

def trapezoidFourierEnvelope (a b wLo wHi ξ : ℝ) : ℝ :=
  let zero := windowIntegral a b wLo wHi
  if ξ ≤ 0 then zero
  else
    let lo := a - wLo
    let hi := b + wHi
    let first := (2 / a) / ξ
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    let second := (jumps + variation) / ξ ^ 2
    let pieces :=
      (min (1 / a) ((2 / (wLo * lo)) / ξ) +
       min (1 / b) ((2 * hi / (wHi * b ^ 2)) / ξ) +
       min (1 / a - 1 / b) ((2 / a ^ 2) / ξ)) / ξ
    min (min zero (min first second)) pieces

theorem norm_trapezoidFourier_le_envelope {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (ξ : ℝ) :
    ‖trapezoidFourier a b wLo wHi ξ‖ ≤ trapezoidFourierEnvelope a b wLo wHi |ξ| := by
  unfold trapezoidFourierEnvelope
  by_cases h0 : ξ = 0
  · subst h0
    simp only [abs_zero, le_refl, ↓reduceIte]
    exact norm_trapezoidFourier_le_windowIntegral hwLo hwHi hlo hab 0
  · have habs_pos : 0 < |ξ| := abs_pos.mpr h0
    simp only [not_le.mpr habs_pos, ↓reduceIte]
    have h0' := norm_trapezoidFourier_le_windowIntegral hwLo hwHi hlo hab ξ
    have h1' := norm_trapezoidFourier_le_first hwLo hwHi hlo hab h0
    have h2' := norm_trapezoidFourier_le_second hwLo hwHi hlo hab h0
    have h3' := norm_trapezoidFourier_le_pieces hwLo hwHi hlo hab h0
    rw [← sq_abs ξ] at h2'
    exact le_min (le_min h0' (le_min h1' h2')) h3'

theorem trapezoidFourierEnvelope_nonneg {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (ξ : ℝ) :
    0 ≤ trapezoidFourierEnvelope a b wLo wHi ξ := by
  by_cases h0 : ξ ≤ 0
  · unfold trapezoidFourierEnvelope
    simp only [h0, ↓reduceIte]
    exact (norm_nonneg _).trans (norm_trapezoidFourier_le_windowIntegral hwLo hwHi hlo hab 0)
  · have hpos : 0 < ξ := not_le.mp h0
    have heq : |ξ| = ξ := abs_of_pos hpos
    rw [← heq]
    exact (norm_nonneg _).trans (norm_trapezoidFourier_le_envelope hwLo hwHi hlo hab ξ)

theorem trapezoidFourierEnvelope_antitone {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {x y : ℝ} (_hx : 0 ≤ x) (hxy : x ≤ y) :
    trapezoidFourierEnvelope a b wLo wHi y ≤ trapezoidFourierEnvelope a b wLo wHi x := by
  by_cases hx0 : x ≤ 0
  · unfold trapezoidFourierEnvelope
    simp only [hx0, ↓reduceIte]
    by_cases hy0 : y ≤ 0
    · simp only [hy0, ↓reduceIte]; exact le_rfl
    · simp only [hy0, ↓reduceIte]
      exact (min_le_left _ _).trans (min_le_left _ _)
  · have hx_pos : 0 < x := not_le.mp hx0
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    unfold trapezoidFourierEnvelope
    simp only [not_le.mpr hx_pos, not_le.mpr hy_pos, ↓reduceIte]
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hhi_pos : 0 < b + wHi := by linarith
    have hvar_nn : 0 ≤
        ((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
        ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
          (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi) := by
      have h1 : 1 / a ^ 2 ≤ 1 / (a - wLo) ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hlo 2) (pow_le_pow_left₀ hlo.le (by linarith) 2)
      have h2 : 1 / b ^ 2 ≤ 1 / a ^ 2 :=
        one_div_le_one_div_of_le (pow_pos ha_pos 2) (pow_le_pow_left₀ ha_pos.le hab 2)
      have h3 : 1 / (b + wHi) ^ 2 ≤ 1 / b ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hb_pos 2) (pow_le_pow_left₀ hb_pos.le (by linarith) 2)
      have hA : 0 ≤ (1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi := by positivity
      have hB : 0 ≤ (a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo :=
        div_nonneg (mul_nonneg hlo.le (by linarith)) hwLo.le
      have hC : 0 ≤ (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi :=
        div_nonneg (mul_nonneg hhi_pos.le (by linarith)) hwHi.le
      linarith
    have hfirst : (2 / a) / y ≤ (2 / a) / x :=
      div_le_div_of_nonneg_left (by positivity) hx_pos hxy
    have hsecond :
        (((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
          ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
            (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi)) / y ^ 2 ≤
        (((1 / (a - wLo) + 1 / a) / wLo + (1 / b + 1 / (b + wHi)) / wHi) +
          ((a - wLo) * (1 / (a - wLo) ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
            (b + wHi) * (1 / b ^ 2 - 1 / (b + wHi) ^ 2) / wHi)) / x ^ 2 :=
      div_le_div_of_nonneg_left hvar_nn (pow_pos hx_pos 2) (pow_le_pow_left₀ hx_pos.le hxy 2)
    have hp1 : min (1 / a) ((2 / (wLo * (a - wLo))) / y) ≤ min (1 / a) ((2 / (wLo * (a - wLo))) / x) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) hx_pos hxy)
    have hp2 : min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / y) ≤
        min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / x) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) hx_pos hxy)
    have hp3 : min (1 / a - 1 / b) ((2 / a ^ 2) / y) ≤ min (1 / a - 1 / b) ((2 / a ^ 2) / x) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) hx_pos hxy)
    have hp_nn : 0 ≤ min (1 / a) ((2 / (wLo * (a - wLo))) / y) +
        min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / y) +
        min (1 / a - 1 / b) ((2 / a ^ 2) / y) := by
      have h1 : 0 ≤ 1 / a - 1 / b := sub_nonneg.mpr (one_div_le_one_div_of_le ha_pos hab)
      exact add_nonneg (add_nonneg (le_min (by positivity) (by positivity))
        (le_min (by positivity) (by positivity))) (le_min h1 (by positivity))
    have hpieces :
        (min (1 / a) ((2 / (wLo * (a - wLo))) / y) +
         min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / y) +
         min (1 / a - 1 / b) ((2 / a ^ 2) / y)) / y ≤
        (min (1 / a) ((2 / (wLo * (a - wLo))) / x) +
         min (1 / b) ((2 * (b + wHi) / (wHi * b ^ 2)) / x) +
         min (1 / a - 1 / b) ((2 / a ^ 2) / x)) / x :=
      div_le_div₀ (by linarith) (by linarith) hx_pos hxy
    exact min_le_min (min_le_min le_rfl (min_le_min hfirst hsecond)) hpieces

def ValidZeroIntervalCoeff (α span centre coeff shiftLog : ℝ) : Prop :=
  ((α ^ 2 + (span / 2) ^ 2) / (2 * α) ≤ coeff ∧ Real.log (1 + centre / 4) ≤ shiftLog) ∨
  ∃ E : ℝ, 0 < E ∧ 0 < (314 / 100 : ℝ) - α / E - α / (span + E) ∧
    (span + 2 * E) / (2 * ((314 / 100 : ℝ) - α / E - α / (span + E))) ≤ coeff ∧
    Real.log (1 + (centre + span / 2 + E) / 4) ≤ shiftLog

end

end BuchstabSwitchingK2.FiniteSlabs
