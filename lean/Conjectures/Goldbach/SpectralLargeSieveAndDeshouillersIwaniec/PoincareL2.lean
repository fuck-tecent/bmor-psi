import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.LpHolomorphic
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.PoincareSeries
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Unfolding

/-!
# Poincare series as L2 vectors (blueprint section 3.15)

gap_and_operator Lemma 2.5 (orthogonality to constants) and Lemma 6.6 (holomorphy into L2),
plus the unfolded inner product against bounded invariant functions and holomorphy of
finite combinations with holomorphic coefficients.
-/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace ENNReal

theorem memLp_poinc {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) : MemLp (poinc m s) 2 μF := by
  obtain ⟨B, hB⟩ := poinc_bdd hm (σ₀ := s.re) (σ₁ := s.re) hs
  exact memLp_of_bound (stronglyMeasurable_poinc hm hs).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => (hB s le_rfl le_rfl z).1)

theorem coeFn_PL2 {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    (PL2 m s : ℍ → ℂ) =ᵐ[μF] poinc m s :=
  coeFn_toLpOr (memLp_poinc hm hs)

theorem norm_PL2_sq {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    ‖PL2 m s‖ ^ 2 = ∫ z, ‖poinc m s z‖ ^ 2 ∂μF :=
  norm_toLpOr_sq (memLp_poinc hm hs)

theorem memLp_one : MemLp (fun _ : ℍ => (1 : ℂ)) 2 μF := memLp_const 1

/-- Lemma 2.5: Poincare vectors are orthogonal to constants. -/
theorem inner_one2_PL2 {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) : ⟪one2, PL2 m s⟫_ℂ = 0 := by
  have h := inner_toLpOr memLp_one (memLp_poinc hm hs)
  unfold one2 PL2
  rw [h]
  simp only [map_one, one_mul]
  exact integral_poinc_eq_zero hm hs

theorem inner_PL2_one2 {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) : ⟪PL2 m s, one2⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_one2_PL2 hm hs, map_zero]

/-- Lemma 6.6: holomorphy of `s ↦ P_m(·, s)` into L2. -/
theorem differentiableOn_PL2 {m : ℕ} (hm : 1 ≤ m) : DifferentiableOn ℂ (PL2 m) {s : ℂ | 1 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h := differentiableOn_toLpOr (μ := μF) hU (f := fun s => poinc m s)
    (fun s hs => (stronglyMeasurable_poinc hm hs).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => differentiableOn_poinc_pt hm z)
    (by
      intro K hKU hK
      rcases K.eq_empty_or_nonempty with hE | hne
      · exact ⟨0, Filter.Eventually.of_forall fun z s hs => by rw [hE] at hs; exact hs.elim⟩
      obtain ⟨s₁, hs₁K, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
      obtain ⟨s₂, -, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
      have h1 : 1 < s₁.re := hKU hs₁K
      obtain ⟨B, hB⟩ := poinc_bdd hm (σ₀ := s₁.re) (σ₁ := s₂.re) h1
      exact ⟨B, Filter.Eventually.of_forall fun z s hs => (hB s (hmin hs) (hmax hs) z).1⟩)
  exact h

theorem differentiableAt_PL2 {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (PL2 m) s :=
  (differentiableOn_PL2 hm).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

/-- Finite linear combinations of Poincare series. -/
theorem toL2_sum_poinc {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) (c : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re) :
    toL2 (fun z => ∑ m ∈ S, c m * poinc m s z) = ∑ m ∈ S, c m • PL2 m s :=
  toLpOr_finset_sum S c (fun m => poinc m s) (fun m hmS => memLp_poinc (hS m hmS) hs)

/-- Unfolded inner product against a bounded measurable invariant function. -/
theorem inner_toL2_PL2 {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {u : ℍ → ℂ}
    (hum : StronglyMeasurable u) (hu : IsModInv u) {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B) :
    ⟪toL2 u, PL2 m s⟫_ℂ
      = ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (s - 2) * (Real.exp (-2 * Real.pi * m * y) : ℂ) *
          conj (fcoef m u y) := by
  have hmu : MemLp u 2 μF :=
    memLp_of_bound hum.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have h := inner_toLpOr hmu (memLp_poinc hm hs)
  unfold PL2
  rw [h, ← integral_poinc_mul_conj hm hs hum hu hB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact mul_comm _ _

theorem inner_PL2_toL2 {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {u : ℍ → ℂ}
    (hum : StronglyMeasurable u) (hu : IsModInv u) {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B) :
    ⟪PL2 m s, toL2 u⟫_ℂ
      = conj (∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (s - 2) * (Real.exp (-2 * Real.pi * m * y) : ℂ) *
          conj (fcoef m u y)) := by
  rw [← inner_toL2_PL2 hm hs hum hu hB, inner_conj_symm]

/-- Holomorphy of finite combinations with holomorphic coefficients, shifted argument;
general domain form. -/
theorem differentiableOn_sum_smul_PL2_of {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) {k : ℝ}
    {U : Set ℂ} (hU : ∀ s ∈ U, 1 < s.re + k) {c : ℕ → ℂ → ℂ}
    (hc : ∀ m ∈ S, DifferentiableOn ℂ (c m) U) :
    DifferentiableOn ℂ (fun s => ∑ m ∈ S, c m s • PL2 m (s + k)) U := by
  refine DifferentiableOn.fun_sum (fun m hmS => ?_)
  have hshift : DifferentiableOn ℂ (fun s : ℂ => s + (k : ℂ)) U :=
    differentiableOn_id.add_const _
  have hmaps : Set.MapsTo (fun s : ℂ => s + (k : ℂ)) U {s : ℂ | 1 < s.re} := by
    intro s hs
    show 1 < (s + (k : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re]
    exact hU s hs
  exact (hc m hmS).smul ((differentiableOn_PL2 (hS m hmS)).comp hshift hmaps)

/-- Holomorphy of finite combinations on `Re s > 1`, shift `k ≥ 0`. -/
theorem differentiableOn_sum_smul_PL2 {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) {k : ℝ} (hk : 0 ≤ k)
    {c : ℕ → ℂ → ℂ} (hc : ∀ m ∈ S, DifferentiableOn ℂ (c m) {s : ℂ | 1 < s.re}) :
    DifferentiableOn ℂ (fun s => ∑ m ∈ S, c m s • PL2 m (s + k)) {s : ℂ | 1 < s.re} :=
  differentiableOn_sum_smul_PL2_of hS (fun s (hs : 1 < s.re) => by linarith) hc

end DISoft.SR
