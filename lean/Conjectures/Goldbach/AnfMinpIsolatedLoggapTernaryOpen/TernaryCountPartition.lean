import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CircleArcPartition
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.VaughanMinorIntegral
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryMajorModel

open Finset MeasureTheory
open scoped BigOperators ArithmeticFunction

namespace Goldbach.IsolatedLoggap

open MinorArc
open IsolatedGoldbach.TernaryMajor (arcIndices arcCenter arcNumerator sum_arcIndices_eq_lifts majorArcIntegral)

noncomputable section

set_option maxHeartbeats 800000 in
private theorem integral_physicalArc_eq_translate (W P X q a : ℕ) (f : ℝ → ℂ) :
    (∫ α in physicalArc W P X q a, f α) =
      ∫ β in -arcRadius P X..arcRadius P X, f ((a : ℝ) / (q * W : ℕ) + β) := by
  let c : ℝ := (a : ℝ) / (q * W : ℕ)
  let R := arcRadius P X
  have hR : 0 ≤ R := by unfold R arcRadius; positivity
  have hset : physicalArc W P X q a = Set.Icc (-R + c) (R + c) := by
    ext α
    change |α - c| ≤ R ↔ -R + c ≤ α ∧ α ≤ R + c
    rw [abs_le]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hu⟩
      exact ⟨by linarith, by linarith⟩
  rw [hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R + c ≤ R + c)]
  simpa only [add_comm c (-R), add_comm c R] using
    (intervalIntegral.integral_comp_add_left (a := -R) (b := R) f c).symm



theorem sum_physical_integrals_eq_displacement_integrals (N W P : ℕ) (f : ℝ → ℂ) :
    (∑ i ∈ physicalArcIndices W P, ∫ α in physicalArc W P (2 * N) i.1 i.2, f α) =
      ∑ i ∈ arcIndices P W, ∫ β in (-((P : ℝ) / 2) / N)..(((P : ℝ) / 2) / N),
        f (arcCenter W i + β) := by
  let G (q a : ℕ) := ∫ α in physicalArc W P (2 * N) q a, f α
  let J (q a : ℕ) := ∫ β in (-((P : ℝ) / 2) / N)..(((P : ℝ) / 2) / N),
    f ((a : ℝ) / (q * W : ℕ) + β)
  change (∑ i ∈ physicalArcIndices W P, G i.1 i.2) = ∑ i ∈ arcIndices P W, J i.1 (arcNumerator i)
  rw [sum_physicalArcIndices_eq_lifts W P G, sum_arcIndices_eq_lifts P W J]
  refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  dsimp only [G, J]
  rw [integral_physicalArc_eq_translate]
  have hr : arcRadius P (2 * N) = ((P : ℝ) / 2) / N := by
    unfold arcRadius
    rw [Nat.cast_mul, Nat.cast_ofNat, div_div]
  rw [hr, neg_div]

def ternarySqrtMangoldtCount (N W : ℕ) (b₁ b₂ b₃ : ZMod W) : ℝ :=
  let A := Icc 1 (2 * N)
  let w := fun n : ℕ => Real.sqrt ((n : ℝ) / N) * Λ n
  ∑ t ∈ restrictedTernaryTuples N A A A b₁ b₂ b₃, w t.1 * w t.2.1 * w t.2.2

def ternaryVaughanError (N W P : ℕ) : ℝ :=
  (2 * Real.sqrt 2 * vaughanBudget (2 * N) P) *
    (((2 * N / W + 1 : ℕ) : ℝ) * (Real.sqrt 2 * Real.log (2 * N : ℕ)) ^ 2)



theorem exists_ternary_count_partition_threshold :
    ∃ X₀ : ℕ, 0 < X₀ ∧ ∀ (N W P : ℕ) [NeZero W],
      0 < N → 0 < P → X₀ ≤ (2 * N) / P → 1 ≤ Real.log (2 * N : ℕ) →
      (2 : ℝ) * W * (P : ℝ) ^ 3 < (2 * N : ℕ) →
      ∀ b₁ b₂ b₃ : ZMod W,
      let F := fun α =>
        IsolatedGoldbachFourier.restrictedSum W b₁ N α *
        IsolatedGoldbachFourier.restrictedSum W b₂ N α *
        IsolatedGoldbachFourier.restrictedSum W b₃ N α * IsolatedGoldbachFourier.phase (-(N : ℝ) * α)
      ‖(ternarySqrtMangoldtCount N W b₁ b₂ b₃ : ℂ) -
        (∑ i ∈ arcIndices P W, ∫ β in (-((P : ℝ) / 2) / N)..(((P : ℝ) / 2) / N),
          F (arcCenter W i + β))‖ ≤ ternaryVaughanError N W P := by
  obtain ⟨X₀, hX₀, hv⟩ := exists_vaughan_sqrt_minor_integral_threshold
  refine ⟨X₀, hX₀, ?_⟩
  intro N W P _ hN hP hcut hlog hthin b₁ b₂ b₃ F
  let A := Icc 1 (2 * N)
  let S := fun b : ZMod W => restrictedSum b A (sqrtMangoldtWeight N)
  let a := -arcRadius P (2 * N)
  have hdef (α : ℝ) : F α = S b₁ α * S b₂ α * S b₃ α * phase (-(N : ℝ) * α) := rfl
  have hFc : Continuous F := by
    have hS (b : ZMod W) : Continuous (S b) := continuous_restrictedSum b A (sqrtMangoldtWeight N)
    have hp : Continuous fun α : ℝ => phase (-(N : ℝ) * α) := by unfold phase; fun_prop
    exact ((((hS b₁).mul (hS b₂)).mul (hS b₃)).mul hp)
  have hfull : (∫ α in a..a + 1, F α) = (ternarySqrtMangoldtCount N W b₁ b₂ b₃ : ℂ) := by
    simp_rw [hdef]
    unfold S
    rw [restricted_ternary_full_integral]
    simp only [ternarySqrtMangoldtCount, sqrtMangoldtWeight, Complex.ofReal_sum, Complex.ofReal_mul, A]
  have hsplit := period_integral_eq_major_minor (NeZero.pos W) hP
    (Nat.mul_pos (by decide : 0 < 2) hN) hthin hFc
  rw [sum_physical_integrals_eq_displacement_integrals N W P F] at hsplit
  have hminor := hv W P N N hP hcut hlog hN b₁ b₂ b₃ a
  have hsplit' : (∫ α in a..a + 1, F α) =
      (∑ i ∈ arcIndices P W, ∫ β in (-((P : ℝ) / 2) / N)..(((P : ℝ) / 2) / N),
        F (arcCenter W i + β)) + (∫ α in minorArcsOn W P (2 * N) a, F α) := by
    simpa only [minorArcsOn, a, add_comm (-arcRadius P (2 * N)) 1, ← sub_eq_add_neg] using hsplit
  rw [hfull] at hsplit'
  rw [hsplit', add_sub_cancel_left]
  exact hminor

theorem exists_ternary_count_major_approx_threshold :
    ∃ X₀ : ℕ, 0 < X₀ ∧ ∀ (N W P : ℕ) [NeZero W],
      0 < N → 0 < P → X₀ ≤ (2 * N) / P → 1 ≤ Real.log (2 * N : ℕ) →
      (2 : ℝ) * W * (P : ℝ) ^ 3 < (2 * N : ℕ) →
      ∀ b₁ b₂ b₃ : (ZMod W)ˣ,
        ‖(ternarySqrtMangoldtCount N W b₁ b₂ b₃ : ℂ) -
          majorArcIntegral N P W ((P : ℝ) / 2) b₁ b₂ b₃‖ ≤ ternaryVaughanError N W P := by
  obtain ⟨X₀, hX₀, hcount⟩ := exists_ternary_count_partition_threshold
  refine ⟨X₀, hX₀, ?_⟩
  intro N W P _ hN hP hcut hlog hthin b₁ b₂ b₃
  exact hcount N W P hN hP hcut hlog hthin b₁ b₂ b₃

end

end Goldbach.IsolatedLoggap
