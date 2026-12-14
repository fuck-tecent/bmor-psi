import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.MinorArcIntegral
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.VaughanProjection
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryFourierCount

open MeasureTheory Finset
open scoped ArithmeticFunction

namespace Goldbach.IsolatedLoggap.MinorArc

noncomputable section

def minorArcsOn (W P X : ℕ) (a : ℝ) : Set ℝ :=
  Set.Ico a (a + 1) \ (fun α : ℝ => (W : ℝ) * α) ⁻¹' majorArcs W P X

def sqrtMangoldtWeight (Z n : ℕ) : ℂ :=
  (Real.sqrt ((n : ℝ) / Z) : ℂ) * (Λ n : ℂ)

theorem exists_vaughan_sqrt_minor_integral_threshold :
    ∃ X₀ : ℕ, 0 < X₀ ∧ ∀ (W P Z N : ℕ) [NeZero W],
      0 < P → X₀ ≤ (2 * Z) / P → 1 ≤ Real.log (2 * Z : ℕ) → 0 < Z →
      ∀ (b₁ b₂ b₃ : ZMod W) (a : ℝ),
        let S := fun b => restrictedSum b (Icc 1 (2 * Z)) (sqrtMangoldtWeight Z)
        ‖∫ α in minorArcsOn W P (2 * Z) a, S b₁ α * S b₂ α * S b₃ α * phase (-(N : ℝ) * α)‖ ≤
          (2 * Real.sqrt 2 * vaughanBudget (2 * Z) P) *
            (((2 * Z / W + 1 : ℕ) : ℝ) * (Real.sqrt 2 * Real.log (2 * Z : ℕ)) ^ 2) := by
  obtain ⟨X₀, hX₀, hv⟩ := exists_vaughan_sqrt_weight_threshold
  refine ⟨X₀, hX₀, ?_⟩
  intro W P Z N _ hP hcut hlog hZ b₁ b₂ b₃ a S
  let A := Icc 1 (2 * Z)
  let s := minorArcsOn W P (2 * Z) a
  let C := Real.sqrt 2 * Real.log (2 * Z : ℕ)
  let M := 2 * Real.sqrt 2 * vaughanBudget (2 * Z) P
  let E := (((2 * Z / W + 1 : ℕ) : ℝ) * C ^ 2)
  have hs : MeasurableSet s := by
    have hmul : Continuous fun α : ℝ => (W : ℝ) * α := continuous_const.mul continuous_id
    exact measurableSet_Ico.diff (hmul.measurable (measurableSet_majorArcs W P (2 * Z)))
  have hsI : s ⊆ Set.Icc a (a + 1) := fun _ hx => Set.Ico_subset_Icc_self hx.1
  have hM : 0 ≤ M := mul_nonneg (by positivity) (vaughanBudget_nonneg _ _)
  have hfv (α : ℝ) (hα : α ∈ s) : ‖S b₁ α‖ ≤ M :=
    hv W P Z hP hcut hlog hZ b₁ α hα.2
  have hc (n : ℕ) (hn : n ∈ A) : ‖sqrtMangoldtWeight Z n‖ ≤ C := by
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    have hny : n ≤ 2 * Z := (mem_Icc.mp hn).2
    have hsqrt : Real.sqrt ((n : ℝ) / Z) ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      apply (div_le_iff₀ (Nat.cast_pos.mpr hZ)).2
      exact_mod_cast hny
    have hl : Λ n ≤ Real.log (2 * Z : ℕ) := ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr hn0) (Nat.cast_le.mpr hny))
    rw [sqrtMangoldtWeight, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_mul hsqrt hl ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have h2 (b : ZMod W) : (∫ α in a..a + 1, ‖S b α‖ ^ 2) ≤ E := by
    change (∫ α in a..a + 1, ‖restrictedSum b A (sqrtMangoldtWeight Z) α‖ ^ 2) ≤ E
    rw [Goldbach.IsolatedLoggap.restricted_sum_integral_norm_sq]
    exact residue_energy_le b A (2 * Z) (fun n hn => (mem_Icc.mp hn).2) _ hc
  have hcont (b : ZMod W) : Continuous (S b) := continuous_restrictedSum b A (sqrtMangoldtWeight Z)
  change ‖∫ α in s, S b₁ α * S b₂ α * S b₃ α * phase (-(N : ℝ) * α)‖ ≤ M * E
  refine (norm_minor_integral_le hs hsI (hcont b₁) (hcont b₂) (hcont b₃) N hM hfv).trans ?_
  calc
    _ ≤ (M / 2) * (E + E) := mul_le_mul_of_nonneg_left (add_le_add (h2 b₂) (h2 b₃)) (by positivity)
    _ = M * E := by ring

end

end Goldbach.IsolatedLoggap.MinorArc
