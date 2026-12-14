import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedLogWindowPlancherel
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedLogWindowFrequencyBudget

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace StepWindowSpectralAssembly

def phase (t : ℝ) : ℂ := Complex.exp (((-2*Real.pi*t : ℝ) : ℂ)*Complex.I)
def kernel (b t : ℝ) : ℝ :=
  if t = 0 then b^2 else (Real.sin (Real.pi*b*t)/(Real.pi*t))^2

theorem kernel_mass {b : ℝ} (hb : 0 ≤ b) :
    Integrable (kernel b) ∧ (∫ t : ℝ, kernel b t) = b := by
  classical
  have h := Conjectures.Goldbach.StepWindowOwnedLogWindowPlancherel
    1 (fun _ => 0) (fun _ => 1) (fun _ => 0) b hb (integrable_zero ℝ ℂ volume)
  let W := fun u : ℝ => (Ico (-b) 0).indicator (fun _ => (1 : ℝ)) u
  have kn (t : ℝ) : ‖((∑ i : Fin 1, (1 : ℂ)*phase (t*(0 : ℝ)))) -
      ∫ y : ℝ, (0 : ℂ)*phase (t*y)‖^2 * kernel b t = kernel b t := by
    simp [phase]
  have wn (u : ℝ) : ‖(∑ _i ∈
      (Finset.univ : Finset (Fin 1)).filter (fun _ => (0 : ℝ) ∈ Ioc u (u+b)), (1 : ℂ)) -
      ∫ _y in Ioc u (u+b), (0 : ℂ)‖^2 = W u := by
    have he : (0 : ℝ) ∈ Ioc u (u+b) ↔ u ∈ Ico (-b) 0 := by
      simp only [Set.mem_Ioc, Set.mem_Ico]; constructor <;> intro hh <;> constructor <;> linarith
    rw [Finset.sum_filter]
    simp only [he, Fintype.sum_unique, integral_zero, sub_zero]
    by_cases hu : u ∈ Ico (-b) 0 <;> simp [W, hu]
  have hm : (∫ u : ℝ, W u) = b := by
    dsimp only [W]
    rw [integral_indicator_const _ measurableSet_Ico]
    simp [measureReal_def, ENNReal.toReal_ofReal hb]
  obtain ⟨_, hki, hEq⟩ := h
  change Integrable (fun t => ‖(∑ i : Fin 1, (1 : ℂ)*phase (t*(0 : ℝ))) -
    ∫ y : ℝ, (0 : ℂ)*phase (t*y)‖^2*kernel b t) at hki
  change (∫ u : ℝ, ‖(∑ _i ∈
    (Finset.univ : Finset (Fin 1)).filter (fun _ => (0 : ℝ) ∈ Ioc u (u+b)), (1 : ℂ)) -
    ∫ _y in Ioc u (u+b), (0 : ℂ)‖^2) =
    (∫ t : ℝ, ‖(∑ i : Fin 1, (1 : ℂ)*phase (t*(0 : ℝ))) -
    ∫ y : ℝ, (0 : ℂ)*phase (t*y)‖^2*kernel b t) at hEq
  simp_rw [kn] at hki hEq
  simp_rw [wn] at hEq
  exact ⟨hki, hEq.symm.trans hm⟩

theorem kernel_bounds {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    0 ≤ kernel b t ∧ kernel b t ≤ b^2 := by
  by_cases ht : t = 0
  · simp [kernel, ht, sq_nonneg]
  rw [kernel, if_neg ht]
  refine ⟨sq_nonneg _, ?_⟩
  rw [← sq_abs (Real.sin (Real.pi*b*t)/(Real.pi*t))]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div, div_le_iff₀ (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero ht))]
  calc
    _ ≤ |Real.pi*b*t| := Real.abs_sin_le_abs
    _ = _ := by rw [show Real.pi*b*t = b*(Real.pi*t) by ring, abs_mul, abs_of_nonneg hb]

theorem kernel_tail (b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    kernel b t ≤ 1/|t|^2 := by
  rw [kernel, if_neg ht, ← sq_abs, ← one_pow 2, ← div_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have ht' := abs_pos.mpr ht
  calc
    _ ≤ 1/(Real.pi*|t|) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ _ := one_div_le_one_div_of_le ht' (by nlinarith [Real.pi_gt_three])

theorem logWindowSquaredBound (N : ℕ) (z : Fin N → ℝ) (a : Fin N → ℂ)
    (ρ : ℝ → ℂ) (b L A B M : ℝ) (hb : 0 ≤ b) (hL : 0 < L) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hρ : Integrable ρ)
    (hF : Continuous (fun t : ℝ => (∑ i, a i * phase (t*z i)) -
       ∫ y : ℝ, ρ y*phase (t*y)))
    (hbdd : ∀ t : ℝ, ‖(∑ i, a i*phase (t*z i)) -
       ∫ y : ℝ, ρ y*phase (t*y)‖ ≤ M)
    (hloc : ∀ t : ℝ, |t| ≤ L → ‖(∑ i, a i*phase (t*z i)) -
       ∫ y : ℝ, ρ y*phase (t*y)‖ ≤ A+B/(1+|t|)) :
    let W := fun u : ℝ =>
      (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => z i ∈ Ioc u (u+b)), a i) -
        ∫ y in Ioc u (u+b), ρ y
    Integrable (fun u => ‖W u‖^2) ∧
      (∫ u : ℝ, ‖W u‖^2) ≤ 2*A^2*b + 4*B^2*b^2 + 2*M^2/L := by
  classical
  dsimp only
  have hp := Conjectures.Goldbach.StepWindowOwnedLogWindowPlancherel N z a ρ b hb hρ
  obtain ⟨hi, _, he⟩ := hp
  have hk := kernel_mass hb
  have ht (t : ℝ) (ht : L < |t|) : kernel b t ≤ 1/|t|^2 :=
    kernel_tail b (fun he => by simp [he] at ht; linarith)
  obtain ⟨_, hbdd'⟩ := Conjectures.Goldbach.StepWindowOwnedLogWindowFrequencyBudget
    _ (kernel b) b L A B M hF hb hL hA hB hM hk.1 (kernel_bounds hb) hk.2 ht hbdd hloc
  exact ⟨hi, he.le.trans hbdd'⟩

end StepWindowSpectralAssembly
end
