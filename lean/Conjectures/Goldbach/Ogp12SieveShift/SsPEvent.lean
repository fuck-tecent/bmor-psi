import Conjectures.Goldbach.Ogp12SieveShift.SsLocal
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset
open scoped Classical
noncomputable section

def ssPrimeB (X q : ℕ) (c : ℤ) :=
  (gPrimeBall X).filter fun w =>
    ¬ (q:ℤ) ∣ w.re ∧ ((gnorm w : ℤ) ≡ c [ZMOD (q:ℤ)])

def ssBad (z : ℝ) (c : ℤ) (w : GaussianInt) (r : ℕ) : Prop :=
  ¬ r ∣ gnorm w ∧ ((r:ℤ) ∣ w.re ∨ ((r:ℝ) < z ∧ ((gnorm w : ℤ) ≡ c [ZMOD (r:ℤ)])))

def ssGate (z : ℝ) (c : ℤ) (r : ℕ) : ℝ :=
  if (r:ℝ) < z then ssG c r else 0

def ssRisk (z : ℝ) (c : ℤ) (r : ℕ) : ℝ :=
  ssH0 r + (1 - ssH0 r) * ssGate z c r

lemma ssGate_mem (z : ℝ) (c : ℤ) {r : ℕ} (hr : r.Prime) :
    ssGate z c r ∈ Set.Ico (0:ℝ) 1 := by
  unfold ssGate
  split
  · exact ssG_mem c hr
  · exact ⟨le_refl _,zero_lt_one⟩

lemma ssRisk_mem (z : ℝ) (c : ℤ) {r : ℕ} (hr : r.Prime) :
    ssRisk z c r ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := ssH0_mem hr
  obtain ⟨h₃,h₄⟩ := ssGate_mem z c hr
  unfold ssRisk
  exact ⟨add_pos_of_pos_of_nonneg h₁ (mul_nonneg (sub_nonneg.mpr h₂.le) h₃),
    by linarith only [mul_lt_mul_of_pos_left h₄ (sub_pos.mpr h₂)]⟩

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
