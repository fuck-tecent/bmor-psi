import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Poisson036

-- Fixed-residue adaptation of PoissonCutoff.
namespace Pascal.Poisson

noncomputable section
open DistributionSwitch

def truncationRadius (M Q R S : ℕ) (x δ : ℝ) : ℝ :=
  32*(Q:ℝ)*((R:ℝ)*S)^2*x^δ/(M:ℝ)

theorem truncation_choice {M Q R S : ℕ} (hM : 0 < M) {x δ : ℝ}
    (hScale : 1 ≤ truncationRadius M Q R S x δ) :
    let L := ⌊truncationRadius M Q R S x δ⌋₊
    let H := freqTop L
    0 < H ∧ 32*(Q:ℝ)*((R:ℝ)*S)^2*x^δ ≤ (H:ℝ)*M ∧
      (H:ℝ) ≤ 2*truncationRadius M Q R S x δ := by
  let L := ⌊truncationRadius M Q R S x δ⌋₊
  have hL : 0 < L := Nat.le_floor (by simpa using hScale)
  obtain ⟨hL₁,hL₂⟩ := freqTop_bounds hL
  have hH₁ : truncationRadius M Q R S x δ ≤ (freqTop L:ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast (Nat.succ_le_of_lt hL₁))
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  change _ ∧ _ ∧ (freqTop L:ℝ) ≤ _
  refine ⟨hL.trans hL₁, (div_le_iff₀ hM').mp hH₁, ?_⟩
  exact (show (freqTop L:ℝ) ≤ 2*(L:ℝ) by exact_mod_cast hL₂).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hScale)) (by norm_num))

end

end Pascal.Poisson
