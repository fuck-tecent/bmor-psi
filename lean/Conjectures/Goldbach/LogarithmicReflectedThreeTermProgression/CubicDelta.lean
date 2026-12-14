import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.FourierPT

/-! A fourth moment bound for the cubic correlation. -/
noncomputable section
namespace ShortAP
open Finset

theorem norm_hat_Δ_T_le {q : ℕ} [NeZero q] {σ : ℝ} {w f : ZMod q → ℝ}
    (hs : 0 ≤ σ) (hw : energy (Δ w) ≤ σ^4) (hf : energy f ≤ 2^4) (ξ : ZMod q) :
    ‖hat (fun z => Δ w z * T f z) ξ‖ ≤ 8*σ := by
  let a (r : ZMod q) := ‖hat (Δ w) (ξ-r)‖
  let b (r : ZMod q) := ‖hat f r‖
  have ha : ∑ r, (a r^2)^2 ≤ σ^4 := by
    simp only [a, ← pow_mul, show (2:ℕ)*2 = 4 by decide]
    refine ((Equiv.subLeft ξ).sum_comp (fun t => ‖hat (Δ w) t‖^4)).trans_le ?_
    rwa [← energy_eq]
  have hb : ∑ r, (b r^2)^2 ≤ 2^4 := by
    simp only [b, ← pow_mul, show (2:ℕ)*2 = 4 by decide]
    rwa [← energy_eq]
  have hab : ∑ r, (a r*b r)^2 ≤ σ^2*4 := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow]
    refine (sum_mul_sq_le_sq_mul_sq univ (fun r => a r^2) (fun r => b r^2)).trans ?_
    exact (mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
  change ‖hat (Δ w * T f) ξ‖ ≤ _
  rw [hat_mul]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_hat_T]
  calc
    _ = ∑ r, (a r*b r)*b r^2 := by
      apply sum_congr rfl
      intro r _
      dsimp only [a,b]
      ring
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      refine (sum_mul_sq_le_sq_mul_sq univ (fun r => a r*b r) (fun r => b r^2)).trans ?_
      exact (mul_le_mul hab hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)

end ShortAP
