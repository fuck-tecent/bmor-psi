import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.Final

/-!
The statement for every `d ≥ 2`: `d = 2` uses the fourth moment of squares, `d ≥ 3` the
loss-free moment of order `2^(d+1) + 2`.
-/

noncomputable section

namespace KcSqrtPair

theorem main_all : ∀ d : ℕ, 2≤d → ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ M₀ : ℕ, 4≤M₀ ∧ ∀ M≥M₀, Even M →
      let ℓ := Real.log (3*(M : ℝ))
      let s : ℕ := if d=2 then 4 else 2^(d+1)+2
      let κ := 5*s+4
      let Yd := Real.sqrt (M : ℝ)*ℓ^κ
      let W := (2 : ℝ)^(d+5) * Yd
      let Y := Real.rpow Yd ((d : ℝ)⁻¹)
      let P := (Finset.Icc (1 : ℕ) ⌊(2*Y)⌋₊).filter (fun (r : ℕ) => r.Prime ∧ Y < (r : ℝ))
      let good := fun r : ℕ => 2*r^d≤M ∧
        c*W/ℓ^2 ≤ (pairCount M (M-2*r^d) W : ℝ) ∧
        c*W/ℓ^2 ≤ (pairCount M (M+2*r^d) W : ℝ)
      (P.filter good).Nonempty ∧ ((P.filter (fun r => ¬good r)).card : ℝ) ≤ C*(P.card : ℝ)/ℓ := by
  intro d hd
  rcases Nat.eq_or_lt_of_le hd with h2 | h3
  · subst h2
    exact main_generic 2 6 17 4 le_rfl (by norm_num) (by norm_num) (by norm_num)
      (fun ca => 4608 * ca ^ 2) (fun ca => by positivity) 1 le_rfl
      (fun ca M Y L W B plus hY hB hBM hL hlog hW =>
        momJ_d2 ca M Y L W B plus hY hB hBM hL hlog (by rw [hW]; norm_num))
  · have hd3 : 3 ≤ d := h3
    obtain ⟨Cp, Yp, hCp, hYp, H⟩ := momJ_d3 d hd3
    have hne : d ≠ 2 := by omega
    have hpow : (1 : ℕ) ≤ 2 ^ d := Nat.one_le_two_pow
    exact main_generic d (3 * 2 ^ d + 3) (7 * 2 ^ d + 10) (2 * 2 ^ d + 2) hd
      (by rw [if_neg hne, pow_succ]; ring) (by omega) (by omega)
      (fun ca => ca ^ 2 * Cp * 2 ^ (d + 5)) (fun ca => by positivity) Yp hYp
      (fun ca M Y L W B plus hY hB hBM hL _ hW => H ca M Y L W B plus hY hB hBM hL hW)

end KcSqrtPair
