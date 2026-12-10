import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.Defs

/-! The trivial weight `W ≡ 1` (owner KTw): the weighted objects of Defs.lean reduce to the
unweighted ones of `KcThm26` (`QmajY`, the kernel `K_T` of `prop34_of_split`). -/

namespace KcSec10.W

open Finset KcThm26

lemma QmajYw_one (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (I₁ I₂ : Finset ℕ)
    (α β : ℕ → ℂ) (Y : ℕ) :
    QmajYw N k lam η ψ A₀ I₁ I₂ α β Y TW.one = QmajY N k lam η ψ A₀ I₁ I₂ α β Y := by
  unfold QmajYw QmajY
  simp only [TW.one_w, one_mul]

lemma QmajY2_one (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (I₁ I₂ : Finset ℕ)
    (α β : ℕ → ℂ) (Y : ℕ) :
    QmajY2 N k lam η ψ A₀ I₁ I₂ (fun _ => 1) (fun _ => 1) α β α β Y =
      QmajY N k lam η ψ A₀ I₁ I₂ α β Y := by
  unfold QmajY2 QmajY
  simp only [mul_one]

lemma QmajYw_cell_eq_QmajY2 (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (I₁ I₂ : Finset ℕ)
    (α β : ℕ → ℂ) (Y : ℕ) (U : Finset ℕ) :
    QmajYw N k lam η ψ A₀ I₁ I₂ α β Y (cellTW U (fun _ => ((0 : ℝ), 4 * (N : ℝ)))) =
      ∑ a ∈ AY N k lam Y, ∑ b ∈ AY N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((setInd U a * setInd U b * cellInd (fun _ => ((0 : ℝ), 4 * (N : ℝ))) a (m * n) *
            cellInd (fun _ => ((0 : ℝ), 4 * (N : ℝ))) b (r * s) *
            η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          α m * star (α r) * β n * star (β s) *
          Hmaj N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b := rfl

/-- `W ≡ 1`: the weighted kernel is the kernel `K_T` of `prop34_of_split`. -/
lemma KTw_one (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (J Y D : ℕ)
    (u u' : (ℕ × ℕ) × ℕ) :
    KTw N k lam η ψ A₀ J Y D TW.one u u' =
      by
        classical
        exact
          let d := Nat.gcd u.2 u'.2
          let b := u.2 / d
          let a := u'.2 / d
          let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
          if b ∈ AY N k lam Y ∧ a ∈ AY N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
            (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * Vmass N k lam) * ((D : ℝ) / (d : ℝ)) *
              η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
              Hmin N ψ A₀ Y (detv / (d : ℤ)) a b
          else 0 := by
  unfold KTw
  simp only [TW.one_w, Complex.ofReal_one, one_mul]

end KcSec10.W
