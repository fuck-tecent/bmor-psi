import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FactorCoreDefs
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.AtomBase

/-!
# Accuracy of the fixed-point factorization evaluator

At depth `d` the argument is at most `2 ^ d`. A nonzero table entry
reduces that bound by at least a factor of two. The product bound costs
at most a factor of four in absolute error per level.
-/

namespace CesOsc.Fixed

namespace Factor

private theorem budget {k : ℕ} (hk : 512 ≤ k) (d : ℕ) :
    let e := (2 : ℝ)^256 / S k
    let f := (2 : ℝ)^(256 + 2 * d) / S k
    e + f + e * f + 2 / S k ≤ (2 : ℝ)^(256 + 2 * (d + 1)) / S k := by
  intro e f
  have hs := cast_S_pos k
  have he : e ≤ 1 := by
    apply (div_le_one hs).mpr
    exact_mod_cast (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 256 ≤ k by omega) : (2 : ℕ)^256 ≤ S k)
  have hef : e ≤ f := div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) hs.le
  have hf : 0 ≤ f := by unfold f; positivity
  have hc : 2 / (S k : ℝ) ≤ e := div_le_div_of_nonneg_right (by norm_num) hs.le
  calc
    _ ≤ 4 * f := by linarith only [hef, hc, mul_le_of_le_one_left hf he]
    _ = _ := by
      rw [show 256 + 2 * (d + 1) = 256 + 2 * d + 2 by omega, pow_add]
      unfold f
      ring

private theorem factorLoop_step (k : ℕ) (D : ℕ → ℕ) (A : ℕ → Pair) (d j : ℕ)
    (h : 2 ≤ D j) :
    factorLoop k D A (d + 1) j =
      cmul k (S k) (A (D j)) (factorLoop k D A d (j / D j)) := by
  rw [factorLoop, canon_eq, canon_eq]
  cases hD : D j with
  | zero => omega
  | succ i => rfl

theorem bound {k n : ℕ} {D : ℕ → ℕ} {A : ℕ → Pair} {u : ℝ}
    (hk : 512 ≤ k) (hn : 1 ≤ n) (hD : ValidFactors D n)
    (hA : ∀ j : ℕ, 1 ≤ j → j ≤ n → D j = 0 →
      ‖(j : ℂ) ^ (-rho u) - cv k (S k) (A j)‖ ≤ (2 : ℝ)^256 / S k)
    (d j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) (hd : j ≤ 2 ^ d) :
    ‖(j : ℂ) ^ (-rho u) - cv k (S k) (factorLoop k D A d j)‖ ≤
      (2 : ℝ)^(256 + 2 * d) / S k := by
  induction d generalizing j with
  | zero =>
    have h1 : D 1 = 0 := by
      rcases hD 1 le_rfl hn with h | ⟨h, hdv, _⟩
      · exact h
      · have := Nat.le_of_dvd (by decide : 0 < 1) hdv
        omega
    have hj1 : j = 1 := by simp only [pow_zero] at hd; omega
    subst j
    rw [factorLoop, canon_eq]
    exact hA 1 le_rfl hn h1
  | succ d ih =>
    rcases hD j hj hj' with h | ⟨h, hdv, hz⟩
    · rw [factorLoop, h]
      change ‖(j : ℂ) ^ (-rho u) - cv k (S k) (canon A j)‖ ≤ _
      rw [canon_eq]
      exact (hA j hj hj' h).trans (div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (cast_S_pos k).le)
    · have hl : D j ≤ j := Nat.le_of_dvd hj hdv
      have hp : 1 ≤ D j := by omega
      have hq : 1 ≤ j / D j := Nat.div_pos hl hp
      have hq' := (Nat.div_le_self j (D j)).trans hj'
      have hd' : j / D j ≤ 2 ^ d := by
        apply Nat.div_le_of_le_mul
        rw [pow_succ'] at hd
        exact hd.trans (Nat.mul_le_mul_right _ h)
      have hpow : (j : ℂ) ^ (-rho u) =
          (D j : ℂ) ^ (-rho u) * ((j / D j : ℕ) : ℂ) ^ (-rho u) := by
        rw [← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul, Nat.mul_div_cancel' hdv]
      rw [factorLoop_step k D A d j h, hpow]
      exact (cmul_bound_tight le_rfl (Atom.norm_cpow hp u) (Atom.norm_cpow hq u)
        (hA (D j) hp (hl.trans hj') hz) (ih _ hq hq' hd')).trans (budget hk d)

end Factor

theorem factorLoop_bound {k n : ℕ} {D : ℕ → ℕ} {A : ℕ → Pair} {u : ℝ}
    (hk : 512 ≤ k) (hn : 1 ≤ n) (hn' : n ≤ 4096) (hD : ValidFactors D n)
    (hA : ∀ j : ℕ, 1 ≤ j → j ≤ n → D j = 0 →
      ‖(j : ℂ) ^ (-rho u) - cv k (S k) (A j)‖ ≤ (2 : ℝ)^256 / S k)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) :
    ‖(j : ℂ) ^ (-rho u) - cv k (S k) (factorLoop k D A 12 j)‖ ≤
      (2 : ℝ)^290 / S k := by
  have hd : j ≤ 2 ^ 12 := (hj'.trans hn').trans (by decide)
  exact (Factor.bound hk hn hD hA 12 j hj hj' hd).trans
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) (cast_S_pos k).le)

end CesOsc.Fixed
