import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.TriangleLogSaving.P021 :
(∀ p q : ℕ, Nat.Prime p → 2 < p → Nat.Prime q → 2 < q →
  p + 1 ≠ q ^ 2 ∧ p ≠ q + 1 ∧ p ≠ q ^ 2 ∧
  (p + 1 = q + 1 → p = q) ∧ (p ^ 2 = q ^ 2 → p = q)) ∧
(∀ (p : ℕ) (s : ℂ), Nat.Prime p → 2 < p → 0 < s.re →
  let Hp : ℂ := (1 - ((p : ℂ) ^ (-s))) /
    ((1 - (((p + 1 : ℕ) : ℂ) ^ (-s))) * (1 - (((p ^ 2 : ℕ) : ℂ) ^ (-s))))
  Hp = ((1 - (((p + 1 : ℕ) : ℂ) ^ (-s))) * (1 + ((p : ℂ) ^ (-s))))⁻¹) ∧
(∀ p : ℕ, Nat.Prime p → 2 < p →
  (1 - (1 : ℝ) / (p : ℝ)) /
    ((1 - (1 : ℝ) / ((p + 1 : ℕ) : ℝ)) * (1 - (1 : ℝ) / ((p ^ 2 : ℕ) : ℝ))) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hp2 hq hq2
    have op := hp.eq_two_or_odd.resolve_left (by omega)
    have oq := hq.eq_two_or_odd.resolve_left (by omega)
    have os : q ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, oq]
    refine ⟨by omega, by omega, ?_, by omega, ?_⟩
    · intro he
      have hd : q ∣ p := by rw [he, sq]; exact dvd_mul_right _ _
      have h := (Nat.dvd_prime hp).mp hd
      nlinarith [show q = p by omega]
    · intro he
      nlinarith
  · intro p s _ hp hs
    dsimp only
    have hlt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < p by omega)) (neg_lt_zero.mpr hs)
    have hn : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he, norm_one] at hlt
      exact lt_irrefl _ hlt
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul,
        show 1 - ((p : ℂ) ^ (-s)) ^ 2 = (1 - (p : ℂ) ^ (-s)) * (1 + (p : ℂ) ^ (-s)) by ring,
        mul_left_comm, ← one_div]
    simpa only [mul_one] using (mul_div_mul_left (1 : ℂ) ((1 - (((p + 1 : ℕ) : ℂ) ^ (-s))) * (1 + ((p : ℂ) ^ (-s)))) hn)
  · intro p _ hp
    push_cast
    have h : (2 : ℝ) < p := by exact_mod_cast hp
    have h1 : (0 : ℝ) < p := by linarith
    have h2 : (0 : ℝ) < 1 - 1 / p ^ 2 := by
      rw [sub_pos, div_lt_iff₀ (by positivity : 0 < (p : ℝ)^2)]
      nlinarith
    have h3 : (0 : ℝ) < 1 - 1 / (p + 1) := by
      rw [sub_pos, div_lt_iff₀ (by positivity : 0 < (p : ℝ)+1)]
      linarith
    apply (div_eq_iff (mul_pos h3 h2).ne').mpr
    field_simp
    ring

