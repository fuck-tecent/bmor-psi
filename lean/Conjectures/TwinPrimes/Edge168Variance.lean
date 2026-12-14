import Mathlib

theorem Conjectures.TwinPrimes.Edge168Variance : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)],
    let u := fun a : ZMod p => (1 - (p : ℝ) * (if a = 0 then 1 else 0)) / ((p : ℝ)-1)
    (∑ a : ZMod p, (u a)^2) / (p : ℝ) = 1 / ((p : ℝ)-1)) := by
  intro p hp u
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpos : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have hne : (p:ℝ) - 1 ≠ 0 := hpos.ne'
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have key : ∀ a : ZMod p, (u a)^2 = (1 - 2 * (p:ℝ) * (if a = 0 then 1 else 0) + (p:ℝ)^2 * (if a = 0 then 1 else 0)) / ((p:ℝ)-1)^2 := by
    intro a
    simp only [u]
    rw [div_pow]
    congr 1
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun a _ => key a), ← Finset.sum_div]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  first
    | (rw [div_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hne) hp0) hne]; ring)
    | (field_simp; ring)
    | field_simp
