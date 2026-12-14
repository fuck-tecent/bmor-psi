import Conjectures.Goldbach.Anon13Eventual.ApDefs
import Conjectures.Erdos.SkolemMergedTail

namespace AP
open Polynomial Finset

private theorem char_degree_aux (c : List ℤ) : (charP c).degree = c.length := by
  rw [charP, degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  rw [← Fin.sum_univ_eq_sum_range]
  exact degree_sum_fin_lt (fun i => (c.getD (i : ℕ) 0 : ℚ))

theorem char_degree (c : List ℤ) : (charP c).natDegree = c.length :=
  natDegree_eq_of_degree_eq_some (char_degree_aux c)

theorem period_pos (k : ℕ) : 0 < period k := Nat.factorial_pos _

private theorem period_dvd (k : ℕ) : CobaltSkolem.period k ∣ period k := by
  apply Finset.lcm_dvd
  intro i hi
  exact Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

theorem separate (c : List ℤ) {a b : ℂ} (ha : Polynomial.aeval a (charP c) = 0)
    (hb : Polynomial.aeval b (charP c) = 0) (hn : b ≠ 0) {q : ℕ} (hq : 0 < q)
    (he : (a ^ period c.length)^q = (b ^ period c.length)^q) :
    a ^ period c.length = b ^ period c.length := by
  have hne : charP c ≠ 0 := by
    intro h
    have hdeg := char_degree_aux c
    rw [h, degree_zero] at hdeg
    exact (WithBot.bot_lt_coe c.length).ne hdeg
  have hroot (x : ℂ) (hx : Polynomial.aeval x (charP c) = 0) :
      x ∈ CobaltSkolem.rootsC (charP c) :=
    Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hne, hx⟩)
  obtain ⟨m, hm⟩ := period_dvd c.length
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h =>
    (period_pos c.length).ne' (by rw [hm, h, mul_zero])
  rw [hm, pow_mul, pow_mul] at he ⊢
  have h := CobaltSkolem.separate (char_degree c) (hroot a ha) (hroot b hb) hn
    (Nat.mul_pos hm0 hq) (by rw [pow_mul, pow_mul]; exact he)
  exact congrArg (fun z : ℂ => z ^ m) h

end AP
