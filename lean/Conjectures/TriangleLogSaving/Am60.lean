import Mathlib

namespace Roots60
noncomputable section

def A (n : ℕ) := ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*Real.sqrt p

lemma prime {p : ℕ} (hp : p.Prime) : A p = Real.sqrt p := by
  simp [A,hp.primeFactors,hp.factorization]

lemma mul {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    A (p*m) = Real.sqrt p + A m := by
  rw [← prime hp]
  have eq (n : ℕ) : A n = n.factorization.sum (fun j e => (e:ℝ)*Real.sqrt j) := by
    simp [A,Finsupp.sum,Nat.support_factorization]
  rw [eq,eq,eq,Nat.factorization_mul hp.ne_zero hm.ne']
  apply Finsupp.sum_add_index'
  · simp
  · intro i x y
    simp [add_mul]

lemma eight : A 8 = 3/2 * Real.sqrt 8 := by
  have q : Real.sqrt 8 = 2*Real.sqrt 2 := by
    rw [show (8:ℝ) = 2^2*2 by norm_num,Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
  rw [show (8:ℕ) = 2*4 by decide,mul Nat.prime_two (by decide),
    show (4:ℕ) = 2*2 by decide,mul Nat.prime_two (by decide),prime Nat.prime_two]
  norm_num
  rw [q]
  ring

lemma step {p m : ℕ} (hp : p.Prime) (hm : p ≤ m) (hne : p*m ≠ 8)
    (hi : A m ≤ 3/2*Real.sqrt m) : A (p*m) < 3/2*Real.sqrt (p*m:ℕ) := by
  have h2 := hp.two_le
  have h1 : 0 < m := by omega
  rw [mul hp h1,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  have hp' : 7/5 ≤ Real.sqrt p := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have : (2:ℝ) ≤ p := by exact_mod_cast h2
    linarith
  have hm' := Real.sqrt_le_sqrt (Nat.cast_le.mpr hm : (p:ℝ) ≤ m)
  by_cases hmP : m.Prime
  · rw [prime hmP]
    nlinarith
  apply lt_of_le_of_lt (add_le_add_right hi (Real.sqrt p))
  by_cases h3 : 3 ≤ p
  · have hp3 : 17/10 ≤ Real.sqrt p := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      have : (3:ℝ) ≤ p := by exact_mod_cast h3
      linarith
    nlinarith
  have hp2 : p = 2 := by omega
  have hm6 : 6 ≤ m := by
    subst p
    have ha : m ≠ 2 := fun h => hmP (h.symm ▸ Nat.prime_two)
    have hb : m ≠ 3 := fun h => hmP (h.symm ▸ Nat.prime_three)
    have hc : m ≠ 5 := fun h => hmP (h.symm ▸ (by decide : Nat.Prime 5))
    omega
  have hm6' : 12/5 ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have : (6:ℝ) ≤ m := by exact_mod_cast hm6
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hm6')]

lemma bound (n : ℕ) (hn : 1 ≤ n) : A n ≤ 3/2*Real.sqrt n ∧
    (A n = 3/2*Real.sqrt n ↔ n = 8) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 8
    · subst n;exact ⟨eight.le,iff_of_true eight rfl⟩
    suffices hb : A n < 3/2*Real.sqrt n from ⟨hb.le,iff_of_false hb.ne he⟩
    by_cases ht : n = 1
    · subst n;norm_num [A]
    by_cases hp : n.Prime
    · rw [prime hp]
      linarith [Real.sqrt_pos.mpr (show 0 < (n:ℝ) by positivity)]
    have ha := Nat.minFac_prime ht
    have hm := Nat.minFac_le_div hn hp
    have hi := ih (n/n.minFac) (Nat.div_lt_self hn ha.two_le) (ha.one_lt.le.trans hm)
    have heq := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hh := step ha hm (by rwa [heq]) hi.1
    rwa [heq] at hh

end
end Roots60

open Roots60 in

theorem Conjectures.TriangleLogSaving.Am60 : (open MeasureTheory in
open scoped Classical in
∀ n : ℕ, 1 ≤ n →
 let A := ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*Real.sqrt p
 A ≤ 3/2*Real.sqrt n ∧ (A = 3/2*Real.sqrt n ↔ n = 8) ∧
 1/50 + 33/50*A ≤ Real.sqrt n) := by
  intro n hn B
  obtain ⟨h₁,h₂⟩ := bound n hn
  refine ⟨h₁,h₂,?_⟩
  change 1/50 + 33/50*A n ≤ Real.sqrt n
  by_cases h4 : 4 ≤ n
  · have hs : 2 ≤ Real.sqrt n := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      norm_num
      exact_mod_cast h4
    linarith
  by_cases h1 : n = 1
  · subst n;norm_num [A]
  have hp : n.Prime := by
    have h2 : 2 ≤ n := by omega
    interval_cases n <;> decide
  rw [prime hp]
  have hs : 1 ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    simp [hn]
  linarith
