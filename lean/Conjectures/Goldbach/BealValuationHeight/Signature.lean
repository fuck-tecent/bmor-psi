import Mathlib

namespace Sesame7.Beal

private lemma small_signatures :
    ∀ i j k : Fin 7, 2 ≤ i.val → 2 ≤ j.val → 2 ≤ k.val →
      j.val*k.val + i.val*k.val + i.val*j.val < i.val*j.val*k.val →
      42 * (j.val*k.val + i.val*k.val + i.val*j.val) ≤
        41 * (i.val*j.val*k.val) := by
  decide +kernel

private lemma large_signature {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 7 ≤ c) (h : b*c+a*c+a*b < a*b*c) :
    42*(b*c+a*c+a*b) ≤ 41*(a*b*c) := by
  have one : 3 ≤ a ∨ 3 ≤ b := by
    by_contra! hn
    obtain rfl : a = 2 := by omega
    obtain rfl : b = 2 := by omega
    omega
  have v := Nat.mul_le_mul_left (a*b) hc
  rcases one with u | u
  · linarith only [v, Nat.mul_le_mul_left (b*c) u, Nat.mul_le_mul_left (a*c) hb]
  · linarith only [v, Nat.mul_le_mul_left (a*c) u, Nat.mul_le_mul_left (b*c) ha]

theorem saving42 {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : b*c+a*c+a*b < a*b*c) :
    42*(b*c+a*c+a*b) ≤ 41*(a*b*c) := by
  by_cases h₁ : 7 ≤ c
  · exact large_signature ha hb h₁ h
  by_cases h₂ : 7 ≤ b
  · have t : c*b+a*b+a*c < a*c*b := by linarith only [h]
    linarith only [large_signature ha hc h₂ t]
  by_cases h₃ : 7 ≤ a
  · have t : c*a+b*a+b*c < b*c*a := by linarith only [h]
    linarith only [large_signature hb hc h₃ t]
  exact small_signatures ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ha hb hc h

private def rd (n : ℕ) := ∏ p ∈ n.primeFactors, p

private lemma rd_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rd (a*b) ≤ rd a * rd b := by
  unfold rd
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  apply Nat.le_mul_of_pos_right
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos

private lemma rd_power {x a : ℕ} (hx : 0 < x)
    (h : ∀ p ∈ x.primeFactors, a ≤ x.factorization p) :
    (rd x)^a ≤ x := by
  unfold rd
  rw [← Finset.prod_pow]
  apply le_trans _ (Nat.prod_primeFactors_pow_factorization hx.ne').ge
  exact Finset.prod_le_prod fun p hp =>
    Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (h p hp)

theorem valuation_power {x y z a b c : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : b*c+a*c+a*b < a*b*c) (hs : x+y=z)
    (dx : ∀ p ∈ x.primeFactors, a ≤ x.factorization p)
    (dy : ∀ p ∈ y.primeFactors, b ≤ y.factorization p)
    (dz : ∀ p ∈ z.primeFactors, c ≤ z.factorization p) :
    (∏ p ∈ (x*y*z).primeFactors, p)^42 ≤ z^41 := by
  have hrad : rd (x*y*z) ≤ rd x * rd y * rd z :=
    (rd_mul (Nat.mul_pos hx hy) hz).trans (Nat.mul_le_mul_right _ (rd_mul hx hy))
  have aux : (rd (x*y*z))^(a*b*c) ≤ z^(b*c+a*c+a*b) := by
    apply (Nat.pow_le_pow_left hrad _).trans
    rw [mul_pow, mul_pow, pow_add, pow_add]
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul
      · rw [mul_assoc, pow_mul]
        exact Nat.pow_le_pow_left ((rd_power hx dx).trans (by omega)) _
      · rw [mul_comm a b, mul_assoc, pow_mul]
        exact Nat.pow_le_pow_left ((rd_power hy dy).trans (by omega)) _
    · rw [mul_comm (a*b), pow_mul]
      exact Nat.pow_le_pow_left (rd_power hz dz) _
  change (rd (x*y*z))^42 ≤ z^41
  by_contra! hn
  have hl := Nat.pow_lt_pow_left hn (show a*b*c ≠ 0 by positivity)
  apply hl.not_ge
  calc
    _ = (rd (x*y*z)^(a*b*c))^42 := by rw [← pow_mul, ← pow_mul, mul_comm 42]
    _ ≤ (z^(b*c+a*c+a*b))^42 := Nat.pow_le_pow_left aux _
    _ = z^(42*(b*c+a*c+a*b)) := by rw [← pow_mul, mul_comm _ 42]
    _ ≤ z^(41*(a*b*c)) := Nat.pow_le_pow_right hz (saving42 ha hb hc h)
    _ = _ := pow_mul _ _ _

end Sesame7.Beal
