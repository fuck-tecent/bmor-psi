import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.FctRad : (by
  classical
  exact
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    24*(a*b+b*c+c*a) ≤ 23*a*b*c →
    (∏ p ∈ (x^a*y^b*z^c).primeFactors, p)^24 < (z^c)^23) := by
  intro x a y b z c hx hy hz ha hb hc _ _ _ he _ h
  have hpf : (x^a*y^b*z^c).primeFactors = (x*y*z).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_pow x (by omega),Nat.primeFactors_pow y (by omega),
        Nat.primeFactors_pow z (by omega),Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_mul (by positivity) (by positivity)]
  rw [hpf]
  have hu : x^a < z^c := by
    have : 0 < y^b := by positivity
    omega
  have hv : y^b ≤ z^c := by omega
  have hr : (x*y*z)^(a*b*c) < (z^c)^(a*b+b*c+c*a) := by
    calc
      _ = (x^a)^(b*c) * (y^b)^(c*a) * (z^c)^(a*b) := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
        ring
      _ < (z^c)^(b*c) * (z^c)^(c*a) * (z^c)^(a*b) :=
        Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hu (by positivity)) (by positivity)
            |>.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _))) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add,show b*c+c*a+a*b = a*b+b*c+c*a by omega]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity)
    (Nat.prod_primeFactors_dvd (x*y*z))) 24)
  by_contra! hle
  have hd := Nat.pow_le_pow_left hle (a*b*c)
  have ht := Nat.pow_lt_pow_left hr (by decide : 24 ≠ 0)
  have hm := Nat.pow_le_pow_right (show 0 < z^c by positivity) h
  rw [← pow_mul (x*y*z),← pow_mul (z^c)] at ht hd
  rw [mul_comm (a*b*c), mul_comm (a*b+b*c+c*a)] at ht
  rw [show 23*(a*b*c) = 23*a*b*c by ring] at hd
  exact (not_lt_of_ge (hm.trans hd)) ht
