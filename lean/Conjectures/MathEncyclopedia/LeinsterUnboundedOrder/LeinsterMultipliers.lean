import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.BoxGrowthGeneral

namespace SelectionLeinster

open BigOperators

def oddMultiplier (d : ℕ) := 1+2^(d-1)

def termMultiplier (d : ℕ) := 2^(d+1)*oddMultiplier d

theorem oddMultiplier_coprime (d : ℕ) (hd : 1 ≤ d) :
    (oddMultiplier d).Coprime (oddMultiplier (d+1)) := by
  have he : 2*oddMultiplier d = oddMultiplier (d+1)+1 := by
    unfold oddMultiplier
    have hd' : d-1+1=d := by omega
    rw [show d+1-1=d by omega, ← hd', pow_succ]
    rw [show d-1+1-1 = d-1 by omega]
    ring
  have h₀ := Nat.gcd_dvd_left (oddMultiplier d) (oddMultiplier (d+1))
  have h₁ := Nat.gcd_dvd_right (oddMultiplier d) (oddMultiplier (d+1))
  have h₂ : Nat.gcd (oddMultiplier d) (oddMultiplier (d+1)) ∣ 2*oddMultiplier d :=
    dvd_mul_of_dvd_right h₀ _
  rw [he] at h₂
  exact Nat.dvd_one.mp (by simpa using Nat.dvd_sub h₂ h₁)

theorem termMultiplier_weight_eq (d : ℕ) (hd : 1 ≤ d) :
    (1+2^d)^2 = 1+termMultiplier d := by
  unfold termMultiplier oddMultiplier
  have he : 2^d = 2^(d-1)*2 := by
    rw [← pow_succ, show d-1+1=d by omega]
  rw [pow_succ (2:ℕ) d]
  simp only [he]
  ring

theorem two_multiplier_coefficients (d k : ℕ) (hd : 2 ≤ d) :
    ∃ a b : ℤ,
      (termMultiplier d : ℤ)^(k+1)*a + (termMultiplier (d+1) : ℤ)^(k+1)*b =
        2^((d+1)*(k+1)) ∧
      |a| ≤ (2*oddMultiplier (d+1) : ℤ)^(k+1) ∧
      |b| ≤ (oddMultiplier d : ℤ)^(k+1)+1 := by
  let A : ℕ := (oddMultiplier d)^(k+1)
  let B : ℕ := (2*oddMultiplier (d+1))^(k+1)
  have hc : (oddMultiplier d).Coprime (2*oddMultiplier (d+1)) := by
    apply Nat.Coprime.mul_right
    · have ho : Odd (oddMultiplier d) := by
        exact odd_one.add_even (even_two.pow_of_ne_zero (by omega))
      exact ho.coprime_two_right
    · exact oddMultiplier_coprime d (by omega)
  have hAB : A.Coprime B := hc.pow _ _
  have hB : (0:ℤ) < B := by dsimp [B,oddMultiplier]; positivity
  have hg : Int.gcd (A:ℤ) (B:ℤ) = 1 := by simpa [Int.gcd] using hAB
  obtain ⟨a,b,hab,ha,haB,hb⟩ := LeinsterSplice.bounded_diophantine
    (u := (B:ℤ)) (a := (A:ℤ)) (v := 1) hB (by simp [hg])
  refine ⟨a,b,?_,?_,?_⟩
  · have eA : (termMultiplier d : ℤ)^(k+1) =
        (2:ℤ)^((d+1)*(k+1)) * A := by
      simp only [A,termMultiplier,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,← pow_mul]
    have eB : (termMultiplier (d+1) : ℤ)^(k+1) =
        (2:ℤ)^((d+1)*(k+1)) * B := by
      simp only [B,termMultiplier,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [pow_succ (2:ℤ) (d+1), mul_assoc, mul_pow, ← pow_mul]
    rw [eA,eB]
    linear_combination (2:ℤ)^((d+1)*(k+1))*hab
  · rw [abs_of_nonneg ha]
    exact_mod_cast haB.le
  · have hp : (0:ℤ) ≤ A := by positivity
    rw [abs_mul,abs_of_pos hB,abs_of_nonneg hp] at hb
    change |b| ≤ (A : ℤ)+1
    have h1 : (1:ℤ) ≤ B := by omega
    have hs := mul_le_mul_of_nonneg_right h1 (show (0:ℤ) ≤ 1 by decide)
    have ht : (B:ℤ)*|b| ≤ B*((A:ℤ)+1) := by
      rw [abs_one] at hb
      linarith only [hb,hs]
    exact le_of_mul_le_mul_left ht hB

end SelectionLeinster
