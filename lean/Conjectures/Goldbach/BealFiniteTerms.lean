import Mathlib
import Conjectures.Goldbach.OaiDec12B02Abc

theorem Conjectures.Goldbach.BealFiniteTerms : (by
  classical
  exact
    {(A,B,C) : ℕ × ℕ × ℕ | ∃ x y z a b c : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ A=x^a ∧ B=y^b ∧ C=z^c ∧ A+B=C ∧ ¬ (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)}.Finite) := by
  classical
  refine (Conjectures.Goldbach.OaiDec12B02Abc (1/11) (by norm_num)).subset ?_
  rintro ⟨A,B,C⟩ ⟨x,y,z,a,b,c,hx,hy,hz,ha,hb,hc,rfl,rfl,rfl,hs,hprim⟩
  have hA : 0 < x^a := pow_pos hx _
  have hB : 0 < y^b := pow_pos hy _
  have hC : 0 < z^c := pow_pos hz _
  have co : Nat.Coprime (x^a) (y^b) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2
    exact hprim ⟨p,hp,hp.dvd_of_dvd_pow h1,hp.dvd_of_dvd_pow h2,
      hp.dvd_of_dvd_pow (hs ▸ dvd_add h1 h2 : p ∣ z^c)⟩
  have ac : Nat.Coprime (x^a) (z^c) := hs ▸ Nat.coprime_self_add_right.mpr co
  have bc : Nat.Coprime (y^b) (z^c) := hs ▸ Nat.coprime_add_self_right.mpr co.symm
  refine ⟨hA,hB,hC,?_,hs,?_⟩
  · intro m hm n hn hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm hn
    rcases hm with rfl|rfl|rfl <;> rcases hn with rfl|rfl|rfl <;>
      first | exact (hne rfl).elim | assumption | exact co.symm | exact ac.symm | exact bc.symm
  have hrad : (x^a * y^b * z^c).primeFactors.prod id ≤ x*y*z := by
    rw [Nat.primeFactors_mul (mul_pos hA hB).ne' hC.ne', Nat.primeFactors_mul hA.ne' hB.ne',
      Nat.primeFactors_pow x (by omega : a ≠ 0), Nat.primeFactors_pow y (by omega : b ≠ 0),
      Nat.primeFactors_pow z (by omega : c ≠ 0), ← Nat.primeFactors_mul hx.ne' hy.ne',
      ← Nat.primeFactors_mul (mul_pos hx hy).ne' hz.ne']
    exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have hp : (x*y*z)^12 < (z^c)^11 := by
    have leftB (i : ℕ) (hj : 12 ≤ a*i) (hpos : i ≠ 0) :
        x^12 < (z^c)^i := by
      exact (Nat.pow_le_pow_right hx hj).trans_lt (by
        rw [pow_mul]; exact Nat.pow_lt_pow_left (by omega) hpos)
    have midB (i : ℕ) (hj : 12 ≤ b*i) : y^12 ≤ (z^c)^i :=
      (Nat.pow_le_pow_right hy hj).trans (by
        rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) _)
    have rightB (i : ℕ) (hj : 12 ≤ c*i) : z^12 ≤ (z^c)^i := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hz hj
    have bound (i j k : ℕ) (hi : i ≠ 0) (h1 : 12 ≤ a*i) (h2 : 12 ≤ b*j)
        (h3 : 12 ≤ c*k) (he : i+j+k = 11) : (x*y*z)^12 < (z^c)^11 := by
      rw [mul_pow, mul_pow, ← he, pow_add, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le (leftB i h1 hi) (midB j h2) (pow_pos hC _))
        (rightB k h3) (pow_pos hC _)
    by_cases ha' : 4 ≤ a
    · apply bound 3 4 4 <;> omega
    by_cases hb' : 4 ≤ b
    · apply bound 4 3 4 <;> omega
    by_cases hc' : 4 ≤ c
    · apply bound 4 4 3 <;> omega
    have ea : a = 3 := by omega
    have eb : b = 3 := by omega
    have ec : c = 3 := by omega
    rw [ea, eb, ec] at hs
    exact (fermatLastTheoremThree x y z hx.ne' hy.ne' hz.ne' hs).elim
  let R := (x^a * y^b * z^c).primeFactors.prod id
  have h : R^12 < (z^c)^11 := (Nat.pow_le_pow_left hrad _).trans_lt hp
  change (R : ℝ) ^ (1 + (1:ℝ)/11) < ((z^c : ℕ) : ℝ)
  apply lt_of_pow_lt_pow_left₀ 11 (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), show (1 + (1:ℝ)/11) * ↑(11:ℕ) = ↑(12:ℕ) by norm_num,
    Real.rpow_natCast] 
  exact_mod_cast h
