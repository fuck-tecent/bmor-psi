import Conjectures.Goldbach.FctQuartic.HexHeight
import Conjectures.Goldbach.FctQuartic.Dyadic

namespace Quartic.Hex
open Real OAI.NumberTheory.Beal
variable {a b y A J C : ℕ} {u : ℝ}

lemma bound {d : ℕ} (h : Data u A J C) (hc : C ≤ A)
    (hd : 80 ≤ d)
    (hn : (1+u+1/6)*log 2 + 2.936 ≤ (0.20865-1/6)*d*log 2) :
    A ≤ 2^d := by
  by_contra! hh
  have ho : (2:ℝ)^d < A := by exact_mod_cast hh
  have hl := Real.log_lt_log (by positivity) ho
  rw [log_pow] at hl
  have hi := log_bound h
  have hg : logHt A J C ≤ log A + log 2 := by
    rw [←log_mul (by have := h.sum.a_pos; positivity) (by norm_num)]
    apply log_le_log
    · exact_mod_cast lt_of_lt_of_le h.sum.a_pos (le_max_left A (max J C))
    exact_mod_cast (show max A (max J C) ≤ A*2 by have := h.sum.b_le;omega)
  have hdl := mul_le_mul_of_nonneg_right (show (80:ℝ) ≤ d by exact_mod_cast hd)
    (show 0 ≤ log 2 by linarith [log_two_gt_d9])
  rcases le_total 9 (logHt A J C/6) with h0|h0
  · rw [max_eq_left h0] at hi
    linarith
  · rw [max_eq_right h0] at hi
    linarith [log_two_gt_d9]

lemma oddBox (ha : Odd a) (hb : Odd b) (hy : 1 < y) (hc : Nat.Coprime a b)
    (he : a^7+b^7=2*y^2 ∨ a^7 = b^7+2*y^2) (hlt : b^7 < a^7) :
    a^7 ≤ 2^141 := by
  have ha0 : 0 < a := by have := Nat.odd_iff.mp ha;omega
  have hb0 : 0 < b := by have := Nat.odd_iff.mp hb;omega
  have H := primitive (pow_pos ha0 7) (pow_pos hb0 7) (show 0 < 2*y^2 by positivity)
    (hc.pow 7 7) (by omega)
  apply bound (u:=1/2) (J:=2*y^2) _ hlt.le (by decide)
  · push_cast;linarith [log_two_gt_d9]
  refine ⟨H,by norm_num,fun p h => .inl (Full.pow ha0 7 _ p.property h),
    fun p h => .inl (Full.pow hb0 7 _ p.property h),?_⟩
  intro p hp
  rcases p.property.dvd_or_dvd hp with d|d
  · exact .inr ⟨(Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp d,le_rfl⟩
  left
  rw [Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply]
  exact le_trans (Full.pow (by omega : 0 < y) 2 _ p.property d) (Nat.le_add_left ..)

lemma dyadBox (ha : Odd a) (hb : 0 < b) (hy : 1 < y) (hc : Nat.Coprime a b)
    (he : Split a b y 7) :
    max (a^7) (32*b^7) ≤ 2^133 := by
  have ha0 : 0 < a := by have := Nat.odd_iff.mp ha;omega
  have hc' : (a^7).Coprime (2^5*b^7) :=
    ((ha.coprime_two_right.pow_right _).mul_right (hc.pow_right _)).pow_left _
  let B := 2^5*b^7
  have H := primitive (by positivity) (by positivity) (by positivity) hc' (S:=y^2) he
  have ord (p : Nat.Primes) (hd : p.val ∣ B) : 7 ≤ B.factorization p.val ∨
      B.factorization p.val = 5 ∧ p.val = 2 := by
    unfold B at *
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply]
    by_cases hp : p.val ∣ b^7
    · exact .inl ((Full.pow hb 7 _ p.property hp).trans (Nat.le_add_left ..))
    have h2 := (Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp
        (p.property.dvd_of_dvd_pow ((p.property.dvd_or_dvd hd).resolve_right hp))
    right
    rw [Nat.factorization_eq_zero_of_not_dvd hp,h2]
    rw [Nat.factorization_pow_self Nat.prime_two,add_zero];exact ⟨rfl,rfl⟩
  have ord' (p : Nat.Primes) (hd : p.val ∣ a^7) :
      7 ≤ (a^7).factorization p.val ∨ (a^7).factorization p.val = 5 ∧ p.val=2 :=
    .inl (Full.pow ha0 7 _ p.property hd)
  have yord (p : Nat.Primes) (hd : p.val ∣ y^2) :
      2 ≤ (y^2).factorization p.val ∨ p.val = 2 ∧ (1:ℝ)/2 ≤ 1/6 :=
    .inl (Full.pow (by omega : 0 < y) 2 _ p.property hd)
  have data : Data (1/6) (max (a^7) B) (y^2) (min (a^7) B) := by
    rcases le_total B (a^7) with le|le
    · rw [max_eq_left le,min_eq_right le];exact ⟨H,le_rfl,ord',ord,yord⟩
    rw [max_eq_right le,min_eq_left le];exact ⟨H.cba,le_rfl,ord,ord',yord⟩
  apply bound data min_le_max (by decide)
  push_cast;linarith [log_two_gt_d9]

end Quartic.Hex
