import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenTriples

/-!
# The finite split behind the Chen count

Remove the two least prime factors in order. If the second is at
least the cube root, the remaining cofactor must be prime too.
This argument uses all positive inputs below N, with no upper cutoff.
-/

namespace ChenMass

private theorem cube_bound {N r : ℕ} (h : r^3 < N) :
    (r:ℝ) < (N:ℝ)^(1/3:ℝ) := by
  have he : ((N:ℝ)^(1/3:ℝ))^3 = N := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  by_contra! hu
  have hw := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _) hu 3
  rw [he] at hw
  exact h.not_ge (by exact_mod_cast hw)

/-- The last case needs no ordering convention on the last two primes
when it is later counted, but here we return them in increasing order. -/
theorem split_factors {N m : ℕ} (hm : 1 < m) (hN : m < N) :
    m.Prime ∨
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ m = r*s) ∨
    ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ s ≤ t ∧ m = r*s*t ∧
      (r:ℝ) < (N:ℝ)^(1/3:ℝ) ∧ ((s:ℝ) < (N:ℝ)^(1/3:ℝ) ∨ t.Prime) := by
  by_cases hmpr : m.Prime
  · exact Or.inl hmpr
  right
  let r := m.minFac
  let d := m/r
  have hr : r.Prime := Nat.minFac_prime hm.ne'
  have hrd : r ≤ d := Nat.minFac_le_div (by omega) hmpr
  have hdm : r*d = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  by_cases hdpr : d.Prime
  · exact Or.inl ⟨r,d,hr,hdpr,hrd,hdm.symm⟩
  right
  let s := d.minFac
  let t := d/s
  have hd : 1 < d := hr.one_lt.trans_le hrd
  have hs : s.Prime := Nat.minFac_prime hd.ne'
  have hst : s ≤ t := Nat.minFac_le_div (by omega) hdpr
  have htd : s*t = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
  have hdvd : d ∣ m := ⟨r,by rw [mul_comm,hdm]⟩
  have hrs : r ≤ s :=
    Nat.minFac_le_of_dvd hs.two_le ((Nat.minFac_dvd d).trans hdvd)
  have hmul : r*s*t = m := by rw [mul_assoc, htd, hdm]
  have hcube : r^3 ≤ m := by
    rw [← hmul, pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hrs) (hrs.trans hst)
  refine ⟨r,s,t,hr,hs,hrs,hst,hmul.symm,cube_bound (hcube.trans_lt hN),?_⟩
  by_cases ht : t.Prime
  · exact Or.inr ht
  left
  have ht1 : 1 < t := hs.one_lt.trans_le hst
  have htdvd : t ∣ d := ⟨s,by rw [mul_comm,htd]⟩
  have hmin : s ≤ t.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime ht1.ne').two_le
    ((Nat.minFac_dvd t).trans htdvd)
  have hs2 := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) ht)
  have hs3 : s^3 ≤ d := by
    rw [pow_succ', ← htd]
    exact Nat.mul_le_mul_left _ hs2
  exact cube_bound ((hs3.trans (Nat.le_of_dvd (by omega) hdvd)).trans_lt hN)

end ChenMass
