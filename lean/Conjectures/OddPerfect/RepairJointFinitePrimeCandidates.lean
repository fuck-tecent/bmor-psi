import Mathlib

namespace Conjectures.OddPerfect.JointAux

theorem sig_mul {m k : ℕ} (h : m.Coprime k) :
    (m * k).divisors.sum id = m.divisors.sum id * k.divisors.sum id :=
  Nat.Coprime.sum_divisors_mul h

theorem sig_sq {z : ℕ} (hz : z.Prime) : (z ^ 2).divisors.sum id = z ^ 2 + z + 1 := by
  rw [Nat.sum_divisors_prime_pow hz]
  simp [Finset.sum_range_succ]
  ring

theorem sig_pos {m : ℕ} (hm : m ≠ 0) : 0 < m.divisors.sum id :=
  Finset.sum_pos (fun i hi => Nat.pos_of_mem_divisors hi) (Nat.nonempty_divisors.mpr hm)

theorem div_gcd_dvd {R X Y : ℕ} (hR : 0 < R) (h : R ∣ X * Y) : R / Nat.gcd R X ∣ Y := by
  have hg : 0 < Nat.gcd R X := Nat.gcd_pos_of_pos_left X hR
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have e1 : Nat.gcd R X * (R / Nat.gcd R X) = R := Nat.mul_div_cancel' (Nat.gcd_dvd_left R X)
  have e2 : Nat.gcd R X * (X / Nat.gcd R X) = X := Nat.mul_div_cancel' (Nat.gcd_dvd_right R X)
  have h' : Nat.gcd R X * (R / Nat.gcd R X) ∣ Nat.gcd R X * ((X / Nat.gcd R X) * Y) := by
    rw [e1, ← mul_assoc, e2]
    exact h
  have h'' := Nat.dvd_of_mul_dvd_mul_left hg h'
  exact hcop.dvd_of_dvd_mul_left h''

theorem b_eq (s : ℕ) (hs : s ≠ 0) :
    ∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2)) =
      s * ∏ q ∈ s.primeFactors.filter (fun q => Odd (s.factorization q)), q := by
  have h1 : ∀ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2)) =
      q ^ s.factorization q * (if Odd (s.factorization q) then q else 1) := by
    intro q _
    rcases Nat.even_or_odd (s.factorization q) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hno : ¬ Odd (s.factorization q) := by
        rw [Nat.not_odd_iff_even]
        exact ⟨k, hk⟩
      rw [if_neg hno, mul_one]
      congr 1
      omega
    · rw [if_pos ⟨k, hk⟩, ← pow_succ]
      congr 1
      omega
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_filter,
    ← Nat.prod_primeFactors_pow_factorization hs]

theorem coprime_sq_succ {z : ℕ} (hzp : z.Prime) : Nat.Coprime z (z ^ 2 + z + 1) := by
  apply (Nat.Prime.coprime_iff_not_dvd hzp).mpr
  intro hd
  have h1 : z ∣ z ^ 2 + z := ⟨z + 1, by ring⟩
  have : z ∣ 1 := (Nat.dvd_add_right h1).mp hd
  exact hzp.one_lt.ne' (Nat.dvd_one.mp this)

end Conjectures.OddPerfect.JointAux

open Conjectures.OddPerfect.JointAux in
theorem Conjectures.OddPerfect.RepairJointFinitePrimeCandidates : (by
  classical
  exact
    let σ := fun n : ℕ => n.divisors.sum id
    ∀ n r s : ℕ, 0<n → Odd n → 0<s → Odd s → r.Prime → Odd r → r∣n →
      s.Coprime n → σ n = 2*(n/r)*s →
      let b := ∏ q ∈ s.primeFactors, q^(2*((s.factorization q+1)/2))
      let R := ∏ q ∈ s.primeFactors.filter (fun q => Odd (s.factorization q)), q
      let R₀ := R / Nat.gcd R (σ b)
      let cand := (σ b).primeFactors.filter (fun z => Odd z ∧ z.Coprime (n*s) ∧
        z^2 ∣ σ b ∧ Nat.lcm R₀ r ∣ z^2+z+1)
      ∀ z : ℕ, (z ∈ cand) ↔
        (z.Prime ∧ Odd z ∧ z.Coprime (n*s) ∧ (b*z^2 ∣ σ (n*(b*z^2))) ∧ (r ∣ σ (z^2)))) := by
  classical
  intro σ n r s hn hnodd hs hsodd hr hrodd hrn hsn hσ b R R₀ cand z
  have hs0 : s ≠ 0 := hs.ne'
  have hbR : b = s * R := b_eq s hs0
  have hRpos : 0 < R := Finset.prod_pos (fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos)
  have hRs : R ∣ s := (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd s)
  have hb0 : b ≠ 0 := by
    rw [hbR]
    positivity
  have hX0 : σ b ≠ 0 := (sig_pos hb0).ne'
  have hs2 : Nat.Coprime s 2 := Nat.coprime_two_right.mpr hsodd
  have hnr : n / r ∣ n := Nat.div_dvd_of_dvd hrn
  have hsA : Nat.Coprime s (2 * (n / r)) := Nat.Coprime.mul_right hs2 (hsn.coprime_dvd_right hnr)
  have hRA : Nat.Coprime R (2 * (n / r)) := hsA.coprime_dvd_left hRs
  have hRn : Nat.Coprime R n := hsn.coprime_dvd_left hRs
  have hbn : Nat.Coprime b n := by
    rw [hbR]
    exact Nat.coprime_mul_iff_left.mpr ⟨hsn, hRn⟩
  have hσn : n.divisors.sum id = 2 * (n / r) * s := hσ
  have key : z.Prime → z.Coprime (n * s) →
      σ (n * (b * z ^ 2)) = 2 * (n / r) * s * (σ b * (z ^ 2 + z + 1)) := by
    intro hzp hzc
    obtain ⟨hzn, hzs⟩ := Nat.coprime_mul_iff_right.mp hzc
    have hzb : z.Coprime b := by
      rw [hbR]
      exact Nat.Coprime.mul_right hzs (hzs.coprime_dvd_right hRs)
    have hbz : b.Coprime (z ^ 2) := hzb.symm.pow_right 2
    have hnz : n.Coprime (z ^ 2) := hzn.symm.pow_right 2
    have hn_bz : n.Coprime (b * z ^ 2) := Nat.Coprime.mul_right hbn.symm hnz
    show (n * (b * z ^ 2)).divisors.sum id =
      2 * (n / r) * s * (b.divisors.sum id * (z ^ 2 + z + 1))
    rw [sig_mul hn_bz, sig_mul hbz, sig_sq hzp, hσn]
  constructor
  · intro hz
    obtain ⟨hzpf, hzodd, hzc, hz2, hl⟩ := Finset.mem_filter.mp hz
    have hzp : z.Prime := Nat.prime_of_mem_primeFactors hzpf
    refine ⟨hzp, hzodd, hzc, ?_, ?_⟩
    · rw [key hzp hzc]
      obtain ⟨_, hzs⟩ := Nat.coprime_mul_iff_right.mp hzc
      have hgR : Nat.gcd R (σ b) * R₀ = R := Nat.mul_div_cancel' (Nat.gcd_dvd_left R (σ b))
      have hgz : Nat.Coprime (Nat.gcd R (σ b)) (z ^ 2) :=
        (hzs.coprime_dvd_right ((Nat.gcd_dvd_left R (σ b)).trans hRs)).symm.pow_right 2
      have hgzX : Nat.gcd R (σ b) * z ^ 2 ∣ σ b :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd hgz (Nat.gcd_dvd_right R (σ b)) hz2
      have hR0Y : R₀ ∣ z ^ 2 + z + 1 := (Nat.dvd_lcm_left R₀ r).trans hl
      have e : b * z ^ 2 = s * (Nat.gcd R (σ b) * z ^ 2) * R₀ := by
        calc b * z ^ 2 = s * R * z ^ 2 := by rw [hbR]
          _ = s * (Nat.gcd R (σ b) * R₀) * z ^ 2 := by rw [hgR]
          _ = _ := by ring
      have e2 : 2 * (n / r) * s * (σ b * (z ^ 2 + z + 1)) =
          2 * (n / r) * (s * σ b * (z ^ 2 + z + 1)) := by ring
      rw [e, e2]
      exact Dvd.dvd.mul_left (mul_dvd_mul (mul_dvd_mul_left s hgzX) hR0Y) _
    · show r ∣ (z ^ 2).divisors.sum id
      rw [sig_sq hzp]
      exact (Nat.dvd_lcm_right R₀ r).trans hl
  · rintro ⟨hzp, hzodd, hzc, hdiv, hr2⟩
    obtain ⟨hzn, hzs⟩ := Nat.coprime_mul_iff_right.mp hzc
    rw [key hzp hzc] at hdiv
    have hrY : r ∣ z ^ 2 + z + 1 := by
      rw [← sig_sq hzp]
      exact hr2
    have hz2 : z ^ 2 ∣ σ b := by
      have h1 : z ^ 2 ∣ σ b * (2 * (n / r) * s * (z ^ 2 + z + 1)) := by
        have e : 2 * (n / r) * s * (σ b * (z ^ 2 + z + 1)) =
            σ b * (2 * (n / r) * s * (z ^ 2 + z + 1)) := by ring
        rw [← e]
        exact (dvd_mul_left _ b).trans hdiv
      have hc : Nat.Coprime (z ^ 2) (2 * (n / r) * s * (z ^ 2 + z + 1)) := by
        apply Nat.Coprime.pow_left
        refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) hzs)
          (coprime_sq_succ hzp)
        · exact Nat.coprime_two_right.mpr hzodd
        · exact hzn.coprime_dvd_right hnr
      exact hc.dvd_of_dvd_mul_right h1
    have hzpf : z ∈ (σ b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z two_ne_zero).trans hz2, hX0⟩
    have hRXY : R ∣ σ b * (z ^ 2 + z + 1) := by
      have h1 : s * R ∣ s * (2 * (n / r) * (σ b * (z ^ 2 + z + 1))) := by
        have e : s * (2 * (n / r) * (σ b * (z ^ 2 + z + 1))) =
            2 * (n / r) * s * (σ b * (z ^ 2 + z + 1)) := by ring
        rw [e, ← hbR]
        exact (dvd_mul_right b (z ^ 2)).trans hdiv
      have h2 := Nat.dvd_of_mul_dvd_mul_left hs h1
      exact hRA.dvd_of_dvd_mul_left h2
    have hR0 : R₀ ∣ z ^ 2 + z + 1 := div_gcd_dvd hRpos hRXY
    exact Finset.mem_filter.mpr ⟨hzpf, hzodd, hzc, hz2, Nat.lcm_dvd hR0 hrY⟩
