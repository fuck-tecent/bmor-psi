import Mathlib

open Finset

theorem Conjectures.Goldbach.GranvilleCenteredDivisorExpansion : (by
  classical
  exact ∀ (P : Finset ℕ) (q h : ℕ) (T : ℝ) (f g : ℕ → ℂ),
    0 < q → 0 < T →
    (∀ p ∈ P, p.Prime ∧ ¬ p ∣ q) →
    let d := ∏ p ∈ P, p
    (∀ a : ℕ, a ∣ q * d → ∀ m r : ℕ, 0 < m → 0 < r →
      f (a * m) * g (a * r) = f m * g r) →
    (∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
      (if q ∣ n then (1 : ℂ) else 0) *
      (∏ p ∈ P, ((if p ∣ n then (1 : ℂ) else 0) - 1 / (p : ℂ))) *
      f n * g (n + h * q * d)) / (T : ℂ) =
      ∑ U ∈ P.powerset,
        let z := ∏ p ∈ U, p
        let b := q * ∏ p ∈ P \ U, p
        let Y := T / (b : ℝ)
        (-1 : ℂ) ^ U.card / ((z : ℂ) * b) *
          ((∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, f m * g (m + h * z)) / (Y : ℂ))) := by
  intro P q h T f g hq hT hp d hfg
  let A (p : ℕ) := -(1 / (p:ℂ))
  let B (n p : ℕ) := if p ∣ n then (1:ℂ) else 0
  have expn (n : ℕ) : (∏ p ∈ P, ((if p ∣ n then (1:ℂ) else 0) - 1 / (p:ℂ))) =
      ∑ U ∈ P.powerset, (∏ p ∈ U, A p) * ∏ p ∈ P \ U, B n p := by
    rw [← Finset.prod_add]
    exact prod_congr rfl fun p _ => by unfold A B; ring
  simp_rw [expn,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl ?_
  intro U hu
  have sub := mem_powerset.mp hu
  let z := ∏ p ∈ U, p
  let b := q * ∏ p ∈ P \ U, p
  have hb : 0 < b := Nat.mul_pos hq (prod_pos fun p h => (hp p (mem_sdiff.mp h).1).1.pos)
  have he : b*z = q*d := by
    unfold b z d
    rw [mul_assoc,prod_sdiff sub]
  have hc : q.Coprime (∏ p ∈ P \ U, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    obtain ⟨h1,h2⟩ := hp p (mem_sdiff.mp h).1
    exact (h1.coprime_iff_not_dvd.mpr h2).symm
  have hA : ∏ p ∈ U, A p = (-1:ℂ)^U.card / (z:ℂ) := by
    simp [A,z,prod_neg,div_eq_mul_inv]
  have heq (n : ℕ) : (if q ∣ n then (1:ℂ) else 0) *
      ((∏ p ∈ U, A p) * ∏ p ∈ P \ U, B n p) * f n * g (n + h*q*d) =
      if b ∣ n then ((-1:ℂ)^U.card / (z:ℂ)) * (f n * g (n+h*q*d)) else 0 := by
    rw [hA]
    by_cases hj : q ∣ n
    · by_cases hall : ∀ p ∈ P \ U, p ∣ n
      · have hdv : b ∣ n := hc.mul_dvd_of_dvd_of_dvd hj
          (Finset.prod_primes_dvd n (fun p h => (hp p (mem_sdiff.mp h).1).1.prime) hall)
        have ho : ∏ p ∈ P \ U, B n p = 1 := prod_eq_one fun p h => by simp [B,hall p h]
        simp [hj,hdv,ho,mul_assoc]
      · push Not at hall
        obtain ⟨p,hp',hnp⟩ := hall
        have hnb : ¬ b ∣ n := fun hdv => hnp ((dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun p => p) hp') q).trans hdv)
        have ho : ∏ p ∈ P \ U, B n p = 0 := prod_eq_zero hp' (by simp [B,hnp])
        simp [hnb,ho]
    · have hnb : ¬ b ∣ n := fun hdv => hj ((dvd_mul_right q _).trans hdv)
      simp [hj,hnb]
  simp_rw [heq]
  rw [← Finset.sum_filter,← Finset.mul_sum]
  have hm : (∑ n ∈ (Icc 1 ⌊T⌋₊).filter (fun n => b ∣ n), f n * g (n+h*q*d)) =
      ∑ m ∈ Icc 1 ⌊T/(b:ℝ)⌋₊, f m * g (m+h*z) := by
    symm
    rw [Nat.floor_div_natCast]
    refine sum_bij (fun m _ => b*m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hb hm1,?_⟩,dvd_mul_right _ _⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hb).mp hm2
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hb h
    · intro n hn
      obtain ⟨hi,m,rfl⟩ := mem_filter.mp hn
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
      refine ⟨m,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hb).mpr (by rwa [mul_comm])⟩,rfl⟩
      exact Nat.pos_of_mul_pos_left hlo
    · intro m hm
      have hp' := (mem_Icc.mp hm).1
      rw [show b*m+h*q*d = b*(m+h*z) by rw [mul_assoc h q d,← he]; ring]
      exact (hfg b ⟨z,he.symm⟩ m _ hp' (by omega)).symm
  rw [hm]
  change _ = (-1:ℂ)^U.card / ((z:ℂ)*b) * ((∑ m ∈ Icc 1 ⌊T/(b:ℝ)⌋₊, f m * g (m+h*z)) / (((T/(b:ℝ):ℝ)):ℂ))
  rw [Complex.ofReal_div,Complex.ofReal_natCast]
  have hz : 0 < z := prod_pos fun p h => (hp p (sub h)).1.pos
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hz' : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have ht' : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
