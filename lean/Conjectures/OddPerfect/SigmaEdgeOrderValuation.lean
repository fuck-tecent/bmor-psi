import Mathlib

open Finset

theorem Conjectures.OddPerfect.SigmaEdgeOrderValuation : (by
  classical
  exact
    ∀ p q a : ℕ, Nat.Prime p → Nat.Prime q → Odd q →
      let S := (p^a).divisors.sum id
      q ∣ S →
      let d := orderOf (p : ZMod q)
      (q ∣ p-1 → S.factorization q = (a+1).factorization q) ∧
      (¬ q ∣ p-1 → 1 < d ∧ d ∣ (a+1) ∧ d ∣ (q-1) ∧
        S.factorization q = (p^d-1).factorization q + ((a+1)/d).factorization q)) := by
  intro p q a hp hq hodd S hS d
  let : Fact q.Prime := ⟨hq⟩
  have hgeom : S * (p - 1) = p^(a+1) - 1 := by
    unfold S
    rw [Nat.divisors_prime_pow hp, sum_map]
    exact geom_sum_mul_of_one_le hp.one_lt.le _
  have hpow : 1 < p^(a+1) := one_lt_pow₀ hp.one_lt (by omega)
  have hs0 : S ≠ 0 := by
    intro he
    rw [he, zero_mul] at hgeom
    omega
  have hval : S.factorization q + (p-1).factorization q = (p^(a+1)-1).factorization q := by
    rw [← hgeom, Nat.factorization_mul hs0 (Nat.sub_ne_zero_of_lt hp.one_lt)]
    rfl
  have hcast (b : ℕ) : q ∣ p^b - 1 ↔ (p : ZMod q)^b = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),
      Nat.cast_pow, Nat.cast_one, sub_eq_zero]
  have he : (p : ZMod q)^(a+1) = 1 :=
    (hcast _).mp (hgeom ▸ dvd_mul_of_dvd_left hS (p-1))
  have hne : (p : ZMod q) ≠ 0 := by
    intro h
    simp [h] at he
  have hnd : ¬q ∣ p := mt (ZMod.natCast_eq_zero_iff p q).mpr hne
  constructor
  · intro hd
    have h := Nat.multiplicity_pow_sub_pow hodd hp.one_lt hd hnd (show a+1 ≠ 0 by omega)
    rw [one_pow] at h
    simp only [Nat.factorization_def _ hq] at hval ⊢
    rw [h, add_comm (multiplicity q (p - 1))] at hval
    exact Nat.add_right_cancel hval
  · intro hd
    have hdv : d ∣ a+1 := orderOf_dvd_of_pow_eq_one he
    have hdq : d ∣ q-1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdv (Nat.succ_pos _)
    have hd1 : d ≠ 1 := by
      intro h1
      apply hd
      simpa [h1] using (hcast d).mpr (pow_orderOf_eq_one (p : ZMod q))
    refine ⟨by omega, hdv, hdq, ?_⟩
    have he' : q ∣ p^d - 1 := (hcast _).mpr (pow_orderOf_eq_one (p : ZMod q))
    have h := Nat.multiplicity_pow_sub_pow hodd (one_lt_pow₀ hp.one_lt hdpos.ne')
      he' (fun h => hnd (hq.dvd_of_dvd_pow h))
      (show (a+1)/d ≠ 0 from (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdv) hdpos).ne')
    rw [one_pow, ← pow_mul, Nat.mul_div_cancel' hdv] at h
    rw [Nat.factorization_eq_zero_of_not_dvd hd, add_zero] at hval
    rw [hval]
    simpa only [Nat.factorization_def _ hq] using h
