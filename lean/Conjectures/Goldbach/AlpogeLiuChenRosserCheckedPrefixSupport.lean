import Mathlib

namespace RosserPrefix

private lemma small :
    ∀ t u : Fin 22, t.val.Prime → t.val.Coprime 330 → u.val < t.val →
      (u.val = 1 ∨ u.val.Prime ∧ u.val.Coprime 330) → 361*u.val ≤ 17*t.val^2 := by
  decide

private lemma ratio (t u : ℕ) (ht : t.Prime ∧ t.Coprime 330)
    (hu : u < t) (hs : u = 1 ∨ u.Prime ∧ u.Coprime 330) :
    361*u ≤ 17*t^2 := by
  by_cases hb : t < 22
  · exact small ⟨t,hb⟩ ⟨u,hu.trans hb⟩ ht.1 ht.2 hu hs
  · have h : 361 ≤ 17*t := by omega
    have := Nat.mul_le_mul_right t h
    nlinarith

private lemma large_coprime {q : ℕ} (hq : q.Prime) (h : 11 < q) : q.Coprime 330 := by
  apply hq.coprime_iff_not_dvd.2
  intro hd
  rw [show 330 = 2*3*5*11 by decide] at hd
  simp only [hq.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2),
    Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 5),
    Nat.dvd_prime (by decide : Nat.Prime 11)] at hd
  omega

end RosserPrefix

open RosserPrefix

theorem Conjectures.Goldbach.AlpogeLiuChenRosserCheckedPrefixSupport : (by
  classical
  exact
    let soft := fun p : ℕ => p.Prime ∧ p.Coprime 330
    let modulus := fun (A : List ℕ) (next mark : Option ℕ) =>
      (mark.getD 1)*A.prod*(next.getD 1)
    ∀ (z D : ℝ) (A : List ℕ) (t : ℕ) (next mark : Option ℕ),
      11 < z → 0 < D →
      A.Pairwise (fun p q => q < p) →
      A.getLast? = some t →
      (∀ p ∈ A, soft p ∧ (p : ℝ) < z) →
      (∀ p : ℕ, next = some p → soft p ∧ p < t) →
      (∀ q : ℕ, mark = some q → q.Prime ∧ z ≤ (q : ℝ)) →
      ((mark.getD 1 : ℕ) : ℝ) * (A.prod : ℝ) * (t : ℝ)^2 ≤ D →
      (modulus A next mark : ℝ) ≤ (17/361 : ℝ)*D ∧
      (modulus A next mark).Coprime 330 ∧
      (∀ q : ℕ, q.Prime → z ≤ (q : ℝ) →
        (q ∣ modulus A next mark ↔ mark=some q))) := by
  dsimp only
  intro z D A t next mark hz _ _ hlast hA hn hm hD
  have htA : t ∈ A := List.mem_of_mem_getLast? (Option.mem_def.2 hlast)
  obtain ⟨ht,htz⟩ := hA t htA
  have hnprops : next.getD 1 < t ∧
      (next.getD 1 = 1 ∨ (next.getD 1).Prime ∧ (next.getD 1).Coprime 330) := by
    cases next with
    | none => exact ⟨ht.1.one_lt, Or.inl rfl⟩
    | some p =>
      obtain ⟨hs,hlt⟩ := hn p rfl
      exact ⟨hlt,Or.inr hs⟩
  have hnC : (next.getD 1).Coprime 330 := by
    rcases hnprops.2 with h | h
    · rw [h]
      decide
    · exact h.2
  have hmC : (mark.getD 1).Coprime 330 := by
    cases mark with
    | none => decide
    | some p =>
      obtain ⟨hp, hpz⟩ := hm p rfl
      exact large_coprime hp (by exact_mod_cast hz.trans_le hpz)
  have hAC := Nat.coprime_list_prod_left_iff.2 (fun p hp => (hA p hp).1.2)
  refine ⟨?_, (hmC.mul_left hAC).mul_left hnC, ?_⟩
  · have hr : (361 : ℝ) * (next.getD 1 : ℕ) ≤ 17*(t : ℝ)^2 := by
      exact_mod_cast ratio t (next.getD 1) ht hnprops.1 hnprops.2
    have ht' : (next.getD 1 : ℕ) ≤ (17/361 : ℝ)*(t : ℝ)^2 := by linarith
    simp only [Nat.cast_mul]
    calc (mark.getD 1 : ℕ) * (A.prod : ℝ) * (next.getD 1 : ℕ)
        ≤ (mark.getD 1 : ℕ) * (A.prod : ℝ) * ((17/361 : ℝ)*(t : ℝ)^2) :=
          mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = (17/361 : ℝ)*((mark.getD 1 : ℕ) * (A.prod : ℝ) * (t : ℝ)^2) := by ring
      _ ≤ (17/361 : ℝ)*D := mul_le_mul_of_nonneg_left hD (by norm_num)
  · intro q hq hqz
    have hqA : q.Coprime A.prod := Nat.coprime_list_prod_right_iff.2 (by
      intro p hp
      obtain ⟨hsoft,hpz⟩ := hA p hp
      apply (Nat.coprime_primes hq hsoft.1).2
      intro he
      subst p
      linarith)
    have hqn : q.Coprime (next.getD 1) := by
      cases next with
      | none => simp
      | some p =>
        obtain ⟨hs,hp⟩ := hn p rfl
        apply (Nat.coprime_primes hq hs.1).2
        intro he
        subst p
        have hqt : (q : ℝ) < (t : ℝ) := by exact_mod_cast hp
        linarith
    rw [hq.dvd_mul, hq.dvd_mul]
    simp only [hq.coprime_iff_not_dvd.1 hqA, hq.coprime_iff_not_dvd.1 hqn, or_false]
    cases mark with
    | none => simp [hq.not_dvd_one]
    | some p =>
      obtain ⟨hp,_⟩ := hm p rfl
      simp [Nat.dvd_prime hp, hq.ne_one, eq_comm]
