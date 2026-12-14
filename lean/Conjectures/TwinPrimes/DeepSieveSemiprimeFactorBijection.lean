import Mathlib

namespace Conjectures.TwinPrimes.DeepSieveSemiprimeFactorBijectionAux

theorem pfl_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≤ q) :
    (p * q).primeFactorsList = [p, q] := by
  have hperm : List.Perm [p, q] (p * q).primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · simp
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact hq
  have hs : List.SortedLE [p, q] :=
    List.sortedLE_cons.mpr ⟨by simp [h], List.sortedLE_cons.mpr ⟨by simp, List.sortedLE_nil⟩⟩
  exact List.Perm.eq_of_sortedLE (Nat.primeFactorsList_sorted _) hs hperm.symm

theorem of_pfl {m p q : ℕ} (h : m.primeFactorsList = [p, q]) :
    p.Prime ∧ q.Prime ∧ p ≤ q ∧ m = p * q ∧ p = m.minFac := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [h]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [h]; simp)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at h
  have hm1 : m ≠ 1 := by
    rintro rfl
    simp at h
  have hpq : p ≤ q := by
    have hs := Nat.primeFactorsList_sorted m
    rw [h] at hs
    exact (List.sortedLE_cons.mp hs).1 q (by simp)
  have hprod : m = p * q := by
    have := Nat.prod_primeFactorsList hm0
    rw [h] at this
    simpa using this.symm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hmin : p = (k + 2).minFac := by
    rw [Nat.primeFactorsList_add_two] at h
    exact ((List.cons.inj h).1).symm
  exact ⟨hp, hq, hpq, hprod, hmin⟩

end Conjectures.TwinPrimes.DeepSieveSemiprimeFactorBijectionAux

open Conjectures.TwinPrimes.DeepSieveSemiprimeFactorBijectionAux in
theorem Conjectures.TwinPrimes.DeepSieveSemiprimeFactorBijection : (by
  classical
  exact
    ∀ X z : ℕ, 1≤X → 2≤z →
        let factors := fun (n : ℕ) (v : (ℕ × ℕ) × (ℕ × ℕ)) =>
          v.1.1.Prime ∧ v.1.2.Prime ∧ v.2.1.Prime ∧ v.2.2.Prime ∧
          z < v.1.1 ∧ v.1.1 ≤ v.1.2 ∧ z < v.2.1 ∧ v.2.1 ≤ v.2.2 ∧
          n=v.1.1*v.1.2 ∧ n+2=v.2.1*v.2.2
        ∀ n ∈ Finset.Ioc (X/2) X,
          ((z<n.minFac ∧ z<(n+2).minFac ∧ n.primeFactorsList.length=2 ∧
            (n+2).primeFactorsList.length=2) ↔ ∃! v, factors n v) ∧
          (∀ v, factors n v → v.1.1 ≠ v.2.1 ∧ v.1.1.Coprime v.2.1 ∧
            Int.ModEq (v.2.1 : ℤ) ((v.1.1 : ℤ)*(v.1.2 : ℤ)) (-2))) := by
  intro X z _hX hz
  dsimp only
  intro n _hn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hz1, hz2, hl1, hl2⟩
    obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp hl1
    obtain ⟨r, s, hrs⟩ := List.length_eq_two.mp hl2
    obtain ⟨hp, hq, hle1, hn1, hmin1⟩ := of_pfl hpq
    obtain ⟨hr, hs, hle2, hn2, hmin2⟩ := of_pfl hrs
    refine ⟨((p, q), (r, s)), ?_, ?_⟩
    · exact ⟨hp, hq, hr, hs, hmin1 ▸ hz1, hle1, hmin2 ▸ hz2, hle2, hn1, hn2⟩
    · rintro ⟨⟨p', q'⟩, ⟨r', s'⟩⟩ ⟨hp', hq', hr', hs', _, hle1', _, hle2', hn1', hn2'⟩
      have e1 : n.primeFactorsList = [p', q'] := by rw [hn1']; exact pfl_pq hp' hq' hle1'
      have e2 : (n + 2).primeFactorsList = [r', s'] := by rw [hn2']; exact pfl_pq hr' hs' hle2'
      rw [hpq] at e1
      rw [hrs] at e2
      simp only [List.cons.injEq, and_true] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl⟩ := e2
      rfl
  · rintro ⟨⟨⟨p, q⟩, ⟨r, s⟩⟩, ⟨hp, hq, hr, hs, hzp, hle1, hzr, hle2, hn1, hn2⟩, _⟩
    have e1 : n.primeFactorsList = [p, q] := by rw [hn1]; exact pfl_pq hp hq hle1
    have e2 : (n + 2).primeFactorsList = [r, s] := by rw [hn2]; exact pfl_pq hr hs hle2
    have m1 := (of_pfl e1).2.2.2.2
    have m2 := (of_pfl e2).2.2.2.2
    refine ⟨m1 ▸ hzp, m2 ▸ hzr, ?_, ?_⟩
    · rw [e1]; rfl
    · rw [e2]; rfl
  · rintro ⟨⟨p, q⟩, ⟨r, s⟩⟩ ⟨hp, hq, hr, hs, hzp, _, _, _, hn1, hn2⟩
    dsimp only at hp hq hr hs hzp hn1 hn2 ⊢
    have hne : p ≠ r := by
      rintro rfl
      have h1 : p ∣ n := ⟨q, hn1⟩
      have h2 : p ∣ n + 2 := ⟨s, hn2⟩
      have h3 : p ∣ 2 := (Nat.dvd_add_right h1).mp h2
      have h4 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h3
      omega
    refine ⟨hne, (Nat.coprime_primes hp hr).mpr hne, ?_⟩
    apply (Int.modEq_iff_dvd).mpr
    refine ⟨-(s : ℤ), ?_⟩
    have e1 : (n : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hn1
    have e2 : (n : ℤ) + 2 = (r : ℤ) * (s : ℤ) := by exact_mod_cast hn2
    linear_combination (-1 : ℤ) * e2 + e1
