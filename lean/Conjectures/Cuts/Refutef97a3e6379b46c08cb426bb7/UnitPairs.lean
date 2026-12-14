import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.UnitPairsDefs

/-!
Counting units whose complements are units. The induction keeps the
denominators cleared in the telescoping product of 1 − 1/(p−1)².
-/

noncomputable section
namespace PreGcd
open Finset

theorem unitPairs_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    (unitPairs (m*n)).card = (unitPairs m).card * (unitPairs n).card := by
  let f := ZMod.chineseRemainder h
  have aux (r : ZMod (m*n)) : IsUnit r ↔ IsUnit (f r) := by
    exact ⟨fun hr => hr.map f, fun hr => by simpa using hr.map f.symm⟩
  rw [← card_product]
  apply card_equiv f.toEquiv
  intro i
  rw [mem_product, mem_unitPairs, mem_unitPairs, mem_unitPairs,
    aux, aux (1-i), map_sub, map_one, Prod.isUnit_iff, Prod.isUnit_iff]
  exact and_and_and_comm

theorem unitPairs_prime {p : ℕ} [Fact p.Prime] :
    (unitPairs p).card = p - 2 := by
  have he : unitPairs p = (univ : Finset (ZMod p)) \ {0,1} := by
    ext r
    rw [mem_unitPairs, isUnit_iff_ne_zero, isUnit_iff_ne_zero, sub_ne_zero]
    simp [ne_comm]
  rw [he, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_pair zero_ne_one]

private theorem unitPairs_one : (unitPairs 1).card = 1 := by
  have he : unitPairs 1 = univ := by
    exact eq_univ_of_forall fun r => mem_unitPairs.mpr
      ⟨(Subsingleton.elim (1 : ZMod 1) r) ▸ isUnit_one,
       (Subsingleton.elim (1 : ZMod 1) (1-r)) ▸ isUnit_one⟩
  rw [he, card_univ, ZMod.card]

private theorem unitPairs_prod (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ n+2)
    {m : ℕ} [NeZero m] (hm : (∏ p ∈ s, p) = m) :
    (n+2) * m.totient^2 ≤ 2*(n+1) * (unitPairs m).card * m := by
  induction n generalizing s m with
  | zero =>
    have hz : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      have := (hs p hp).2
      omega
    rw [hz, prod_empty] at hm
    subst m
    rw [unitPairs_one, Nat.totient_one]
    decide
  | succ n ih =>
    by_cases h : n+3 ∈ s
    · let t := s.erase (n+3)
      have ht : ∀ p ∈ t, p.Prime ∧ 3 ≤ p ∧ p ≤ n+2 := by
        intro p hp
        obtain ⟨hne, hmem⟩ := mem_erase.mp hp
        obtain ⟨hpr,hlo,hhi⟩ := hs p hmem
        exact ⟨hpr,hlo,by omega⟩
      let k := ∏ p ∈ t, p
      have hk : 0 < k := prod_pos fun p hp => (ht p hp).1.pos
      let : NeZero k := ⟨hk.ne'⟩
      have ih' := ih t ht (m := k) rfl
      have hpr := (hs _ h).1
      have hc : (n+3).Coprime k := Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes hpr (ht p hp).1).mpr (mem_erase.mp hp).1.symm
      have he : (n+3) * k = m := (mul_prod_erase s id h).trans hm
      clear hm
      subst m
      let : Fact (n+3).Prime := ⟨hpr⟩
      rw [unitPairs_mul hc, unitPairs_prime, Nat.totient_mul hc, Nat.totient_prime hpr,
        show n+3-1 = n+2 by omega, show n+3-2 = n+1 by omega]
      calc
        _ = ((n+3)*(n+2)) * ((n+2) * k.totient^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ih'
        _ = _ := by ring
    · have ih' := ih s (fun p hp => by
        obtain ⟨hpr,hlo,hhi⟩ := hs p hp
        have hne : p ≠ n+3 := by rintro rfl; exact h hp
        exact ⟨hpr,hlo,by omega⟩) hm
      apply le_of_mul_le_mul_left _ (show 0 < n+2 by omega)
      calc
        _ = (n+3) * ((n+2)*m.totient^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ih'
        _ ≤ _ := by
          ring_nf
          omega

theorem unitPairs_lower {W : ℕ} [NeZero W] (hW : Suitable W) :
    (W.totient:ℝ)^2 / W / 2 ≤ ((unitPairs W).card:ℝ) := by
  have h := unitPairs_prod W W.primeFactors (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, by have := hW.2.2 p hp; omega,
      (Nat.le_of_mem_primeFactors hp).trans (Nat.le_add_right _ _)⟩)
    (Nat.prod_primeFactors_of_squarefree hW.2.1)
  have hw : 0 < (W:ℝ) := by exact_mod_cast hW.1
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ hw]
  suffices W.totient ^ 2 ≤ (unitPairs W).card * 2 * W by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show 0 < W+2 by omega)
  exact h.trans (by ring_nf; omega)

end PreGcd
