import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic

theorem fgkmt_crt
  (x y : ℕ) (a : ℕ → ℕ) :
  2 ≤ x → 1 ≤ y →
  (∀ t ∈ Finset.Icc 1 y,
    ∃ p ∈ (Finset.Icc 2 x).filter (fun p : ℕ => p.Prime),
      t % p = (a p) % p) →
  ∃ m ∈ Finset.Icc (x + 1)
      (x + (∏ p ∈ (Finset.Icc 2 x).filter (fun p : ℕ => p.Prime), p)),
    ∀ t ∈ Finset.Icc 1 y, ¬(m + t).Prime := by
  classical
  intro _ _ hcover
  let P := (Finset.Icc 2 x).filter Nat.Prime
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  have hcop : (↑P : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  let r := fun p : ℕ => p - (x + 1 + a p) % p
  let b := Nat.chineseRemainderOfFinset r id P (fun p hp => (hprime p hp).ne_zero) hcop
  have hsmall : b.val < ∏ p ∈ P, p := Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
  refine ⟨x + 1 + b.val, Finset.mem_Icc.mpr ⟨by omega, by change x + 1 + b.val ≤ x + ∏ p ∈ P, p; omega⟩, ?_⟩
  intro t ht hmt
  obtain ⟨p, hp, hta⟩ := hcover t ht
  have hpp := hprime p hp
  have hpx := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hb : b.val ≡ r p [MOD p] := b.property p hp
  have hta' : t ≡ a p [MOD p] := hta
  have hcon := (hb.add ((Nat.ModEq.refl (x + 1)).add hta'))
  have hzero : (r p + (x + 1 + a p)) % p = 0 := by
    change (p - (x + 1 + a p) % p + (x + 1 + a p)) % p = 0
    rw [← Nat.add_mod_mod (p - (x + 1 + a p) % p) (x + 1 + a p) p,
      Nat.sub_add_cancel (Nat.mod_lt _ hpp.pos).le, Nat.mod_self]
  have hdiv : p ∣ x + 1 + b.val + t := by
    apply Nat.dvd_of_mod_eq_zero
    rw [show x + 1 + b.val + t = b.val + (x + 1 + t) by omega]
    exact Eq.trans hcon hzero
  rcases (Nat.dvd_prime hmt).mp hdiv with h | h
  · exact hpp.ne_one h
  · omega
