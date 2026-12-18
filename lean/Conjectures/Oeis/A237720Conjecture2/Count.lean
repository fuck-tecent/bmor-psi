import Mathlib
namespace Fish237

def ways (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc 1 ((n + 1) / 2),
    if p.Prime ∧ (Nat.sqrt (n - p)).Prime then 1 else 0

lemma low : ∀ i : Fin 121, ways i.val = 1 ↔
    i.val = 6 ∨ i.val = 23 ∨ i.val = 24 ∨ (111 ≤ i.val ∧ i.val ≤ 120) := by
  decide +kernel

lemma two {n p q : ℕ} (hne : p ≠ q) (hp : p.Prime) (hp' : (Nat.sqrt (n-p)).Prime)
    (hpn : 2*p ≤ n+1) (hq : q.Prime) (hq' : (Nat.sqrt (n-q)).Prime)
    (hqn : 2*q ≤ n+1) : 2 ≤ ways n := by
  let f := fun p : ℕ => if p.Prime ∧ (Nat.sqrt (n - p)).Prime then 1 else 0
  have incl : ({p,q} : Finset ℕ) ⊆ Finset.Icc 1 ((n + 1) / 2) := by
    have := hp.two_le
    have := hq.two_le
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    omega
  have card : ∑ i ∈ ({p,q} : Finset ℕ), f i = 2 := by
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
    simp [f, hp,hp',hq,hq']
  exact card ▸ (show (∑ i ∈ ({p,q} : Finset ℕ), f i) ≤ ways n from
    Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _))

end Fish237
