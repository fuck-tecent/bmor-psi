import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeMarkedOverlap : (by
  classical
  exact
    let R : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
    ∀ a b : ℕ, 0 < a → 0 < b → R (a*b*(a+b)) * (R (Nat.gcd a b))^2 = R a * R b * R (a+b)) := by
  intro R a b ha hb
  have hs : a+b ≠ 0 := by omega
  have hi : (a.primeFactors ∪ b.primeFactors) ∩ (a+b).primeFactors =
      a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨h, hp, ht, _⟩
      rcases h with ⟨_, u, _⟩ | ⟨_, v, _⟩
      · exact ⟨⟨hp,u,ha.ne'⟩,hp,by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub ht u,hb.ne'⟩
      · exact ⟨⟨hp,by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub ht v,ha.ne'⟩,hp,v,hb.ne'⟩
    · rintro ⟨⟨hp,u,h⟩,_,v,_⟩
      exact ⟨Or.inl ⟨hp,u,h⟩, hp,dvd_add u v,hs⟩
  dsimp only [R]
  rw [Nat.primeFactors_mul (mul_ne_zero ha.ne' hb.ne') hs,
    Nat.primeFactors_mul ha.ne' hb.ne', Nat.primeFactors_gcd ha.ne' hb.ne',
    sq, ← mul_assoc, ← hi, Finset.prod_union_inter, hi]
  rw [mul_right_comm, Finset.prod_union_inter]
