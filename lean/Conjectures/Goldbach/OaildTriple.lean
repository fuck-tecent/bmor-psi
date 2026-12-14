import Mathlib

theorem Conjectures.Goldbach.OaildTriple : (by
  classical
  exact
    let Ω := fun m : ℕ => m.primeFactorsList.length
    ∀ m : ℕ, Iff (Ω m = 3) (∃! t : ℕ × ℕ × ℕ, t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ m = t.1*t.2.1*t.2.2)) := by
  intro Ω m
  have canonical (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
      (hab : a ≤ b) (hbc : b ≤ c) (hm : m = a*b*c) :
      [a,b,c] = m.primeFactorsList := by
    refine List.Perm.eq_of_sortedLE ?_ (Nat.primeFactorsList_sorted m) ?_
    swap
    · apply Nat.primeFactorsList_unique
      · simpa [mul_assoc] using hm.symm
      · simp [ha, hb, hc]
    · apply List.IsChain.sortedLE
      simp [List.isChain_cons_cons, hab, hbc]
  constructor
  · intro h
    obtain ⟨a,b,c,e⟩ := List.length_eq_three.mp (show m.primeFactorsList.length = 3 from h)
    have hn : m ≠ 0 := by
      intro hz
      simp [hz] at e
    have hp : ∀ p ∈ [a,b,c], Nat.Prime p := by
      rw [← e]
      exact fun _ hp => Nat.prime_of_mem_primeFactorsList hp
    have hs := Nat.isChain_primeFactorsList m
    rw [e] at hs
    simp only [List.isChain_cons_cons] at hs
    refine ⟨(a,b,c), ⟨hp a (by simp), hp b (by simp), hp c (by simp),
      hs.1, hs.2.1, ?_⟩, ?_⟩
    · have hm := Nat.prod_primeFactorsList hn
      rw [e] at hm
      simpa [mul_assoc] using hm.symm
    · rintro ⟨x,y,z⟩ ⟨hx,hy,hz,hxy,hyz,hm⟩
      have he := (canonical x y z hx hy hz hxy hyz hm).trans e
      simpa using he
  · rintro ⟨⟨a,b,c⟩, ⟨ha,hb,hc,hab,hbc,hm⟩, _⟩
    exact List.length_eq_three.mpr ⟨a,b,c,(canonical a b c ha hb hc hab hbc hm).symm⟩
