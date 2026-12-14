import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Core

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Local.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27

private lemma baseLocal (a c C : ℤ) (hw : Even (a^2 + 7*c^2 + C)) (p : ℕ) (hp : p.Prime) :
    ∃ x z : ZMod p, x^2 + 7*z^2 ≠ 0 ∧
      ((a:ZMod p)-x)^2 + 7*((c:ZMod p)-z)^2 + C ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h2 : (2 : ZMod p) = 0
  · have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have he : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le
    subst p
    refine ⟨1,0,by simp,?_⟩
    have hh := ZMod.intCast_eq_zero_iff_even.mpr hw
    push_cast at hh
    intro h
    apply (one_ne_zero : (1:ZMod 2) ≠ 0)
    linear_combination h - hh + (a:ZMod 2)*h2
  by_contra! h
  have hu := h 1 0 (by simp)
  have hv := h (-1) 0 (by simp)
  have h4 := h 2 0 (by simpa using pow_ne_zero 2 h2)
  have h6 : (6:ZMod p) = 0 := by linear_combination 2*h4 - 3*hu + hv
  have h8 : (8:ZMod p) ≠ 0 := by convert pow_ne_zero 3 h2 using 1 <;> norm_num
  have hpos := h 1 1 (by convert h8 using 1 <;> ring)
  have hneg := h 1 (-1) (by convert h8 using 1 <;> ring)
  apply h2
  linear_combination hpos + hneg - 2*hu - 2*h6

private lemma oneAxisCRT (M : ℕ) (hM : M ≠ 0) (f : ∀ p : ℕ, ZMod p) :
    ∃ x : ℤ, ∀ p : ℕ, p.Prime → p ∣ M → (x : ZMod p) = f p := by
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset (fun p => (f p).val) id M.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ ha _ hb h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr h)
  refine ⟨x, fun p hp hd => ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Int.cast_natCast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (hx p (Nat.mem_primeFactors.mpr ⟨hp,hd,hM⟩))).trans (ZMod.natCast_zmod_val _)

theorem baseCRT (a c C : ℤ) (hw : Even (a^2 + 7*c^2 + C)) (M : ℕ) (hM : M ≠ 0) :
    ∃ x z : ℤ, M.Coprime (x^2+7*z^2).natAbs ∧ M.Coprime ((a-x)^2+7*(c-z)^2+C).natAbs := by
  classical
  have hloc (p : ℕ) : ∃ x z : ZMod p, p.Prime → x^2 + 7*z^2 ≠ 0 ∧
      ((a:ZMod p)-x)^2 + 7*((c:ZMod p)-z)^2 + C ≠ 0 := by
    by_cases hp : p.Prime
    · obtain ⟨x,z,h⟩ := baseLocal a c C hw p hp
      exact ⟨x,z,fun _ => h⟩
    · exact ⟨0,0,fun h => (hp h).elim⟩
  choose u v huv using hloc
  obtain ⟨x,hx⟩ := oneAxisCRT M hM u
  obtain ⟨z,hz⟩ := oneAxisCRT M hM v
  refine ⟨x,z,Nat.coprime_of_dvd ?_,Nat.coprime_of_dvd ?_⟩
  · intro p hp hd he
    have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr he))
    exact (huv p hp).1 (by simpa [hx p hp hd, hz p hp hd] using he')
  · intro p hp hd he
    have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr he))
    exact (huv p hp).2 (by simpa [hx p hp hd, hz p hp hd] using he')

end Q27
