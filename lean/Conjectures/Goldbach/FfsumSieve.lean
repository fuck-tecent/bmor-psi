import Mathlib

theorem Conjectures.Goldbach.FfsumSieve : (by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (ZMod 3)) => P.Monic ∧ P.natDegree = j
    let R := fun (n : ℕ) (H : Polynomial (ZMod 3)) =>
      {Q | M (n-1) Q ∧ Irreducible Q ∧ Irreducible (H-Q)}
    let D := fun (j : ℕ) => {P | ∃ i ≤ j / 2, M i P ∧ Irreducible P}
    let B := fun (n : ℕ) (H Q : Polynomial (ZMod 3)) =>
      {P | (P ∈ D (n-1) ∧ P ∣ Q) ∨ (P ∈ D n ∧ P ∣ H-Q)}
    ∀ n : ℕ, 3 ≤ n → ∀ H, M n H →
    R n H = {Q | M (n-1) Q ∧ B n H Q = ∅}) := by
  classical
  intro M R D B n hn H hH
  have sieve (j : ℕ) (p : Polynomial (ZMod 3)) (hj : 0 < j) (hp : M j p) :
      Irreducible p ↔ ∀ q ∈ D j, ¬ q ∣ p := by
    obtain ⟨hm, hd⟩ := hp
    constructor
    · rintro hi q ⟨i, hi', ⟨hq, hdeg⟩, hqi⟩ hdiv
      have hle := hm.natDegree_le_of_dvd hq.ne_zero (hqi.dvd_symm hi hdiv)
      omega
    · intro h
      apply hm.irreducible_iff_natDegree'.mpr
      refine ⟨fun he => ?_, ?_⟩
      · rw [he, Polynomial.natDegree_one] at hd
        omega
      intro a b ha hb hab hsmall
      obtain ⟨hbpos, hble⟩ := Finset.mem_Ioc.mp hsmall
      obtain ⟨q, hq, hi, hdiv⟩ := Polynomial.exists_monic_irreducible_factor b
        (fun hu => hbpos.ne' (Polynomial.natDegree_eq_zero_of_isUnit hu))
      have hle := hq.natDegree_le_of_dvd hb.ne_zero hdiv
      exact h q ⟨q.natDegree, by omega, ⟨hq, rfl⟩, hi⟩
        (hdiv.trans (hab ▸ dvd_mul_left b a))
  ext Q
  change (M (n-1) Q ∧ Irreducible Q ∧ Irreducible (H-Q)) ↔
    M (n-1) Q ∧ B n H Q = ∅
  apply and_congr_right
  intro hQ
  have hlt : Q.natDegree < H.natDegree := by rw [hQ.2, hH.2]; omega
  have hc : M n (H-Q) := by
    refine ⟨hH.1.sub_of_left ?_, (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans hH.2⟩
    rw [Polynomial.degree_eq_natDegree hQ.1.ne_zero, Polynomial.degree_eq_natDegree hH.1.ne_zero]
    exact_mod_cast hlt
  rw [sieve _ _ (by omega) hQ, sieve _ _ (by omega) hc, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro ⟨h₁, h₂⟩ q (⟨hq, hd⟩ | ⟨hq, hd⟩)
    · exact h₁ q hq hd
    · exact h₂ q hq hd
  · intro h
    exact ⟨fun q hq hd => h q (.inl ⟨hq, hd⟩), fun q hq hd => h q (.inr ⟨hq, hd⟩)⟩
