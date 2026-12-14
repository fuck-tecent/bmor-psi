import Mathlib

theorem Conjectures.Goldbach.FctDivisor : (by
  classical
  exact
    ∀ n : ℕ, 7 ≤ n → ∃ k : ℕ, k ∣ n ∧ 7 ≤ k ∧ (∀ d : ℕ, d ∣ n → 7 ≤ d → k ≤ d) ∧ ((7 ≤ k ∧ Nat.Prime k) ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 15 ∨ k = 25)) := by
  intro n hn
  have ex : ∃ k : ℕ, k ∣ n ∧ 7 ≤ k := ⟨n, dvd_refl n, hn⟩
  let k := Nat.find ex
  have hk : k ∣ n ∧ 7 ≤ k := Nat.find_spec ex
  have hm : ∀ d : ℕ, d ∣ n → 7 ≤ d → k ≤ d :=
    fun _ hd hd7 => Nat.find_min' ex ⟨hd, hd7⟩
  refine ⟨k, hk.1, hk.2, hm, ?_⟩
  by_cases hp : Nat.Prime k
  · exact Or.inl ⟨hk.2, hp⟩
  right
  obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ k from le_trans (by decide : 2 ≤ 7) hk.2)).mp hp
  have ha7 : a < 7 := lt_of_not_ge fun h =>
    ha.not_ge (hm a (dvd_trans ⟨b, he.symm⟩ hk.1) h)
  have hb7 : b < 7 := lt_of_not_ge fun h =>
    hb.not_ge (hm b (dvd_trans ⟨a, he.symm.trans (Nat.mul_comm a b)⟩ hk.1) h)
  have check : ∀ x y : Fin 7, 7 ≤ x.val * y.val →
      (8 ∣ x.val * y.val → x.val * y.val ≤ 8) →
      (9 ∣ x.val * y.val → x.val * y.val ≤ 9) →
      (10 ∣ x.val * y.val → x.val * y.val ≤ 10) →
      x.val * y.val = 8 ∨ x.val * y.val = 9 ∨ x.val * y.val = 10 ∨
        x.val * y.val = 12 ∨ x.val * y.val = 15 ∨ x.val * y.val = 25 := by decide
  have h := check ⟨a,ha7⟩ ⟨b,hb7⟩
  simp only [he] at h
  exact h hk.2 (fun hd => hm 8 (dvd_trans hd hk.1) (by decide))
    (fun hd => hm 9 (dvd_trans hd hk.1) (by decide))
    (fun hd => hm 10 (dvd_trans hd hk.1) (by decide))
