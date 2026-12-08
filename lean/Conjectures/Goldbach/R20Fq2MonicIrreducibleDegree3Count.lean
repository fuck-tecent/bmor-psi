import Mathlib

open Polynomial

private noncomputable def r20Poly (n : ℕ) (c : Fin n → ZMod 2) : Polynomial (ZMod 2) :=
  (∑ i : Fin n, C (c i) * X ^ (i : ℕ)) + X ^ n

private theorem r20Poly_spec {n : ℕ} (hn : 0 < n) (c : Fin n → ZMod 2) :
    (r20Poly n c).Monic ∧ (r20Poly n c).natDegree = n := by
  have h : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree ≤ n - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := i.isLt; omega)
  have hlt : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree < n := by omega
  constructor
  · rw [r20Poly, add_comm]
    exact monic_X_pow_add (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hlt))
  · unfold r20Poly
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow]
    simpa using hlt

private theorem r20Bit (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

private theorem r20NoLinear {p : Polynomial (ZMod 2)} (hm : p.Monic)
    (hd : p.natDegree = 1) : p.eval 0 = 0 ∨ p.eval 1 = 0 := by
  have hp := hm.as_sum
  rw [hd, Finset.sum_range_one, pow_zero, mul_one, pow_one] at hp
  rcases r20Bit (p.coeff 0) with h | h <;> rw [h] at hp
  · exact Or.inl (by rw [hp]; simp)
  · exact Or.inr (by rw [hp]; simp only [eval_add, eval_X, eval_C]; decide)

private theorem r20NoRoot {p : Polynomial (ZMod 2)} (hp : Irreducible p)
    (hd : p.natDegree ≠ 1) (a : ZMod 2) : p.eval a ≠ 0 := by
  intro h
  exact hd (natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root hp h))

theorem Conjectures.Goldbach.R20Fq2MonicIrreducibleDegree3Count : (by
    classical
    exact (Finset.univ.filter (fun c : Fin 3 → ZMod 2 =>
      let P := (∑ i : Fin 3, Polynomial.C (c i) *
        (Polynomial.X : Polynomial (ZMod 2)) ^ (i : ℕ)) +
      (Polynomial.X : Polynomial (ZMod 2)) ^ 3
      Irreducible P)).card = 2) := by
  classical
  change (Finset.univ.filter (fun c : Fin 3 → ZMod 2 => Irreducible (r20Poly 3 c))).card = 2
  have h (c : Fin 3 → ZMod 2) : Irreducible (r20Poly 3 c) ↔
      c 0 ≠ 0 ∧ c 0 + c 1 + c 2 + 1 ≠ 0 := by
    obtain ⟨hm, hd⟩ := r20Poly_spec (by decide : 0 < 3) c
    have h₀ : (r20Poly 3 c).eval 0 = c 0 := by
      simp [r20Poly, Fin.sum_univ_succ, Fin.succ]
    have h₁ : (r20Poly 3 c).eval 1 = c 0 + c 1 + c 2 + 1 := by
      simp [r20Poly, Fin.sum_univ_succ, Fin.succ, add_assoc]
    rw [← h₁, ← h₀]
    constructor
    · intro hi
      exact ⟨r20NoRoot hi (by omega) 0, r20NoRoot hi (by omega) 1⟩
    · rintro ⟨hz, ho⟩
      refine hm.irreducible_iff_natDegree.mpr ⟨?_, ?_⟩
      · intro he
        simp [he] at hd
      · intro f g hf hg he
        have hs := hf.natDegree_mul hg
        rw [he, hd] at hs
        by_contra! hne
        have aux (q : Polynomial (ZMod 2)) (hq : q.Monic) (hq' : q.natDegree = 1)
            (hq'' : q ∣ r20Poly 3 c) : False := by
          obtain ⟨t, ht⟩ := hq''
          rcases r20NoLinear hq hq' with hqz | hqo
          · exact hz (by rw [ht, eval_mul, hqz, zero_mul])
          · exact ho (by rw [ht, eval_mul, hqo, zero_mul])
        by_cases hf' : f.natDegree = 1
        · exact aux f hf hf' ⟨g, he.symm⟩
        · exact aux g hg (by omega) ⟨f, by rw [mul_comm, he]⟩
  have count : (Finset.univ.filter (fun c : Fin 3 → ZMod 2 =>
      c 0 ≠ 0 ∧ c 0 + c 1 + c 2 + 1 ≠ 0)).card = 2 := by decide
  rw [Finset.filter_congr (fun c _ => h c)]
  convert count
