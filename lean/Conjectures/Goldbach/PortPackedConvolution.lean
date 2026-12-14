import Mathlib

-- Independent proof of the packed_product_coefficient statement from WestriverOfJLU,
-- goldbach-1745928, Goldbach1745928/PackedConvolution.lean, commit
-- 70e18424dccaf9bf10046fb1056d89d5220acc25.
open Polynomial

private theorem pack_eval {n : ℕ} (a : Fin n → ℕ) (b : ℕ) :
    Nat.ofDigits b (List.ofFn a) = eval b (ofFn n a) := by
  rw [Nat.ofDigits_eq_sum_mapIdx, ofFn_eq_sum_monomial, eval_finsetSum]
  have h : (List.ofFn a).mapIdx (fun i x => x * b ^ i) =
      List.ofFn (fun i : Fin n => a i * b ^ (i : ℕ)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [h, List.sum_ofFn]
  simp [eval_monomial]

private theorem pack_sum {n : ℕ} (a : Fin n → ℕ) :
    eval 1 (ofFn n a) = ∑ i, a i := by
  rw [← pack_eval, Nat.ofDigits_one, List.sum_ofFn]

theorem Conjectures.Goldbach.PortPackedConvolution : (by
  classical
  exact
    ∀ (n m base : ℕ), 0 < n → 0 < m →
      ∀ (a : Fin n → ℕ) (b : Fin m → ℕ),
        (∑ k : Fin n, a k) * (∑ k : Fin m, b k) < base →
        ∀ i : ℕ, i < n+m →
          (Nat.ofDigits base (List.ofFn a) * Nat.ofDigits base (List.ofFn b)) / base^i % base =
            (Polynomial.ofFn n a * Polynomial.ofFn m b).coeff i) := by
  intro n m base hn hm a b h i hi
  let p := ofFn n a * ofFn m b
  have hd : p.natDegree < n+m :=
    lt_of_le_of_lt (natDegree_mul_le) (Nat.add_lt_add (ofFn_natDegree_lt hn a) (ofFn_natDegree_lt hm b))
  let c := toFn (n+m) p
  have hc : ofFn (n+m) c = p := ofFn_comp_toFn_eq_id_of_natDegree_lt hd
  have hsum : (∑ j, c j) < base := by
    rw [← pack_sum, hc]
    simpa only [p, eval_mul, pack_sum] using h
  have hlt (j : Fin (n+m)) : c j < base :=
    lt_of_le_of_lt (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hsum
  have hmem : ∀ x ∈ List.ofFn c, x < base := List.forall_mem_ofFn_iff.mpr hlt
  have he : Nat.ofDigits base (List.ofFn a) * Nat.ofDigits base (List.ofFn b) =
      Nat.ofDigits base (List.ofFn c) := by
    rw [pack_eval, pack_eval, pack_eval, hc, ← eval_mul]
  rw [he, Nat.ofDigits_div_pow_eq_ofDigits_drop i (Nat.zero_lt_of_lt h) _ hmem,
    Nat.ofDigits_mod_eq_head!, List.drop_eq_getElem_cons (by simpa using hi : i < (List.ofFn c).length)]
  change (List.ofFn c)[i]'(by simpa using hi) % base = p.coeff i
  rw [List.getElem_ofFn, Nat.mod_eq_of_lt (hlt _)]
  rfl
