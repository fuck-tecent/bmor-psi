import Mathlib

private lemma eval_zero_polyOf (n : ℕ) (hn : 2 ≤ n) (c : Fin n → ZMod 2) :
    (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval 0 =
      c ⟨0, by omega⟩ := by
  rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), zero_add]
  change (Polynomial.evalRingHom (0 : ZMod 2)) (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = _
  rw [map_sum]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro i _ hi
    have hne : (i : ℕ) ≠ 0 := by
      intro h0
      exact hi (Fin.ext h0)
    simp [zero_pow hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma eval_one_polyOf (n : ℕ) (c : Fin n → ZMod 2) :
    (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval 1 =
      1 + ∑ i : Fin n, c i := by
  rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
  change 1 + (Polynomial.evalRingHom (1 : ZMod 2)) (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = _
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma sum_fin_split (n : ℕ) (hn : 2 ≤ n) (c : Fin n → ZMod 2) :
    ∑ i : Fin n, c i =
      c ⟨0, by omega⟩ + c ⟨1, by omega⟩ +
      ∑ j : Fin (n - 2), c ⟨j.1 + 2, by omega⟩ := by
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0]
  have h1 : (⟨1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ h1, ← add_assoc]
  congr 1
  symm
  refine Finset.sum_bij (fun (j : Fin (n - 2)) _ => (⟨j.1 + 2, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro j _
    simp [Fin.ext_iff]
  · intro j1 _ j2 _ h
    exact Fin.ext (by simpa [Fin.ext_iff] using h)
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    have hi1 : i.1 ≠ 1 := fun h => hi.1 (Fin.ext h)
    have hi0 : i.1 ≠ 0 := fun h => hi.2 (Fin.ext h)
    exact ⟨⟨i.1 - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro j _
    rfl

theorem Conjectures.TwinPrimes.F2TwoPointFiberEquidistribution : (∀ (n : ℕ), 2 ≤ n → ∀ (u v : ZMod 2),
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  (∑ c : Fin n → ZMod 2,
      if (polyOf c).eval 0 = u ∧ (polyOf c).eval 1 = v then (1 : ℤ) else 0)
    = 2 ^ (n - 2)) := by
  intro n hn u v polyOf
  have hsum :
      (∑ c : Fin n → ZMod 2,
        if (polyOf c).eval 0 = u ∧ (polyOf c).eval 1 = v then (1 : ℤ) else 0) =
      (((Finset.univ : Finset (Fin n → ZMod 2)).filter
        (fun c => (polyOf c).eval 0 = u ∧ (polyOf c).eval 1 = v)).card : ℤ) := by
    rw [Finset.sum_boole]
  rw [hsum]
  have hcard :
      ((Finset.univ : Finset (Fin n → ZMod 2)).filter
        (fun c => (polyOf c).eval 0 = u ∧ (polyOf c).eval 1 = v)).card =
      (Finset.univ : Finset (Fin (n - 2) → ZMod 2)).card := by
    symm
    let lift : (Fin (n - 2) → ZMod 2) → (Fin n → ZMod 2) := fun g i =>
      if h0 : i.1 = 0 then u
      else if h1 : i.1 = 1 then v - 1 - u - ∑ j : Fin (n - 2), g j
      else g ⟨i.1 - 2, by omega⟩
    refine Finset.card_bij (fun g _ => lift g) ?_ ?_ ?_
    · intro g _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hz : (polyOf (lift g)).eval 0 = u := by
        dsimp only [polyOf]
        rw [eval_zero_polyOf n hn]
        simp [lift]
      have ho : (polyOf (lift g)).eval 1 = v := by
        dsimp only [polyOf]
        rw [eval_one_polyOf n, sum_fin_split n hn]
        have htail : ∑ j : Fin (n - 2), lift g ⟨j.1 + 2, by omega⟩ = ∑ j : Fin (n - 2), g j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [lift]
          have hne1 : j.1 + 2 ≠ 1 := by omega
          simp [hne1]
        rw [htail]
        simp only [lift, dite_true, show (1 : ℕ) ≠ 0 by decide, dite_false]
        ring
      exact ⟨hz, ho⟩
    · intro g1 _ g2 _ h
      funext j
      have hj := congrFun h ⟨j.1 + 2, by omega⟩
      dsimp only [lift] at hj
      have hne1 : j.1 + 2 ≠ 1 := by omega
      simpa [hne1] using hj
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨hc0, hc1⟩ := hc
      dsimp only [polyOf] at hc0 hc1
      rw [eval_zero_polyOf n hn] at hc0
      rw [eval_one_polyOf n, sum_fin_split n hn] at hc1
      refine ⟨fun j => c ⟨j.1 + 2, by omega⟩, Finset.mem_univ _, ?_⟩
      funext i
      dsimp only [lift]
      by_cases h0 : i.1 = 0
      · simp only [h0, dite_true]
        have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi, hc0]
      · simp only [h0, dite_false]
        by_cases h1 : i.1 = 1
        · simp only [h1, dite_true]
          have hi : i = ⟨1, by omega⟩ := Fin.ext h1
          rw [hi]
          rw [hc0] at hc1
          linear_combination -hc1
        · simp only [h1, dite_false]
          have hi : (⟨i.1 - 2 + 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [hi]
  rw [hcard, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rfl
