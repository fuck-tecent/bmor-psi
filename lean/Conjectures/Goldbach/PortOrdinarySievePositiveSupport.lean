import Mathlib

-- Independent proof of the ported statement. Source of the statement:
-- https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/Section4/ArithmeticSieve.lean

theorem Conjectures.Goldbach.PortOrdinarySievePositiveSupport : (by
  classical
  exact
    ∀ (z y b : ℝ) (m : ℕ), 2 ≤ m → 1 ≤ z → z < y →
      (∀ q ∈ m.primeFactors, z < (q : ℝ)) →
      (m : ℝ) ≤ Real.exp b → Real.exp b < z*y^3 →
      let mid := m.primeFactors.filter (fun (q : ℕ) => z < (q : ℝ) ∧ (q : ℝ) ≤ y)
      let repeated := m.primeFactors.filter (fun (q : ℕ) => z < (q : ℝ) ∧ q^2 ∣ m)
      0 < (1 : ℝ) - (mid.card : ℝ)/2 - (repeated.card : ℝ) →
      Squarefree m ∧ m.primeFactors.card ≤ 3) := by
  intro z y b m hm hz hy hq hb he mid repeated hpos
  have hmid : mid.card ≤ 1 := by
    have : (mid.card : ℝ) < 2 := by linarith [Nat.cast_nonneg (α := ℝ) repeated.card]
    have : mid.card < 2 := by exact_mod_cast this
    omega
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hpf : p ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hd, by omega⟩
    have hp' : p ∈ repeated := Finset.mem_filter.mpr ⟨hpf, hq p hpf, by rwa [sq]⟩
    have hc : 1 ≤ repeated.card := Finset.card_pos.mpr ⟨p, hp'⟩
    have hc' : 1 ≤ (repeated.card : ℝ) := by exact_mod_cast hc
    linarith [Nat.cast_nonneg (α := ℝ) mid.card]
  · by_contra! hcard
    have hn : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    let p := m.primeFactors.min' hn
    have hp : p ∈ m.primeFactors := Finset.min'_mem _ _
    let S := m.primeFactors.erase p
    have hs : 3 ≤ S.card := by
      unfold S
      rw [Finset.card_erase_of_mem hp]
      omega
    have hl (q : ℕ) (hq' : q ∈ S) : y ≤ (q : ℝ) := by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq'
      by_contra! hlt
      have hpq : p ≤ q := Finset.min'_le _ _ hmem
      have hpy : (p : ℝ) ≤ y := (Nat.cast_le.mpr hpq).trans hlt.le
      exact hne (Finset.card_le_one.mp hmid q
        (Finset.mem_filter.mpr ⟨hmem, hq q hmem, hlt.le⟩) p
        (Finset.mem_filter.mpr ⟨hp, hq p hp, hpy⟩))
    have hm' : (∏ q ∈ m.primeFactors, (q : ℝ)) ≤ m := by
      simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd (by omega : 0 < m) (Nat.prod_primeFactors_dvd m))
    have hy0 : 0 ≤ y := by linarith
    apply (hb.trans_lt he).not_ge
    calc
      z * y^3 ≤ (p : ℝ) * (∏ q ∈ S, (q : ℝ)) := by
        apply mul_le_mul (hq p hp).le _ (by positivity) (by positivity)
        calc
          y^3 ≤ y^S.card := pow_le_pow_right₀ (by linarith) hs
          _ = ∏ _q ∈ S, y := by rw [Finset.prod_const]
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hy0) hl
      _ = ∏ q ∈ m.primeFactors, (q : ℝ) := Finset.mul_prod_erase m.primeFactors (fun q : ℕ => (q : ℝ)) hp
      _ ≤ m := hm'
