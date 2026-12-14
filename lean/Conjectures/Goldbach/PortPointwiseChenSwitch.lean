import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.PortPointwiseChenSwitch : (by
  classical
  exact
    ∀ (m : ℕ) (z y : ℝ), 0 < m → 1 ≤ y →
      (∀ q ∈ m.primeFactors, z < (q : ℝ)) → (m : ℝ) < y ^ 3 →
      let medium := m.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ y)
      let large := m.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ y)
      let coeff : ℝ := 1 -
        ((medium.card : ℝ) + ((medium.filter (fun q => q*q ∣ m)).card : ℝ)) / 2 -
        ((large.filter (fun q => q*q ∣ m)).card : ℝ)
      let triple := ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
        z < (q : ℝ) ∧ (q : ℝ) ≤ y ∧ y < (r : ℝ) ∧ y < (s : ℝ) ∧ r ≠ s ∧ m = q*r*s
      coeff ≤ (if Squarefree m ∧ m.primeFactors.card ≤ 2 then (1 : ℝ) else 0) +
        (if triple then (1/2 : ℝ) else 0)) := by
  classical
  intro m z y hm hy hz hsize medium large coeff triple
  let M := (medium.filter (fun q => q*q ∣ m)).card
  let L := (large.filter (fun q => q*q ∣ m)).card
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hc : coeff = 1 - ((medium.card : ℝ) + M) / 2 - L := rfl
  have hpos₁ : (0 : ℝ) ≤ (if Squarefree m ∧ m.primeFactors.card ≤ 2 then (1 : ℝ) else 0) := by
    split <;> norm_num
  have hpos₂ : (0 : ℝ) ≤ (if triple then (1/2 : ℝ) else 0) := by
    split <;> norm_num
  by_cases hpos : 0 < coeff
  case neg => exact (le_of_not_gt hpos).trans (add_nonneg hpos₁ hpos₂)
  have hsmall : medium.card + M + 2 * L < 2 := by
    have hr : (medium.card : ℝ) + M + 2 * L < 2 := by linarith only [hpos, hc]
    exact_mod_cast hr
  have hsq : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hpm : p ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hd, hm.ne'⟩
    by_cases hpy : (p : ℝ) ≤ y
    · have hmp : p ∈ medium := Finset.mem_filter.mpr ⟨hpm, hpy⟩
      have h₁ : 0 < medium.card := Finset.card_pos.mpr ⟨p, hmp⟩
      have h₂ : 0 < M := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hmp, hd⟩⟩
      omega
    · have hlp : p ∈ large := Finset.mem_filter.mpr ⟨hpm, hpy⟩
      have h₁ : 0 < L := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hlp, hd⟩⟩
      omega
  by_cases hgood : m.primeFactors.card ≤ 2
  · rw [ite_eq_left ⟨hsq, hgood⟩]
    have hmed : (0 : ℝ) ≤ medium.card := Nat.cast_nonneg _
    linarith only [hc, hmed, hM, hL, hpos₂]
  have largeInfo (p : ℕ) (hp : p ∈ large) : p ∈ m.primeFactors ∧ y < (p : ℝ) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hp
    exact ⟨h₁, lt_of_not_ge h₂⟩
  have hlarge : large.card ≤ 2 := by
    apply le_of_not_gt
    intro hthree
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp hthree
    obtain ⟨hp', hyp⟩ := largeInfo p hp
    obtain ⟨hq', hyq⟩ := largeInfo q hq
    obtain ⟨hr', hyr⟩ := largeInfo r hr
    have hsub : ({p, q, r} : Finset ℕ) ⊆ m.primeFactors := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hp', hq', hr'⟩
    have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun k => k) hsub).trans
      (Nat.prod_primeFactors_dvd m)
    simp only [Finset.prod_insert (by simp [hpq, hpr] : p ∉ ({q, r} : Finset ℕ)),
      Finset.prod_insert (by simp [hqr] : q ∉ ({r} : Finset ℕ)), Finset.prod_singleton] at hd
    have hy₀ := zero_le_one.trans hy
    have hle : y ^ 3 ≤ (m : ℝ) := by
      calc
        y ^ 3 = y * (y * y) := by ring
        _ ≤ (p : ℝ) * ((q : ℝ) * (r : ℝ)) :=
          mul_le_mul hyp.le (mul_le_mul hyq.le hyr.le hy₀ (by positivity))
            (mul_nonneg hy₀ hy₀) (by positivity)
        _ ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm hd
    exact (not_lt_of_ge hle) hsize
  have hcard : medium.card + large.card = m.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun q : ℕ => (q : ℝ) ≤ y)
  have hmed : medium.card = 1 := by omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hmed
  obtain ⟨r, s, hrs, hpair⟩ := Finset.card_eq_two.mp (show large.card = 2 by omega)
  have hq' : q ∈ medium := by simp [hq]
  obtain ⟨hqm, hqy⟩ := Finset.mem_filter.mp hq'
  obtain ⟨hrm, hyr⟩ := largeInfo r (by simp [hpair])
  obtain ⟨hsm, hys⟩ := largeInfo s (by simp [hpair])
  have ht : triple := by
    refine ⟨q, r, s, Nat.prime_of_mem_primeFactors hqm, Nat.prime_of_mem_primeFactors hrm,
      Nat.prime_of_mem_primeFactors hsm, hz q hqm, hqy, hyr, hys, hrs, ?_⟩
    have hprod : (∏ p ∈ medium, p) * (∏ p ∈ large, p) = m :=
      (Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p : ℕ => (p : ℝ) ≤ y)
        (fun p => p)).trans (Nat.prod_primeFactors_of_squarefree hsq)
    simpa [hq, hpair, hrs, Nat.mul_assoc] using hprod.symm
  rw [ite_eq_left ht]
  rw [hmed, Nat.cast_one] at hc
  linarith only [hc, hM, hL, hpos₁]
