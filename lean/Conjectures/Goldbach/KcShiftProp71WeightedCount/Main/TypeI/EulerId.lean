import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs

/-!
# `V_a E_z = S_a(N)` (end of Step 5 of Proposition I.8.3, at the shift)

`EzM z M` is the constant `E` of Lemma I.8.4 (the same formula as `Ez` of KTc2's Lem84),
`VaZ z N a = ∏_(p ≤ z, p ∤ a N) (1 - 1/(p - 1))` (the definition agreed with KTc and KTc2).
If every prime factor of `a N` is at most `z`, `N` is even and `(a, N) = 1`, then
`V_a E_z = S_a(N)`, because `(1 - 1/(p-1)) (1 - 1/p)⁻¹ = 1 - 1/(p-1)^2`.
-/

namespace KcShiftP71.TypeI

open Finset

open Classical in
/-- The constant `E` of Lemma I.8.4. -/
noncomputable def EzM (z : ℝ) (M : ℕ) : ℝ :=
  ∏' p : ℕ, if p.Prime then (if (p : ℝ) ≤ z ∨ p ∣ M then (1 - 1 / (p : ℝ))⁻¹
    else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1

open Classical in
/-- `V_a = ∏_(p ≤ z, p ∤ a N) (1 - 1/(p-1))`. -/
noncomputable def VaZ (z : ℝ) (N : ℤ) (a : ℕ) : ℝ :=
  ∏ p ∈ (Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ ¬ p ∣ a * N.natAbs),
    (1 - 1 / ((p : ℝ) - 1))

/-- The factor of the twin prime constant. -/
noncomputable def hfac (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

theorem hfac_pos (p : ℕ) : 0 < hfac p := by
  unfold hfac
  split_ifs with h
  · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num) h1
    linarith
  · norm_num

theorem multipliable_hfac : Multipliable hfac := by
  have he : hfac = fun p : ℕ => 1 + (if p.Prime ∧ 2 < p then -(1 / ((p : ℝ) - 1) ^ 2) else 0) := by
    funext p
    unfold hfac
    split_ifs <;> ring
  rw [he]
  apply Real.multipliable_one_add_of_summable
  apply Summable.of_norm_bounded (g := fun n : ℕ => 4 * (1 / (n : ℝ) ^ 2))
  · exact (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 4
  · intro p
    split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      have h1 : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hq : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc 1 / ((p : ℝ) - 1) ^ 2 = 4 / (4 * ((p : ℝ) - 1) ^ 2) := by field_simp
        _ ≤ 4 / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
        _ = 4 * (1 / (p : ℝ) ^ 2) := by ring
    · simp

/-- `V_a E_z = S_a(N)`. -/
theorem VaZ_mul_EzM (z : ℝ) (hz : 2 ≤ z) (N : ℤ) (hN : N ≠ 0) (hNe : Even N) (a : ℕ)
    (ha : a ≠ 0) (hcop : Nat.Coprime a N.natAbs)
    (hsmall : ∀ p ∈ (a * N.natAbs).primeFactors, (p : ℝ) ≤ z) :
    VaZ z N a * EzM z N.natAbs = Sa N a := by
  classical
  set M := N.natAbs with hM
  have hM0 : M ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have h2M : 2 ∣ M := by
    have := (even_iff_two_dvd.mp hNe)
    exact Int.natAbs_dvd_natAbs.mpr this
  set S := (Icc 1 (Nat.floor z)).filter (fun p => p.Prime) with hS
  -- the factor of `E`
  set f : ℕ → ℝ := fun p => if p.Prime then (if (p : ℝ) ≤ z ∨ p ∣ M then (1 - 1 / (p : ℝ))⁻¹
    else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1 with hf
  have hmemS : ∀ p, p ∈ S ↔ p.Prime ∧ (p : ℝ) ≤ z := by
    intro p
    rw [hS, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, (Nat.le_floor_iff (by linarith)).mp h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨h3.one_lt.le, Nat.le_floor h2⟩, h3⟩
  set r : ℕ → ℝ := fun p => if p ∈ S then f p / hfac p else 1 with hr
  have hfr : ∀ p, f p = hfac p * r p := by
    intro p
    by_cases hp : p ∈ S
    · simp only [hr, if_pos hp]
      field_simp [(hfac_pos p).ne']
    · simp only [hr, if_neg hp, mul_one]
      rw [hmemS] at hp
      by_cases hpp : p.Prime
      · have hpz : ¬ (p : ℝ) ≤ z := fun h => hp ⟨hpp, h⟩
        have hpM : ¬ p ∣ M := by
          intro hd
          have : p ∈ (a * M).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpp, Dvd.dvd.mul_left hd a, Nat.mul_ne_zero ha hM0⟩
          exact hpz (hsmall p this)
        have h2p : 2 < p := by
          have : (2 : ℝ) < p := by push_neg at hpz; linarith
          exact_mod_cast this
        simp only [hf, hfac, if_pos hpp, if_pos (And.intro hpp h2p)]
        rw [if_neg (by tauto)]
      · simp only [hf, hfac, if_neg hpp]
        rw [if_neg (by tauto)]
  have hE : EzM z M = (∏' p, hfac p) * ∏ p ∈ S, r p := by
    unfold EzM
    have h1 : (fun p : ℕ => if p.Prime then (if (p : ℝ) ≤ z ∨ p ∣ M then (1 - 1 / (p : ℝ))⁻¹
        else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) = fun p => hfac p * r p := by
      funext p
      exact hfr p
    rw [h1, multipliable_hfac.tprod_mul (multipliable_of_ne_finset_one (s := S)
      (fun p hp => by simp only [hr, if_neg hp]))]
    rw [tprod_eq_prod (f := r) (s := S) (fun p hp => by simp only [hr, if_neg hp])]
  -- the local factors
  set g : ℕ → ℝ := fun p => if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 with hg
  have hloc : ∀ p ∈ S, (if ¬ p ∣ a * M then 1 - 1 / ((p : ℝ) - 1) else 1) * r p =
      if p ∣ a * M then (if p = 2 then 2 else g p) else 1 := by
    intro p hp
    have hp' := (hmemS p).mp hp
    simp only [hr, if_pos hp, hf, if_pos hp'.1]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.1.two_le
    by_cases hd : p ∣ a * M
    · rw [if_neg (not_not.mpr hd), if_pos hd, if_pos (Or.inl hp'.2), one_mul]
      by_cases h2 : p = 2
      · subst h2
        simp [hfac]
        norm_num
      · have h2p : 2 < p := lt_of_le_of_ne hp'.1.two_le (Ne.symm h2)
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h2p
        simp only [hfac, if_pos (And.intro hp'.1 h2p), if_neg h2, hg, if_pos h2p]
        have ha1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have ha2 : (p : ℝ) - 2 ≠ 0 := by linarith
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 by
          field_simp; ring]
        rw [show (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) by field_simp]
        field_simp
    · rw [if_pos hd, if_neg hd, if_pos (Or.inl hp'.2)]
      have h2 : p ≠ 2 := by
        rintro rfl
        exact hd (Dvd.dvd.mul_left h2M a)
      have h2p : 2 < p := lt_of_le_of_ne hp'.1.two_le (Ne.symm h2)
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h2p
      simp only [hfac, if_pos (And.intro hp'.1 h2p)]
      have ha1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have ha2 : (p : ℝ) - 2 ≠ 0 := by linarith
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 by
        field_simp; ring]
      rw [show (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) by field_simp]
      rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) by field_simp; ring]
      field_simp
  have hVa : VaZ z N a = ∏ p ∈ S, (if ¬ p ∣ a * M then 1 - 1 / ((p : ℝ) - 1) else 1) := by
    unfold VaZ
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_filter]
  rw [hVa, hE, mul_comm, mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : ∏ p ∈ S, (r p * if ¬ p ∣ a * M then 1 - 1 / ((p : ℝ) - 1) else 1) =
      ∏ p ∈ (a * M).primeFactors, (if p = 2 then 2 else g p) := by
    rw [Finset.prod_congr rfl (fun p hp => (mul_comm _ _).trans (hloc p hp))]
    rw [← Finset.prod_filter]
    apply Finset.prod_congr
    · ext p
      rw [Finset.mem_filter, hmemS, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hp, _⟩, hd⟩
        exact ⟨hp, hd, Nat.mul_ne_zero ha hM0⟩
      · rintro ⟨hp, hd, hne⟩
        refine ⟨⟨hp, hsmall p ?_⟩, hd⟩
        exact Nat.mem_primeFactors.mpr ⟨hp, hd, hne⟩
    · intro p _
      rfl
  rw [hprod]
  -- split off `p = 2` and the prime factors of `a` and of `M`
  have h2mem : 2 ∈ (a * M).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Dvd.dvd.mul_left h2M a, Nat.mul_ne_zero ha hM0⟩
  have hsplit : ∏ p ∈ (a * M).primeFactors, (if p = 2 then (2 : ℝ) else g p) =
      2 * ∏ p ∈ (a * M).primeFactors, g p := by
    rw [← Finset.mul_prod_erase _ (fun p => if p = 2 then (2 : ℝ) else g p) h2mem,
      ← Finset.mul_prod_erase _ g h2mem]
    have hg2 : g 2 = 1 := by simp [hg]
    rw [if_pos rfl, hg2, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [if_neg (Finset.ne_of_mem_erase hp)]
  rw [hsplit, Nat.primeFactors_mul ha hM0,
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
  unfold Sa Ser
  have hh : (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) =
      ∏' p, hfac p := rfl
  rw [hh]
  simp only [hg, hM]
  ring

end KcShiftP71.TypeI
