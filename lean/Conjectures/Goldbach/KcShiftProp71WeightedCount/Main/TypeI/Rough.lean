import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs

/-!
# Roughness of `v / h` (remark (7.1) and Step 2 of Proposition I.8.3)

If `v = a q + N` with `q` a prime exceeding `|N|` and `(a, N) = 1`, then no prime dividing `a N`
divides `v` (7.1).  Hence for a rough divisor `h` of `v`, `R_z(v / h) = 1` exactly when
`v` is prime to `Π_a = ∏_(p ≤ z, p ∤ a N) p`.
-/

namespace KcShiftP71.TypeI

open Finset

open Classical in
/-- `Π_a = ∏_(p ≤ z, p ∤ a N) p`. -/
noncomputable def Pia (z : ℝ) (N : ℤ) (a : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ ¬ p ∣ a * N.natAbs), p

theorem squarefree_Pia (z : ℝ) (N : ℤ) (a : ℕ) : Squarefree (Pia z N a) := by
  classical
  have h := Nat.squarefree_prod_primeFactors (Pia z N a)
  unfold Pia at h ⊢
  rw [Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2.1)] at h
  exact h

theorem prime_dvd_Pia_iff (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (a p : ℕ) (hp : p.Prime) :
    p ∣ Pia z N a ↔ (p : ℝ) ≤ z ∧ ¬ p ∣ a * N.natAbs := by
  classical
  unfold Pia
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.2.1).mp hpq
    subst this
    exact ⟨(Nat.le_floor_iff hz).mp hq.1.2, hq.2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨p, ?_, dvd_rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.one_lt.le, Nat.le_floor h1⟩, hp, h2⟩

/-- (7.1): no prime dividing `a N` divides `a q + N`. -/
theorem not_dvd_of_dvd_aN {a q : ℕ} {N : ℤ} (hN : N ≠ 0) (hcop : Nat.Coprime a N.natAbs)
    (hq : q.Prime) (hqN : N.natAbs < q) {p : ℕ} (hp : p.Prime)
    (hpv : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) + N) (hpaN : p ∣ a * N.natAbs) : False := by
  rcases (Nat.Prime.dvd_mul hp).mp hpaN with hpa | hpN
  · -- `p ∣ a` and `p ∣ v` give `p ∣ N`
    have h1 : (p : ℤ) ∣ N := by
      have : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) := Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpa) _
      have := (Int.dvd_add_right this).mp hpv
      exact this
    have h2 : p ∣ N.natAbs := Int.natCast_dvd.mp h1
    have hg := Nat.dvd_gcd hpa h2
    rw [Nat.Coprime.gcd_eq_one hcop] at hg
    exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  · -- `p ∣ N` and `p ∣ v` give `p ∣ a q`
    have h1 : (p : ℤ) ∣ N := Int.natCast_dvd.mpr hpN
    have h2 : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) := (Int.dvd_add_left h1).mp hpv
    have h3 : p ∣ a * q := by exact_mod_cast h2
    rcases (Nat.Prime.dvd_mul hp).mp h3 with hpa | hpq
    · have hg := Nat.dvd_gcd hpa hpN
      rw [Nat.Coprime.gcd_eq_one hcop] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
    · have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      subst this
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hpN
      omega

/-- `R_z(m) = 1` exactly when no prime `p ≤ z` divides `m` (for `m ≥ 1`). -/
theorem Rz_eq_one_iff (z : ℝ) {m : ℕ} (hm : m ≠ 0) :
    Rz z m = 1 ↔ ∀ p : ℕ, p.Prime → p ∣ m → z < (p : ℝ) := by
  unfold Rz
  constructor
  · intro h p hp hpm
    by_cases hc : m = 1 ∨ z < (m.minFac : ℝ)
    · rcases hc with h1 | h1
      · subst h1
        exact absurd (Nat.le_of_dvd one_pos hpm) (by have := hp.two_le; omega)
      · have : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
        have : (m.minFac : ℝ) ≤ p := by exact_mod_cast this
        linarith
    · rw [if_neg hc] at h
      norm_num at h
  · intro h
    rw [if_pos]
    by_cases h1 : m = 1
    · exact Or.inl h1
    · exact Or.inr (h _ (Nat.minFac_prime h1) (Nat.minFac_dvd m))

theorem Rz_eq_zero_or_one (z : ℝ) (m : ℕ) : Rz z m = 0 ∨ Rz z m = 1 := by
  unfold Rz
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Step 2: for a rough divisor `h` of `v = a q + N`, `R_z(v / h) = 1_((v, Π_a) = 1)`. -/
theorem Rz_quot_eq (z : ℝ) (hz : 0 ≤ z) {a q : ℕ} {N : ℤ} (hN : N ≠ 0)
    (hcop : Nat.Coprime a N.natAbs) (hq : q.Prime) (hqN : N.natAbs < q)
    {v h : ℕ} (hv : (v : ℤ) = (a : ℤ) * (q : ℤ) + N) (hv0 : v ≠ 0) (hhv : h ∣ v)
    (hh : Rz z h = 1) :
    Rz z (v / h) = if Nat.Coprime v (Pia z N a) then 1 else 0 := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at hhv; exact hv0 hhv
  have hq0 : v / h ≠ 0 := by
    intro h0
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact hh0 h0
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hhv) (by omega)
  have hhr := (Rz_eq_one_iff z hh0).mp hh
  -- the primes `p ≤ z` dividing `v / h` are those dividing `v`
  have key : (∀ p : ℕ, p.Prime → p ∣ v / h → z < (p : ℝ)) ↔ Nat.Coprime v (Pia z N a) := by
    constructor
    · intro H
      apply Nat.coprime_of_dvd
      intro p hp hpv hpP
      rw [prime_dvd_Pia_iff z hz N a p hp] at hpP
      have hph : ¬ p ∣ h := fun hd => by have := hhr p hp hd; linarith [hpP.1]
      have : p ∣ h * (v / h) := by rw [Nat.mul_div_cancel' hhv]; exact hpv
      rcases (Nat.Prime.dvd_mul hp).mp this with h1 | h1
      · exact hph h1
      · have := H p hp h1; linarith [hpP.1]
    · intro H p hp hpd
      by_contra hpz
      push_neg at hpz
      have hpv : p ∣ v := hpd.trans (Nat.div_dvd_of_dvd hhv)
      have hpaN : ¬ p ∣ a * N.natAbs := by
        intro hd
        apply not_dvd_of_dvd_aN hN hcop hq hqN hp _ hd
        rw [← hv]
        exact_mod_cast hpv
      have hpP : p ∣ Pia z N a := (prime_dvd_Pia_iff z hz N a p hp).mpr ⟨hpz, hpaN⟩
      have hg := Nat.dvd_gcd hpv hpP
      rw [Nat.Coprime.gcd_eq_one H] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  by_cases hc : Nat.Coprime v (Pia z N a)
  · rw [if_pos hc]
    exact (Rz_eq_one_iff z hq0).mpr (key.mpr hc)
  · rw [if_neg hc]
    rcases Rz_eq_zero_or_one z (v / h) with h0 | h1
    · exact h0
    · exact absurd (key.mp ((Rz_eq_one_iff z hq0).mp h1)) hc

end KcShiftP71.TypeI
