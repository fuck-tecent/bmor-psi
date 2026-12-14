import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.SingularSeries
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.Digits
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.KernelAndGauss
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.CircleDecomp

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Admissible-Odd Coprime Decomposition and Fraction Reduction -/

lemma adm_odd_coprime_decomp {q d : ℕ} (hq : 1 ≤ q) (hadm : IsAdm q) (hd : 1 ≤ d) (hodd : Odd d) :
    let q₁ := Nat.gcd q d
    let q₂ := q / q₁
    1 ≤ q₁ ∧ 1 ≤ q₂ ∧ q₁ ∣ d ∧ q₁ ∣ q ∧ q = q₁ * q₂ ∧
      Odd q₁ ∧ Squarefree q₁ ∧ IsAdm q₂ ∧ Nat.Coprime q₂ d ∧ Nat.Coprime q₁ q₂ := by
  dsimp only
  obtain ⟨e, he3, m, hm_odd, hm_sq, rfl⟩ := hadm
  set q₁ : ℕ := Nat.gcd (2 ^ e * m) d
  set q₂ : ℕ := (2 ^ e * m) / q₁
  have h2e_pos : 0 < 2 ^ e := pow_pos (by omega) e
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hq
    · exact hpos
  have hq1_dvd_q : q₁ ∣ 2 ^ e * m := Nat.gcd_dvd_left _ _
  have hq1_dvd_d : q₁ ∣ d := Nat.gcd_dvd_right _ _
  have hq1_pos : 0 < q₁ := Nat.gcd_pos_of_pos_right _ (by omega)
  have hq_eq : 2 ^ e * m = q₁ * q₂ := (Nat.mul_div_cancel' hq1_dvd_q).symm
  have hq2_pos : 0 < q₂ := by
    rcases Nat.eq_zero_or_pos q₂ with h0 | hpos
    · rw [h0] at hq_eq; simp at hq_eq; omega
    · exact hpos
  have hq1_odd : Odd q₁ := by
    rw [Nat.odd_iff]; by_contra h
    have h2q1 : 2 ∣ q₁ := Nat.dvd_of_mod_eq_zero (by omega)
    have h2d : 2 ∣ d := h2q1.trans hq1_dvd_d
    obtain ⟨k, hk⟩ := hodd; omega
  have hcop_2e_d : Nat.Coprime (2 ^ e) d := by
    have h2ndvd : ¬ 2 ∣ d := by intro h; obtain ⟨k, hk⟩ := hodd; omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).pow_left e
  have hq1_eq_m : q₁ = Nat.gcd m d := by
    dsimp only [q₁]
    exact hcop_2e_d.gcd_mul_left_cancel m
  have hq1_dvd_m : q₁ ∣ m := hq1_eq_m ▸ Nat.gcd_dvd_left m d
  have hq1_sq : Squarefree q₁ := hm_sq.squarefree_of_dvd hq1_dvd_m
  set m₂ : ℕ := m / q₁
  have hm_eq : m = q₁ * m₂ := (Nat.mul_div_cancel' hq1_dvd_m).symm
  have hq2_eq : q₂ = 2 ^ e * m₂ := by
    have h1 : q₁ * q₂ = q₁ * (2 ^ e * m₂) := by
      rw [← hq_eq, hm_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left hq1_pos h1
  have hm2_odd : Odd m₂ := by
    rw [Nat.odd_iff]; by_contra h
    have h2m2 : 2 ∣ m₂ := Nat.dvd_of_mod_eq_zero (by omega)
    have h2m : 2 ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right h2m2 q₁
    obtain ⟨k, hk⟩ := hm_odd; omega
  have hm2_sq : Squarefree m₂ := hm_sq.squarefree_of_dvd (by rw [hm_eq]; exact dvd_mul_left m₂ q₁)
  have hq2_adm : IsAdm q₂ := ⟨e, he3, m₂, hm2_odd, hm2_sq, hq2_eq⟩
  have hcop_m2_d : Nat.Coprime m₂ d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpm2 : p ∣ m₂ := hpg.trans (Nat.gcd_dvd_left m₂ d)
    have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_right m₂ d)
    have hpm : p ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hpm2 q₁
    have hpq1 : p ∣ q₁ := hq1_eq_m ▸ Nat.dvd_gcd hpm hpd
    have hp2m : p * p ∣ m := by rw [hm_eq]; exact mul_dvd_mul hpq1 hpm2
    exact hp.not_isUnit (hm_sq p hp2m)
  have hcop_q2_d : Nat.Coprime q₂ d := by
    rw [hq2_eq]; exact hcop_2e_d.mul_left hcop_m2_d
  have hcop_q1_q2 : Nat.Coprime q₁ q₂ := (hcop_q2_d.coprime_dvd_right hq1_dvd_d).symm
  exact ⟨hq1_pos, hq2_pos, hq1_dvd_d, hq1_dvd_q, hq_eq, hq1_odd, hq1_sq, hq2_adm, hcop_q2_d, hcop_q1_q2⟩

def reduceFrac (q a d r : ℕ) : ℕ × ℕ :=
  let q₁ := Nat.gcd q d
  let q₂ := q / q₁
  let M := q₂ * d
  let num := (a * (d / q₁) + r * q₂) % M
  let g' := Nat.gcd num M
  (M / g', num / g')

lemma reduceFrac_spec {q a d r : ℕ} (hq : 1 ≤ q) (hadm : IsAdm q) (ha : a ∈ redRes q)
    (hd : 1 ≤ d) (hodd : Odd d) (hr : r < d) :
    let q₁ := Nat.gcd q d
    let q₂ := q / q₁
    let res := reduceFrac q a d r
    1 ≤ res.1 ∧ res.1 ≤ q * d ∧ res.2 ∈ redRes res.1 ∧
      res.1 / Nat.gcd res.1 d = q₂ ∧
      (∀ n : ℕ, ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ) + (r : ℝ) * (n : ℝ) / (d : ℝ))) =
        ePhase (-((res.2 : ℝ) * (n : ℝ) / (res.1 : ℝ)))) := by
  obtain ⟨hq1_pos, hq2_pos, hq1_dvd_d, hq1_dvd_q, hq_eq, _, _, _, hcop_q2_d, _⟩ :=
    adm_odd_coprime_decomp hq hadm hd hodd
  set q₁ : ℕ := Nat.gcd q d
  set q₂ : ℕ := q / q₁
  set M : ℕ := q₂ * d
  set num : ℕ := (a * (d / q₁) + r * q₂) % M
  set g' : ℕ := Nat.gcd num M
  have hM_pos : 0 < M := Nat.mul_pos hq2_pos (by omega)
  have hg'_pos : 0 < g' := Nat.gcd_pos_of_pos_right num hM_pos
  have hg'_dvd_M : g' ∣ M := Nat.gcd_dvd_right num M
  have hg'_dvd_num : g' ∣ num := Nat.gcd_dvd_left num M
  have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have hq'_pos : 1 ≤ M / g' := Nat.div_pos (Nat.le_of_dvd hM_pos hg'_dvd_M) hg'_pos
  have hq'_le : M / g' ≤ q * d := by
    have h1 : M / g' ≤ M := Nat.div_le_self M g'
    have h2 : M ≤ q * d := by
      dsimp only [M]; rw [hq_eq]
      exact Nat.mul_le_mul_right d (Nat.le_mul_of_pos_left q₂ hq1_pos)
    exact h1.trans h2
  have ha'_lt : num / g' < M / g' := by
    have hnum_lt : num < M := Nat.mod_lt _ hM_pos
    exact Nat.div_lt_div_of_lt_of_dvd hg'_dvd_M hnum_lt
  have ha'_cop : Nat.Coprime (num / g') (M / g') :=
    Nat.coprime_div_gcd_div_gcd hg'_pos
  have ha'_mem : num / g' ∈ redRes (M / g') :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha'_lt, ha'_cop⟩
  -- Show Nat.Coprime g' q₂, so g' ∣ d and (M / g') / gcd(M / g', d) = q₂
  have hcop_g'_q2 : Nat.Coprime g' q₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpg' : p ∣ g' := hpg.trans (Nat.gcd_dvd_left g' q₂)
    have hpq2 : p ∣ q₂ := hpg.trans (Nat.gcd_dvd_right g' q₂)
    have hp_num : p ∣ num := hpg'.trans hg'_dvd_num
    have hp_M : p ∣ M := hpq2.trans (dvd_mul_right q₂ d)
    have hp_sum : p ∣ a * (d / q₁) + r * q₂ := by
      have h1 : a * (d / q₁) + r * q₂ = M * ((a * (d / q₁) + r * q₂) / M) + num :=
        (Nat.div_add_mod _ M).symm
      rw [h1]
      exact dvd_add (hp_M.trans (dvd_mul_right M _)) hp_num
    have hp_rq2 : p ∣ r * q₂ := hpq2.trans (dvd_mul_left q₂ r)
    have hp_ad : p ∣ a * (d / q₁) := (Nat.dvd_add_left hp_rq2).mp hp_sum
    rcases hp.dvd_mul.mp hp_ad with hpa | hpd1
    · have hpq : p ∣ q := hpq2.trans (by rw [hq_eq]; exact dvd_mul_left q₂ q₁)
      exact hp.not_dvd_one (ha_cop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpq)
    · have hpd : p ∣ d := hpd1.trans (Nat.div_dvd_of_dvd hq1_dvd_d)
      exact hp.not_dvd_one (hcop_q2_d.gcd_eq_one ▸ Nat.dvd_gcd hpq2 hpd)
  have hg'_dvd_d : g' ∣ d := hcop_g'_q2.dvd_of_dvd_mul_left hg'_dvd_M
  have hq'_eq : M / g' = q₂ * (d / g') := by
    dsimp only [M]
    exact Nat.mul_div_assoc q₂ hg'_dvd_d
  have hgcd_q'_d : Nat.gcd (M / g') d = d / g' := by
    rw [hq'_eq, hcop_q2_d.gcd_mul_left_cancel (d / g')]
    exact Nat.gcd_eq_left (Nat.div_dvd_of_dvd hg'_dvd_d)
  have hdiv_eq : (M / g') / Nat.gcd (M / g') d = q₂ := by
    rw [hgcd_q'_d, hq'_eq, Nat.mul_div_cancel _ (Nat.div_pos (Nat.le_of_dvd (by omega) hg'_dvd_d) hg'_pos)]
  -- Phase equality
  have hphase : ∀ n : ℕ,
      ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ) + (r : ℝ) * (n : ℝ) / (d : ℝ))) =
        ePhase (-(((num / g' : ℕ) : ℝ) * (n : ℝ) / ((M / g' : ℕ) : ℝ))) := by
    intro n
    set K : ℕ := (a * (d / q₁) + r * q₂) / M
    have hnum_eq : a * (d / q₁) + r * q₂ = M * K + num := (Nat.div_add_mod _ M).symm
    have hd_eq : d = q₁ * (d / q₁) := (Nat.mul_div_cancel' hq1_dvd_d).symm
    have hqR : (q : ℝ) ≠ 0 := by positivity
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hg'R : (g' : ℝ) ≠ 0 := by exact_mod_cast hg'_pos.ne'
    have hq1R : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (show q₁ ≠ 0 by omega)
    have hq2R : (q₂ : ℝ) ≠ 0 := by exact_mod_cast (show q₂ ≠ 0 by omega)
    have hfrac1 : (a : ℝ) / (q : ℝ) + (r : ℝ) / (d : ℝ) =
        ((a * (d / q₁) + r * q₂ : ℕ) : ℝ) / (M : ℝ) := by
      have hq_R : (q : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hq_eq
      have hd_R : (d : ℝ) = (q₁ : ℝ) * ((d / q₁ : ℕ) : ℝ) := by exact_mod_cast hd_eq
      have hM_R : (M : ℝ) = (q₂ : ℝ) * (d : ℝ) := by exact_mod_cast rfl
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hM_R, hq_R]
      field_simp [hq1R, hq2R, hdR]
      rw [hd_R]; ring
    have hfrac2 : ((num : ℝ) / (M : ℝ)) = ((num / g' : ℕ) : ℝ) / ((M / g' : ℕ) : ℝ) := by
      have h1 : (num : ℝ) = (g' : ℝ) * ((num / g' : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hg'_dvd_num).symm
      have h2 : (M : ℝ) = (g' : ℝ) * ((M / g' : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hg'_dvd_M).symm
      have hq'R : ((M / g' : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 0 < M / g' by omega).ne'
      rw [h1, h2]
      field_simp [hg'R, hq'R]
    have harg : -((a : ℝ) * (n : ℝ) / (q : ℝ) + (r : ℝ) * (n : ℝ) / (d : ℝ)) =
        -(((num / g' : ℕ) : ℝ) * (n : ℝ) / ((M / g' : ℕ) : ℝ)) + (((-(K * n : ℕ) : ℤ)) : ℝ) := by
      have h1 : (a : ℝ) * (n : ℝ) / (q : ℝ) + (r : ℝ) * (n : ℝ) / (d : ℝ) =
          ((a : ℝ) / (q : ℝ) + (r : ℝ) / (d : ℝ)) * (n : ℝ) := by ring
      rw [h1, hfrac1, hnum_eq, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_left₀ _ hMR,
        hfrac2]
      push_cast; ring
    rw [harg, ePhase_add_int]
  exact ⟨hq'_pos, hq'_le, ha'_mem, hdiv_eq, hphase⟩

lemma reduceFrac_fiber_inj {d q' a' : ℕ} (hd : 1 ≤ d) (hodd : Odd d)
    {q₁_t a₁_t r₁_t q₂_t a₂_t r₂_t : ℕ}
    (hq1 : 1 ≤ q₁_t) (hadm1 : IsAdm q₁_t) (ha1 : a₁_t ∈ redRes q₁_t) (hr1 : r₁_t < d)
    (hq2 : 1 ≤ q₂_t) (hadm2 : IsAdm q₂_t) (ha2 : a₂_t ∈ redRes q₂_t) (hr2 : r₂_t < d)
    (hres1 : reduceFrac q₁_t a₁_t d r₁_t = (q', a'))
    (hres2 : reduceFrac q₂_t a₂_t d r₂_t = (q', a'))
    (hgcd_eq : Nat.gcd q₁_t d = Nat.gcd q₂_t d)
    (hmod_eq : a₁_t % Nat.gcd q₁_t d = a₂_t % Nat.gcd q₂_t d) :
    q₁_t = q₂_t ∧ a₁_t = a₂_t ∧ r₁_t = r₂_t := by
  have hs1 := reduceFrac_spec hq1 hadm1 ha1 hd hodd hr1
  have hs2 := reduceFrac_spec hq2 hadm2 ha2 hd hodd hr2
  rw [hres1] at hs1
  rw [hres2] at hs2
  obtain ⟨hd1_pos, hd2_pos, hq1_dvd_d, _, hq1_eq, _, _, _, hcop_q2_d, hcop_q1_q2⟩ :=
    adm_odd_coprime_decomp hq1 hadm1 hd hodd
  obtain ⟨_, _, _, _, hq2_eq, _, _, _, _, _⟩ :=
    adm_odd_coprime_decomp hq2 hadm2 hd hodd
  set g1 : ℕ := Nat.gcd q₁_t d
  set q₂ : ℕ := q₁_t / g1
  have hq2_same : q₂_t / g1 = q₂ := by
    have h1 := hs1.2.2.2.1
    have h2 := hs2.2.2.2.1
    dsimp only [g1, q₂] at *
    rw [← hgcd_eq] at h2
    exact h2.symm.trans h1
  have hq_same : q₁_t = q₂_t := by
    rw [hq1_eq, hq2_eq, ← hgcd_eq]
    dsimp only [g1, q₂] at hq2_same
    rw [hq2_same]
  subst hq_same
  -- Now both have the same M = q₂ * d and reduce to (q', a')
  set M : ℕ := q₂ * d
  have hM_pos : 0 < M := Nat.mul_pos hd2_pos (by omega)
  have hnum_same : (a₁_t * (d / g1) + r₁_t * q₂) % M = (a₂_t * (d / g1) + r₂_t * q₂) % M := by
    have he1 : reduceFrac q₁_t a₁_t d r₁_t = (q', a') := hres1
    have he2 : reduceFrac q₁_t a₂_t d r₂_t = (q', a') := hres2
    unfold reduceFrac at he1 he2
    set num1 := (a₁_t * (d / g1) + r₁_t * q₂) % M
    set num2 := (a₂_t * (d / g1) + r₂_t * q₂) % M
    set g1' := Nat.gcd num1 M
    set g2' := Nat.gcd num2 M
    have hq'1 : M / g1' = q' := (Prod.mk.inj he1).1
    have ha'1 : num1 / g1' = a' := (Prod.mk.inj he1).2
    have hq'2 : M / g2' = q' := (Prod.mk.inj he2).1
    have ha'2 : num2 / g2' = a' := (Prod.mk.inj he2).2
    have hq'_pos : 0 < q' := hs1.1
    have hg'_eq : g1' = g2' := by
      have h1 : g1' * q' = M := by rw [← hq'1]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right num1 M)
      have h2 : g2' * q' = M := by rw [← hq'2]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right num2 M)
      exact Nat.eq_of_mul_eq_mul_right hq'_pos (h1.trans h2.symm)
    have h1 : g1' * a' = num1 := by rw [← ha'1]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left num1 M)
    have h2 : g2' * a' = num2 := by rw [← ha'2]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left num2 M)
    rw [← h1, ← h2, hg'_eq]
  have hmodeq_M : a₁_t * (d / g1) + r₁_t * q₂ ≡ a₂_t * (d / g1) + r₂_t * q₂ [MOD M] := hnum_same
  have hmodeq_q2 : a₁_t * (d / g1) ≡ a₂_t * (d / g1) [MOD q₂] := by
    have h1 := hmodeq_M.of_dvd (dvd_mul_right q₂ d)
    change (a₁_t * (d / g1)) % q₂ = (a₂_t * (d / g1)) % q₂
    have e1 : (a₁_t * (d / g1) + r₁_t * q₂) % q₂ = (a₁_t * (d / g1)) % q₂ := Nat.add_mul_mod_self_right _ _ _
    have e2 : (a₂_t * (d / g1) + r₂_t * q₂) % q₂ = (a₂_t * (d / g1)) % q₂ := Nat.add_mul_mod_self_right _ _ _
    exact e1.symm.trans (h1.trans e2)
  have hcop_q2_dq1 : Nat.Coprime q₂ (d / g1) := hcop_q2_d.coprime_dvd_right (Nat.div_dvd_of_dvd hq1_dvd_d)
  have ha_mod_q2 : a₁_t ≡ a₂_t [MOD q₂] := Nat.ModEq.cancel_right_of_coprime hcop_q2_dq1 hmodeq_q2
  have ha_mod_g1 : a₁_t ≡ a₂_t [MOD g1] := hmod_eq
  have ha_mod_q : a₁_t ≡ a₂_t [MOD g1 * q₂] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop_q1_q2).mp ⟨ha_mod_g1, ha_mod_q2⟩
  have ha1_lt : a₁_t < g1 * q₂ := by rw [← hq1_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp ha1).1
  have ha2_lt : a₂_t < g1 * q₂ := by rw [← hq1_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp ha2).1
  have ha_same : a₁_t = a₂_t := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha1_lt, Nat.mod_eq_of_lt ha2_lt] at ha_mod_q
    exact ha_mod_q
  subst ha_same
  have hr_modeq : r₁_t * q₂ ≡ r₂_t * q₂ [MOD q₂ * d] :=
    Nat.ModEq.add_left_cancel' (a₁_t * (d / g1)) hmodeq_M
  have hr_mod_d : r₁_t ≡ r₂_t [MOD d] := by
    have h1 : q₂ * r₁_t ≡ q₂ * r₂_t [MOD q₂ * d] := by simpa [mul_comm] using hr_modeq
    exact Nat.ModEq.mul_left_cancel' (by omega) h1
  have hr_same : r₁_t = r₂_t := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hr_mod_d
    exact hr_mod_d
  exact ⟨rfl, rfl, hr_same⟩

/-! ## Fiber Gauss-Sum Weight Bound -/

lemma sum_fiber_G_gauss_sq_le {C_G : ℝ} (hCG_pos : 0 < C_G)
    (hCG : ∀ q a : ℕ, 1 ≤ q → Nat.Coprime a q → IsAdm q →
      ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 ≤ C_G * (q : ℝ) ^ (-(3 : ℝ) / 4))
    {d Q₀ q' a' : ℕ} (hd : 1 ≤ d) (hodd : Odd d) :
    let Triples : Finset (ℕ × ℕ × ℕ) :=
      ((Finset.Icc 1 Q₀).filter IsAdm).biUnion (fun q =>
        (redRes q).biUnion (fun a => (Finset.range d).image (fun r => (q, a, r))))
    let Fiber := Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a'))
    (1 / (d : ℝ)) * ∑ t ∈ Fiber, ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2 ≤
      C_G * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
        ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) := by
  dsimp only
  set Triples : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.Icc 1 Q₀).filter IsAdm).biUnion (fun q =>
      (redRes q).biUnion (fun a => (Finset.range d).image (fun r => (q, a, r))))
  set Fiber := Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a'))
  set q₂ : ℕ := q' / Nat.gcd q' d
  by_cases hemp : Fiber = ∅
  · rw [hemp, Finset.sum_empty, mul_zero]
    positivity
  obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  -- Extract properties of any t ∈ Fiber
  have hmem_T : ∀ t ∈ Fiber,
      1 ≤ t.1 ∧ t.1 ≤ Q₀ ∧ IsAdm t.1 ∧ t.2.1 ∈ redRes t.1 ∧ t.2.2 < d ∧
        reduceFrac t.1 t.2.1 d t.2.2 = (q', a') := by
    intro t ht
    obtain ⟨htT, hred⟩ := Finset.mem_filter.mp ht
    obtain ⟨q, hq, ht1⟩ := Finset.mem_biUnion.mp htT
    obtain ⟨a, ha, ht2⟩ := Finset.mem_biUnion.mp ht1
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht2
    obtain ⟨hqI, hadm⟩ := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_Icc.mp hqI).1, (Finset.mem_Icc.mp hqI).2, hadm, ha, Finset.mem_range.mp hr, hred⟩
  -- From t0 ∈ Fiber, we deduce q₂ is admissible, 1 ≤ q₂, Coprime q₂ d!
  obtain ⟨hq0_1, _, hadm0, ha0, hr0, hred0⟩ := hmem_T t0 ht0
  have hspec0 := reduceFrac_spec hq0_1 hadm0 ha0 hd hodd hr0
  rw [hred0] at hspec0
  have hq2_eq0 : q₂ = t0.1 / Nat.gcd t0.1 d := hspec0.2.2.2.1
  obtain ⟨_, hq2_pos0, _, _, _, _, _, hq2_adm0, hcop_q2_d0, _⟩ :=
    adm_odd_coprime_decomp hq0_1 hadm0 hd hodd
  have hq2_pos : 1 ≤ q₂ := hq2_eq0 ▸ hq2_pos0
  have hcop_q2_d : Nat.Coprime q₂ d := hq2_eq0 ▸ hcop_q2_d0
  -- Map t ∈ Fiber ↦ (Nat.gcd t.1 d, t.2.1 % Nat.gcd t.1 d) into Target
  let Target : Finset (ℕ × ℕ) :=
    (d.divisors.filter Squarefree).biUnion (fun q₁ => (redRes q₁).image (fun a₁ => (q₁, a₁)))
  let proj : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (Nat.gcd t.1 d, t.2.1 % Nat.gcd t.1 d)
  have hmaps : ∀ t ∈ Fiber, proj t ∈ Target := by
    intro t ht
    obtain ⟨ht1, _, hadmt, hat, _, _⟩ := hmem_T t ht
    obtain ⟨hq1_pos, _, hq1_dvd_d, hq1_dvd_q, _, _, hq1_sq, _, _, _⟩ :=
      adm_odd_coprime_decomp ht1 hadmt hd hodd
    refine Finset.mem_biUnion.mpr ⟨Nat.gcd t.1 d,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq1_dvd_d, by omega⟩, hq1_sq⟩,
      Finset.mem_image.mpr ⟨t.2.1 % Nat.gcd t.1 d, ?_, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq1_pos), ?_⟩
    have ha_cop : Nat.Coprime t.2.1 t.1 := (Finset.mem_filter.mp hat).2
    have hmod : Nat.gcd (t.2.1 % Nat.gcd t.1 d) (Nat.gcd t.1 d) = Nat.gcd t.2.1 (Nat.gcd t.1 d) := by
      rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hmod.trans (ha_cop.coprime_dvd_right hq1_dvd_q)
  have hinj : Set.InjOn proj (Fiber : Set (ℕ × ℕ × ℕ)) := by
    intro x hx y hy hxy
    obtain ⟨hx1, _, hadmx, hax, hrx, hredx⟩ := hmem_T x hx
    obtain ⟨hy1, _, hadmy, hay, hry, hredy⟩ := hmem_T y hy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    obtain ⟨eq1, eq2, eq3⟩ :=
      reduceFrac_fiber_inj hd hodd hx1 hadmx hax hrx hy1 hadmy hay hry hredx hredy h1 h2
    exact Prod.ext eq1 (Prod.ext eq2 eq3)
  -- For each t ∈ Fiber, bound ‖G(t.1, t.2.1) / φ(t.1)‖^2 ≤ C_G * q₂^(-3/4) * ‖G(q₁, a₁ * q₂) / φ(q₁)‖^2
  have hterm : ∀ t ∈ Fiber,
      ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2 ≤
        (C_G * (q₂ : ℝ) ^ (-(3 : ℝ) / 4)) *
          ‖G_gauss (proj t).1 ((proj t).2 * q₂) / (Nat.totient (proj t).1 : ℂ)‖ ^ 2 := by
    intro t ht
    obtain ⟨ht1, _, hadmt, hat, hrt, hredt⟩ := hmem_T t ht
    have hspect := reduceFrac_spec ht1 hadmt hat hd hodd hrt
    rw [hredt] at hspect
    have hq2_t : q₂ = t.1 / Nat.gcd t.1 d := hspect.2.2.2.1
    obtain ⟨hq1_pos, hq2_pos_t, _, hq1_dvd_q, hq_eq, _, _, hq2_adm_t, _, hcop_12⟩ :=
      adm_odd_coprime_decomp ht1 hadmt hd hodd
    set q₁ := Nat.gcd t.1 d
    rw [hq_eq, ← hq2_t, G_gauss_mul q₁ q₂ t.2.1 hq1_pos hq2_pos (hq2_t ▸ hcop_12),
      Nat.totient_mul (hq2_t ▸ hcop_12)]
    push_cast
    rw [mul_div_mul_comm, norm_mul, mul_pow]
    have ha_cop : Nat.Coprime t.2.1 t.1 := (Finset.mem_filter.mp hat).2
    have hcop_a_q2 : Nat.Coprime (t.2.1 * q₁) q₂ := by
      have h1 : Nat.Coprime t.2.1 q₂ :=
        ha_cop.coprime_dvd_right (by rw [hq_eq, ← hq2_t]; exact dvd_mul_left q₂ q₁)
      exact h1.mul_left (hq2_t ▸ hcop_12)
    have hG2 := hCG q₂ (t.2.1 * q₁) hq2_pos hcop_a_q2 (hq2_t ▸ hq2_adm_t)
    have hmod1 : (t.2.1 * q₂) % q₁ = ((t.2.1 % q₁) * q₂) % q₁ := by simp [Nat.mul_mod]
    rw [G_gauss_mod q₁ _ _ hq1_pos hmod1]
    dsimp only [proj]
    have hnn := sq_nonneg ‖G_gauss q₁ ((t.2.1 % q₁) * q₂) / (Nat.totient q₁ : ℂ)‖
    nlinarith
  have hsum_target : (∑ p ∈ Target, ‖G_gauss p.1 (p.2 * q₂) / (Nat.totient p.1 : ℂ)‖ ^ 2) =
      (2 : ℝ) ^ d.primeFactors.card * (d : ℝ) / (Nat.totient d : ℝ) := by
    dsimp only [Target]
    rw [Finset.sum_biUnion]
    · have h1 : (∑ q₁ ∈ d.divisors.filter Squarefree,
          ∑ p ∈ (redRes q₁).image (fun a₁ => (q₁, a₁)),
            ‖G_gauss p.1 (p.2 * q₂) / (Nat.totient p.1 : ℂ)‖ ^ 2) =
          ∑ q₁ ∈ d.divisors.filter Squarefree, ∑ a₁ ∈ redRes q₁,
            ‖G_gauss q₁ (a₁ * q₂) / (Nat.totient q₁ : ℂ)‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun q₁ _ => ?_)
        rw [Finset.sum_image (fun a₁ _ a₂ _ h => (Prod.mk.inj h).2)]
      rw [h1]
      exact sum_divisors_G_gauss_sq_odd hd hodd hcop_q2_d
    · intro q₁ _ q₂' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc (1 / (d : ℝ)) * ∑ t ∈ Fiber, ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2
      ≤ (1 / (d : ℝ)) * ∑ t ∈ Fiber,
          (C_G * (q₂ : ℝ) ^ (-(3 : ℝ) / 4)) *
            ‖G_gauss (proj t).1 ((proj t).2 * q₂) / (Nat.totient (proj t).1 : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (1 / (d : ℝ)) * (C_G * (q₂ : ℝ) ^ (-(3 : ℝ) / 4)) *
          ∑ t ∈ Fiber, ‖G_gauss (proj t).1 ((proj t).2 * q₂) / (Nat.totient (proj t).1 : ℂ)‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ = (1 / (d : ℝ)) * (C_G * (q₂ : ℝ) ^ (-(3 : ℝ) / 4)) *
          ∑ p ∈ Fiber.image proj, ‖G_gauss p.1 (p.2 * q₂) / (Nat.totient p.1 : ℂ)‖ ^ 2 := by
        congr 1
        exact (Finset.sum_image (f := fun p : ℕ × ℕ =>
          ‖G_gauss p.1 (p.2 * q₂) / (Nat.totient p.1 : ℂ)‖ ^ 2)
          (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ (1 / (d : ℝ)) * (C_G * (q₂ : ℝ) ^ (-(3 : ℝ) / 4)) *
          ∑ p ∈ Target, ‖G_gauss p.1 (p.2 * q₂) / (Nat.totient p.1 : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => by obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp; exact hmaps t ht)
            (fun _ _ _ => sq_nonneg _)) (by positivity)
    _ = (1 / (d : ℝ)) * (C_G * (q₂ : ℝ) ^ (-(3 : ℝ) / 4)) *
          ((2 : ℝ) ^ d.primeFactors.card * (d : ℝ) / (Nat.totient d : ℝ)) := by rw [hsum_target]
    _ = C_G * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) * (q₂ : ℝ) ^ (-(3 : ℝ) / 4) := by
        field_simp [hd_pos.ne']

/-! ## Master Divisor-Sum Upper Bound -/

set_option maxHeartbeats 800000 in
theorem master_divisor_sum_bound (hGRH : GRH)
    {g₁ : ℕ} (hg₁25 : 25 ≤ g₁)
    (hg₁_prop : ∀ g : ℕ, g₁ ≤ g →
      10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) ∧
      8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
      (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000)) :
    ∃ C_div_m : ℝ, 0 < C_div_m ∧
      ∀ g b : ℕ, g₁ ≤ g → b < g →
        ∃ k₂ : ℕ, 20 ≤ k₂ ∧ ∀ k : ℕ, k₂ ≤ k →
          let N := g ^ k
          let P := Nat.sqrt N
          let D := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000))
          let Q₀ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256))
          ∀ (𝒟 : Finset ℕ), (∀ d ∈ 𝒟, 1 ≤ d ∧ d ≤ D ∧ Odd d) →
            ∀ (W : ℝ), 0 ≤ W →
              (∀ q' ∈ Finset.Icc 2 (Q₀ * D),
                (∑ d ∈ 𝒟, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
                  ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
                W * (q' : ℝ) ^ (-(1 : ℝ) / 2)) →
              (∑ d ∈ 𝒟, repLambda P (topBoxDiv g b k d)) ≤
                C_div_m * ((topBox g b k).card : ℝ) *
                  ((∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
                    (g : ℝ) ^ ((1 : ℝ) / 50) * W + (N : ℝ) ^ (-(1 : ℝ) / 10000)) := by
  obtain ⟨C_err, N₀, hCerr_pos, hN0_ge, hdecomp⟩ := circle_decomp_topBoxDiv hGRH
  obtain ⟨C_G, hCG_pos, hCG⟩ := norm_G_gauss_div_totient_sq_le
  let C_div_m : ℝ := 40 * C_G + 2
  refine ⟨C_div_m, by positivity, fun g b hg hb => ?_⟩
  have hg25 : 25 ≤ g := hg₁25.trans hg
  have hg_props := hg₁_prop g hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  -- Choose k₂ large enough so all power-saving errors are absorbed into N^(-1/10000)
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      20 ≤ k ∧
      N₀ ≤ g ^ k ∧
      Nat.log g ((2 * (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) *
        Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)))) ^ 2) + 1 ≤ k / 4 ∧
      C_err * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 8000) * (2 * (g : ℝ) / ((g : ℝ) - 1)) ≤
        ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) ∧
      ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000) *
        (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) ^ 2 *
        (4 * ((g ^ (k / 4) : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) ≤
        ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) := by
    have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
    have h_N0 : ∀ᶠ k : ℕ in atTop, N₀ ≤ g ^ k := by
      filter_upwards [htend_gk.eventually_ge_atTop (N₀ : ℝ)] with k hk; exact_mod_cast hk
    have h_log : ∀ᶠ k : ℕ in atTop,
        Nat.log g ((2 * (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) *
          Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)))) ^ 2) + 1 ≤ k / 4 := by
      filter_upwards [Filter.eventually_ge_atTop 200] with k hk
      set N := g ^ k
      have hfl1 : (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 256) := Nat.floor_le (by positivity)
      have hfl2 : (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000)) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8000) := Nat.floor_le (by positivity)
      have hprod : ((Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) * (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000)) : ℝ)) ≤
          (N : ℝ) ^ ((1 : ℝ) / 200) := by
        have h1 := mul_le_mul hfl1 hfl2 (Nat.cast_nonneg _) (by positivity)
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (N : ℝ))] at h1
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.one_le_pow k g (by omega)) (by norm_num))
      have hsq : ((2 * (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) *
          Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000)))) ^ 2 : ℝ) < ((g ^ (k / 4 - 1) : ℕ) : ℝ) := by
        have h1 : (2 * ((Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) *
            (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000)) : ℝ))) ^ 2 ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 100) := by
          calc (2 * ((Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) *
                (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000)) : ℝ))) ^ 2
              ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
            _ = 4 * ((N : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 := by ring
            _ = 4 * (N : ℝ) ^ ((1 : ℝ) / 100) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
        have h4g : (4 : ℝ) < (g : ℝ) ^ (1 : ℕ) := by norm_num; exact_mod_cast (show 4 < g by omega)
        have hN100 : (N : ℝ) ^ ((1 : ℝ) / 100) = (g : ℝ) ^ ((k : ℝ) / 100) := by
          dsimp only [N]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]; congr 1; ring
        have h2 : (g : ℝ) ^ ((k : ℝ) / 100 + 1) ≤ (g : ℝ) ^ ((k / 4 - 1 : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hg_gt1.le ?_
          have hnat : k + 200 ≤ 100 * (k / 4 - 1) := by omega
          have hR : (k : ℝ) + 200 ≤ 100 * ((k / 4 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        conv_rhs => rw [Nat.cast_pow, ← Real.rpow_natCast]
        calc ((2 * (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) *
              Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000)))) ^ 2 : ℝ)
            ≤ 4 * (g : ℝ) ^ ((k : ℝ) / 100) := by rw [← hN100]; exact_mod_cast h1
          _ < (g : ℝ) ^ (1 : ℕ) * (g : ℝ) ^ ((k : ℝ) / 100) := mul_lt_mul_of_pos_right h4g (by positivity)
          _ = (g : ℝ) ^ ((k : ℝ) / 100 + 1) := by rw [pow_one, mul_comm, Real.rpow_add hg_pos, Real.rpow_one]
          _ ≤ (g : ℝ) ^ ((k / 4 - 1 : ℕ) : ℝ) := h2
      have hnat_lt : (2 * (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) *
          Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000)))) ^ 2 < g ^ (k / 4 - 1) := by exact_mod_cast hsq
      have hlog_lt : Nat.log g ((2 * (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) *
          Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000)))) ^ 2) < k / 4 - 1 := by
        by_cases hz : (2 * (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) *
            Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000)))) ^ 2 = 0
        · rw [hz, Nat.log_zero_right]; omega
        · exact (Nat.log_lt_iff_lt_pow (by omega) hz).mpr hnat_lt
      omega
    have h_e1 : ∀ᶠ k : ℕ in atTop,
        C_err * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 8000) * (2 * (g : ℝ) / ((g : ℝ) - 1)) ≤
          ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) := by
      have ht : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 40000)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40000)).comp htend_gk
      let K := C_err * (2 * (g : ℝ) / ((g : ℝ) - 1))
      filter_upwards [ht.eventually_ge_atTop (max 1 K)] with k hk
      have hNpos : (0 : ℝ) < ((g ^ k : ℕ) : ℝ) := by positivity
      have hkK : K ≤ ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 40000) := (le_max_right 1 K).trans hk
      have hexp : ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 8000) * ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 40000) =
          ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc C_err * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 8000) * (2 * (g : ℝ) / ((g : ℝ) - 1))
          = K * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 8000) := by dsimp only [K]; ring
        _ ≤ ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 40000) * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 8000) :=
            mul_le_mul_of_nonneg_right hkK (by positivity)
        _ = ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) := by rw [mul_comm, hexp]
    have h_e2 : ∀ᶠ k : ℕ in atTop,
        ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000) *
          (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) ^ 2 *
          (4 * ((g ^ (k / 4) : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) ≤
          ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) := by
      have ht : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp htend_gk
      filter_upwards [Filter.eventually_ge_atTop 20, ht.eventually_ge_atTop (4 * Real.sqrt (g : ℝ))] with k hk hkbig
      set N := g ^ k
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_pow k g (by omega)
      have hQ02 : (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 128) := by
        calc (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) ^ 2
            ≤ ((N : ℝ) ^ ((1 : ℝ) / 256)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
          _ = (N : ℝ) ^ ((1 : ℝ) / 128) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]; norm_num
      have hgr : ((g ^ (k / 4) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        dsimp only [N]
        rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hg_gt1.le ?_
        have : 4 * (k / 4) ≤ k := by omega
        have hR : 4 * ((k / 4 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hsqrt : Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (g : ℝ) := by
        have hk_eq : N = g ^ (k - 1) * g := by dsimp only [N]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [← Real.sqrt_eq_rpow, hk_eq, Nat.cast_mul, Real.sqrt_mul (by positivity)]
        field_simp [(Real.sqrt_pos.mpr hg_pos).ne']
      rw [hsqrt]
      have hcomb : (N : ℝ) ^ ((1 : ℝ) / 8000) * (N : ℝ) ^ ((1 : ℝ) / 128) *
          (4 * (N : ℝ) ^ ((1 : ℝ) / 4) / ((N : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (g : ℝ))) ≤
          (N : ℝ) ^ (-(1 : ℝ) / 10000) := by
        have heq : (N : ℝ) ^ ((1 : ℝ) / 8000) * (N : ℝ) ^ ((1 : ℝ) / 128) *
            (4 * (N : ℝ) ^ ((1 : ℝ) / 4) / ((N : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (g : ℝ))) =
            4 * Real.sqrt (g : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 8000 + (1 : ℝ) / 128 + (1 : ℝ) / 4 - (1 : ℝ) / 2) := by
          have h1 : (N : ℝ) ^ ((1 : ℝ) / 8000) * (N : ℝ) ^ ((1 : ℝ) / 128) * (N : ℝ) ^ ((1 : ℝ) / 4) /
              (N : ℝ) ^ ((1 : ℝ) / 2) =
              (N : ℝ) ^ ((1 : ℝ) / 8000 + (1 : ℝ) / 128 + (1 : ℝ) / 4 - (1 : ℝ) / 2) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_sub hNpos]
          rw [← h1]
          field_simp [(Real.sqrt_pos.mpr hg_pos).ne', (Real.rpow_pos_of_pos hNpos _).ne']
        rw [heq]
        have hstep : 4 * Real.sqrt (g : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 8000 + (1 : ℝ) / 128 + (1 : ℝ) / 4 - (1 : ℝ) / 2) ≤
            (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8000 + (1 : ℝ) / 128 + (1 : ℝ) / 4 - (1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hkbig (by positivity)
        rw [← Real.rpow_add hNpos] at hstep
        exact hstep.trans (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num))
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hQ02 (by positivity)) ?_ (by positivity) (by positivity)).trans hcomb
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgr (by norm_num)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 20, h_N0, h_log, h_e1, h_e2] with k h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp hk_ev
  refine ⟨k₂, (hk₂ k₂ le_rfl).1, fun k hk => ?_⟩
  dsimp only
  obtain ⟨hk20, hN0_le, hlog_le, he1, he2⟩ := hk₂ k hk
  set N : ℕ := g ^ k
  set P : ℕ := Nat.sqrt N
  set D : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 8000))
  set Q₀ : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256))
  set r : ℕ := k / 4
  intro 𝒟 h𝒟 W hW hW_bound
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_pow k g (by omega)
  have hcard_fac : ((topBox g b (k - r)).card : ℝ) * ((g : ℝ) - 1) ^ r = ((topBox g b k).card : ℝ) := by
    have hnat : (topBox g b (k - r)).card * (g - 1) ^ r = (topBox g b k).card := by
      rw [card_topBox (by omega) hb (by omega), card_topBox (by omega) hb (by omega)]
      have : k - r - 1 + r = k - 1 := by omega
      rw [mul_assoc, ← pow_add, this]
    have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast, ← Nat.cast_pow, ← Nat.cast_mul, hnat]
  have hcard_mul : ((g : ℝ) - 1) ^ k ≤ (2 * (g : ℝ) / ((g : ℝ) - 1)) * ((topBox g b k).card : ℝ) := by
    rw [card_topBox (by omega) hb (by omega), Nat.cast_mul, Nat.cast_pow]
    have htd : ((g : ℝ) - 1) / 2 ≤ ((topDigitSet g b).card : ℝ) := by
      have h1 : g - 2 ≤ (topDigitSet g b).card := card_topDigitSet_ge (by omega) hb
      have h1R : ((g - 2 : ℕ) : ℝ) ≤ ((topDigitSet g b).card : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at h1R
      have hg25R : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
      linarith
    have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    have hpow : ((g : ℝ) - 1) ^ k = ((g : ℝ) - 1) * ((g : ℝ) - 1) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpow]
    have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
      have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
      linarith
    have h1 : (g : ℝ) - 1 ≤ (2 * (g : ℝ) / ((g : ℝ) - 1)) * ((topDigitSet g b).card : ℝ) := by
      rw [mul_comm, ← mul_div_assoc, le_div_iff₀ hg1_pos]
      have : ((g : ℝ) - 1) ≤ (g : ℝ) := by linarith
      nlinarith
    have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hg1_pos.le (k - 1))
    linarith
  -- Step 1: Bound per-d repLambda P (topBoxDiv g b k d)
  have hper_d : ∀ d ∈ 𝒟,
      repLambda P (topBoxDiv g b k d) ≤
        2 * C_G * ((topBox g b k).card : ℝ) * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
        2 * C_G * ((topBox g b (k - r)).card : ℝ) *
          (∑ q' ∈ Finset.Icc 2 (Q₀ * D),
            ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
              ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
              ∑ a' ∈ redRes q', ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖) +
        ((Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) +
          C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1))) *
            ((topBox g b k).card : ℝ) := by
    intro d hd
    obtain ⟨hd1, hdD, hodd⟩ := h𝒟 d hd
    have hdec := hdecomp g b k d (by omega) hb (by omega) hd1 hN0_le
    dsimp only at hdec
    -- Circle error bound for single d: ≤ C_err * N^(-1/4000) * (2g/(g-1)) * |topBox|
    have hcerr_d : C_err * (N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k ≤
        C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1)) * ((topBox g b k).card : ℝ) := by
      have h8 : (8 + Real.log (g : ℝ)) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 16000) := by
        calc (8 + Real.log (g : ℝ)) ^ k
            ≤ ((g : ℝ) ^ ((1 : ℝ) / 16000)) ^ k :=
              pow_le_pow_left₀ (by linarith [Real.log_nonneg hg_gt1.le]) hg_props.2.1 k
          _ = (N : ℝ) ^ ((1 : ℝ) / 16000) := by
              dsimp only [N]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul hg_pos.le]; congr 1; ring
      have hgg1 : (N : ℝ) / ((g : ℝ) - 1) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 16000) := by
        have h1 : (N : ℝ) / ((g : ℝ) - 1) ^ k = ((g : ℝ) / ((g : ℝ) - 1)) ^ k := by
          dsimp only [N]; rw [Nat.cast_pow, div_pow]
        rw [h1]
        calc ((g : ℝ) / ((g : ℝ) - 1)) ^ k
            ≤ ((g : ℝ) ^ ((1 : ℝ) / 16000)) ^ k :=
              pow_le_pow_left₀ (by positivity) hg_props.2.2 k
          _ = (N : ℝ) ^ ((1 : ℝ) / 16000) := by
              dsimp only [N]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul hg_pos.le]; congr 1; ring
      have hN_le : (N : ℝ) ≤ ((g : ℝ) - 1) ^ k * (N : ℝ) ^ ((1 : ℝ) / 16000) := by
        have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
          have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
          linarith
        rwa [div_le_iff₀ (pow_pos hg1_pos k), mul_comm] at hgg1
      have hratio : (N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k ≤
          ((g : ℝ) - 1) ^ k * (N : ℝ) ^ (-(1 : ℝ) / 4000) := by
        have hexp_le : (N : ℝ) ^ ((1999 : ℝ) / 2000) * (N : ℝ) ^ ((1 : ℝ) / 16000) ≤
            (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 8000) := by
          rw [← Real.rpow_add hNpos]
          conv_rhs => lhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        have hcomb : (N : ℝ) ^ ((1 : ℝ) / 16000) * (N : ℝ) ^ (-(3 : ℝ) / 8000) ≤
            (N : ℝ) ^ (-(1 : ℝ) / 4000) := by
          rw [← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        calc (N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k
            ≤ (N : ℝ) ^ ((1999 : ℝ) / 2000) * (N : ℝ) ^ ((1 : ℝ) / 16000) :=
              mul_le_mul_of_nonneg_left h8 (by positivity)
          _ ≤ (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 8000) := hexp_le
          _ ≤ (((g : ℝ) - 1) ^ k * (N : ℝ) ^ ((1 : ℝ) / 16000)) * (N : ℝ) ^ (-(3 : ℝ) / 8000) :=
              mul_le_mul_of_nonneg_right hN_le (by positivity)
          _ = ((g : ℝ) - 1) ^ k * ((N : ℝ) ^ ((1 : ℝ) / 16000) * (N : ℝ) ^ (-(3 : ℝ) / 8000)) := by ring
          _ ≤ ((g : ℝ) - 1) ^ k * (N : ℝ) ^ (-(1 : ℝ) / 4000) :=
              mul_le_mul_of_nonneg_left hcomb (by
                have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
                have hgm : (0 : ℝ) ≤ (g : ℝ) - 1 := by linarith
                positivity)
      calc C_err * (N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k
          = C_err * ((N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k) := by ring
        _ ≤ C_err * (((g : ℝ) - 1) ^ k * (N : ℝ) ^ (-(1 : ℝ) / 4000)) :=
            mul_le_mul_of_nonneg_left hratio hCerr_pos.le
        _ ≤ C_err * (((2 * (g : ℝ) / ((g : ℝ) - 1)) * ((topBox g b k).card : ℝ)) *
              (N : ℝ) ^ (-(1 : ℝ) / 4000)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_mul (by positivity)) hCerr_pos.le
        _ = C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1)) *
              ((topBox g b k).card : ℝ) := by ring
    -- Expand 1_{d ∣ n} = (1/d) ∑_{r ∈ range d} e(-r n / d) in the small major-arc sum!
    set I_small : ℂ := ∑ q ∈ (Finset.Icc 1 Q₀).filter IsAdm, ∑ a ∈ redRes q,
      (G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
        ∑ n ∈ topBoxDiv g b k d, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ)))
    set Triples : Finset (ℕ × ℕ × ℕ) :=
      ((Finset.Icc 1 Q₀).filter IsAdm).biUnion (fun q =>
        (redRes q).biUnion (fun a => (Finset.range d).image (fun r0 => (q, a, r0))))
    have hI_expand : I_small =
        ((d : ℂ))⁻¹ * ∑ t ∈ Triples,
          (G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)) ^ 2 *
            ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) *
              ePhase (-((t.2.1 : ℝ) * (n : ℝ) / (t.1 : ℝ) + (t.2.2 : ℝ) * (n : ℝ) / (d : ℝ))) := by
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      -- First rewrite sum over Triples as nested sum over q, a, r0
      have hT_sum : (∑ t ∈ Triples,
          (G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)) ^ 2 *
            ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) *
              ePhase (-((t.2.1 : ℝ) * (n : ℝ) / (t.1 : ℝ) + (t.2.2 : ℝ) * (n : ℝ) / (d : ℝ)))) =
          ∑ q ∈ (Finset.Icc 1 Q₀).filter IsAdm, ∑ a ∈ redRes q, ∑ r0 ∈ Finset.range d,
            (G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
              ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) *
                ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ) + (r0 : ℝ) * (n : ℝ) / (d : ℝ))) := by
        dsimp only [Triples]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_image (fun r1 _ r2 _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]
          · intro a1 _ a2 _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro t ht1 ht2
            obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp ht1
            obtain ⟨r2, _, h2⟩ := Finset.mem_image.mp ht2
            exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
        · intro q1 _ q2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro t ht1 ht2
          obtain ⟨a1, _, ht1'⟩ := Finset.mem_biUnion.mp ht1
          obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp ht1'
          obtain ⟨a2, _, ht2'⟩ := Finset.mem_biUnion.mp ht2
          obtain ⟨r2, _, h2⟩ := Finset.mem_image.mp ht2'
          exact hne (Prod.mk.inj h2).1.symm
      rw [hT_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.mul_sum, mul_left_comm]
      congr 1
      unfold topBoxDiv
      rw [Finset.sum_filter, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have hinner : (∑ r0 ∈ Finset.range d, ((cKernel N n : ℝ) : ℂ) *
          ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ) + (r0 : ℝ) * (n : ℝ) / (d : ℝ)))) =
          ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ))) *
            ∑ r0 ∈ Finset.range d, ePhase (-((r0 : ℝ) * (n : ℝ) / (d : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r0 _ => ?_)
        rw [mul_assoc, ← ePhase_add]; congr 2; ring
      rw [hinner, sum_ePhase_div_eq d n hd1]
      by_cases hdv : d ∣ n
      · simp only [hdv, ite_true]
        rw [← mul_assoc, mul_comm ((d : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
      · simp [hdv]
    -- Group Triples by reduceFrac t.1 t.2.1 d t.2.2 ∈ TargetFrac := {(1, 0)} ∪ {(q', a') : 2 ≤ q' ≤ Q₀*D, a' ∈ redRes q'}
    let TargetFrac : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 (Q₀ * D)).biUnion (fun q' => (redRes q').image (fun a' => (q', a')))
    have hmaps_F : ∀ t ∈ Triples, reduceFrac t.1 t.2.1 d t.2.2 ∈ TargetFrac := by
      intro t ht
      obtain ⟨q, hq, ht1⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨a, ha, ht2⟩ := Finset.mem_biUnion.mp ht1
      obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp ht2
      obtain ⟨hqI, hadm⟩ := Finset.mem_filter.mp hq
      have hsp := reduceFrac_spec (Finset.mem_Icc.mp hqI).1 hadm ha hd1 hodd (Finset.mem_range.mp hr0)
      have hq'le : (reduceFrac q a d r0).1 ≤ Q₀ * D :=
        hsp.2.1.trans (Nat.mul_le_mul (Finset.mem_Icc.mp hqI).2 hdD)
      exact Finset.mem_biUnion.mpr ⟨(reduceFrac q a d r0).1,
        Finset.mem_Icc.mpr ⟨hsp.1, hq'le⟩,
        Finset.mem_image.mpr ⟨(reduceFrac q a d r0).2, hsp.2.2.1, rfl⟩⟩
    have hI_norm : ‖I_small‖ ≤
        (1 / (d : ℝ)) * ∑ x ∈ TargetFrac,
          (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = x),
            ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) *
          ‖∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((x.2 : ℝ) * (n : ℝ) / (x.1 : ℝ)))‖ := by
      rw [hI_expand, norm_mul, norm_inv, Complex.norm_natCast, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hgroup := (Finset.sum_fiberwise_of_maps_to hmaps_F
        (f := fun t => (G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)) ^ 2 *
          ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) *
            ePhase (-((t.2.1 : ℝ) * (n : ℝ) / (t.1 : ℝ) + (t.2.2 : ℝ) * (n : ℝ) / (d : ℝ))))).symm
      rw [hgroup]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t ht => ?_))
      obtain ⟨htT, hred⟩ := Finset.mem_filter.mp ht
      obtain ⟨q, hq, ht1⟩ := Finset.mem_biUnion.mp htT
      obtain ⟨a, ha, ht2⟩ := Finset.mem_biUnion.mp ht1
      obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp ht2
      obtain ⟨hqI, hadm⟩ := Finset.mem_filter.mp hq
      have hsp := reduceFrac_spec (Finset.mem_Icc.mp hqI).1 hadm ha hd1 hodd (Finset.mem_range.mp hr0)
      rw [hred] at hsp
      rw [norm_mul, norm_pow]
      have hph : (∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) *
          ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ) + (r0 : ℝ) * (n : ℝ) / (d : ℝ)))) =
          ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((x.2 : ℝ) * (n : ℝ) / (x.1 : ℝ))) :=
        Finset.sum_congr rfl (fun n _ => by rw [hsp.2.2.2.2 n])
      rw [hph]
    -- Split TargetFrac into q' = 1 and 2 ≤ q' ≤ Q₀ * D
    have hTarget_sum : (1 / (d : ℝ)) * ∑ x ∈ TargetFrac,
          (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = x),
            ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) *
          ‖∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((x.2 : ℝ) * (n : ℝ) / (x.1 : ℝ)))‖ ≤
        2 * C_G * ((topBox g b k).card : ℝ) * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
        2 * C_G * ((topBox g b (k - r)).card : ℝ) *
          (∑ q' ∈ Finset.Icc 2 (Q₀ * D),
            ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
              ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
              ∑ a' ∈ redRes q', ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖) +
        (Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) *
          ((topBox g b k).card : ℝ) := by
      have hQ0D_ge1 : 1 ≤ Q₀ * D := by
        have h1 : 1 ≤ Q₀ := (Nat.le_floor_iff (by positivity)).mpr
          (by simpa using Real.one_le_rpow hNge1 (by norm_num : (0 : ℝ) ≤ 1 / 256))
        exact Nat.mul_pos h1 (by omega)
      have hIcc_split : Finset.Icc 1 (Q₀ * D) = insert 1 (Finset.Icc 2 (Q₀ * D)) := by
        ext q'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hTF_eq : (∑ x ∈ TargetFrac,
          (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = x),
            ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) *
          ‖∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((x.2 : ℝ) * (n : ℝ) / (x.1 : ℝ)))‖) =
          ∑ q' ∈ Finset.Icc 1 (Q₀ * D), ∑ a' ∈ redRes q',
            (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
              ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) *
            ‖∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a' : ℝ) * (n : ℝ) / (q' : ℝ)))‖ := by
        dsimp only [TargetFrac]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl (fun q' _ => ?_)
          rw [Finset.sum_image (fun a1 _ a2 _ h => (Prod.mk.inj h).2)]
        · intro q1 _ q2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨a2, _, h2⟩ := Finset.mem_image.mp hx2
          exact hne (Prod.mk.inj h2).1.symm
      rw [hTF_eq, hIcc_split, Finset.sum_insert (by simp), mul_add]
      -- Term q' = 1: redRes 1 = {0}, ‖∑ cKernel‖ ≤ 2 |topBox|, fiber bound gives C_G * 2^ω(d) / φ(d) * 1
      have hq1_part : (1 / (d : ℝ)) *
          (∑ a' ∈ redRes 1,
            (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (1, a')),
              ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) *
            ‖∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a' : ℝ) * (n : ℝ) / (1 : ℝ)))‖) ≤
          2 * C_G * ((topBox g b k).card : ℝ) * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) := by
        have hred1 : redRes 1 = {0} := by decide
        rw [hred1, Finset.sum_singleton, ← mul_assoc]
        have hfib1 := sum_fiber_G_gauss_sq_le hCG_pos hCG (Q₀ := Q₀) (q' := 1) (a' := 0) hd1 hodd
        have h1div : (1 / Nat.gcd 1 d : ℕ) = 1 := by simp
        rw [h1div, Nat.cast_one, Real.one_rpow, mul_one] at hfib1
        have hcK_le : ‖∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((0 : ℝ) * (n : ℝ) / (1 : ℝ)))‖ ≤
            2 * ((topBox g b k).card : ℝ) := by
          calc ‖∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((0 : ℝ) * (n : ℝ) / (1 : ℝ)))‖
              ≤ ∑ n ∈ topBox g b k, ‖((cKernel N n : ℝ) : ℂ) * ePhase (-((0 : ℝ) * (n : ℝ) / (1 : ℝ)))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _n ∈ topBox g b k, (2 : ℝ) := by
                refine Finset.sum_le_sum (fun n hn => ?_)
                obtain ⟨hlo, hhi, _⟩ := (mem_topBox_iff (by omega) (by omega)).mp hn
                rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (cKernel_nonneg N n)]
                exact cKernel_upper ((Nat.one_le_pow (k - 1) g (by omega)).trans hlo) hhi.le
            _ = 2 * ((topBox g b k).card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
        have hmul := mul_le_mul hfib1 hcK_le (norm_nonneg _) (by positivity)
        linarith
      -- Term 2 ≤ q' ≤ Q₀ * D: split cKernel sum into main F_low part + variation part!
      have hq2_part : (1 / (d : ℝ)) *
          (∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
            (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
              ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) *
            ‖∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a' : ℝ) * (n : ℝ) / (q' : ℝ)))‖) ≤
          2 * C_G * ((topBox g b (k - r)).card : ℝ) *
            (∑ q' ∈ Finset.Icc 2 (Q₀ * D),
              ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
                ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
                ∑ a' ∈ redRes q', ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖) +
          (Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) *
            ((topBox g b k).card : ℝ) := by
        set V_err : ℝ := 4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ)
        have hsplit_each : ∀ q' ∈ Finset.Icc 2 (Q₀ * D), ∀ a' ∈ redRes q',
            ‖∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a' : ℝ) * (n : ℝ) / (q' : ℝ)))‖ ≤
              2 * ((topBox g b (k - r)).card : ℝ) *
                ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖ + V_err := by
          intro q' _ a' _
          have h := sum_cKernel_topBox_split_le (k := k) (r := r) (by omega) hb (by omega) (by omega) ((a' : ℝ) / (q' : ℝ))
          have harg : (∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a' : ℝ) * (n : ℝ) / (q' : ℝ)))) =
              ∑ n ∈ topBox g b k, ((cKernel (g ^ k) n : ℝ) : ℂ) * ePhase (-(((a' : ℝ) / (q' : ℝ)) * (n : ℝ))) :=
            Finset.sum_congr rfl (fun n _ => by congr 2; ring)
          rwa [harg]
        -- Total sum of ‖G/φ‖^2 over ALL t ∈ Triples is ≤ d * Q₀^2 (since each term ≤ 1 and |Triples| ≤ d * Q₀^2)!
        have hT_var : (1 / (d : ℝ)) *
            (∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
              (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) * V_err) ≤
            (Q₀ : ℝ) ^ 2 * V_err := by
          have h1 : (∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
              (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2)) ≤
              ∑ t ∈ Triples, ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2 := by
            have hle_TF : (∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
                ∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                  ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) ≤
                ∑ x ∈ TargetFrac, ∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = x),
                  ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2 := by
              have hrew : (∑ x ∈ TargetFrac,
                  ∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = x),
                    ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) =
                  ∑ q' ∈ Finset.Icc 1 (Q₀ * D), ∑ a' ∈ redRes q',
                    ∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                      ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2 := by
                dsimp only [TargetFrac]
                rw [Finset.sum_biUnion]
                · refine Finset.sum_congr rfl (fun q' _ => ?_)
                  rw [Finset.sum_image (fun a1 _ a2 _ h => (Prod.mk.inj h).2)]
                · intro q1 _ q2 _ hne
                  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                  intro x hx1 hx2
                  obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp hx1
                  obtain ⟨a2, _, h2⟩ := Finset.mem_image.mp hx2
                  exact hne (Prod.mk.inj h2).1.symm
              rw [hrew]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
                (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
            rw [Finset.sum_fiberwise_of_maps_to hmaps_F] at hle_TF
            exact hle_TF
          have h2 : (∑ t ∈ Triples, ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) ≤ (d : ℝ) * (Q₀ : ℝ) ^ 2 := by
            have hle1 : ∀ t ∈ Triples, ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2 ≤ 1 := by
              intro t ht
              obtain ⟨q, hq, ht1⟩ := Finset.mem_biUnion.mp ht
              obtain ⟨a, _, ht2⟩ := Finset.mem_biUnion.mp ht1
              obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp ht2
              have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
              rw [norm_div, Complex.norm_natCast]
              have hG_le : ‖G_gauss q a‖ ≤ (Nat.totient q : ℝ) := by
                rw [G_gauss_eq_sum_redRes]
                calc ‖∑ r ∈ redRes q, ePhase _‖ ≤ ∑ r ∈ redRes q, ‖ePhase _‖ := norm_sum_le _ _
                  _ = (Nat.totient q : ℝ) := by simp [norm_ePhase, card_redRes]
              have hphi : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
              have hdiv : ‖G_gauss q a‖ / (Nat.totient q : ℝ) ≤ 1 := (div_le_one hphi).mpr hG_le
              nlinarith [div_nonneg (norm_nonneg (G_gauss q a)) hphi.le]
            have hcard_T : Triples.card ≤ d * Q₀ ^ 2 := by
              dsimp only [Triples]
              calc Triples.card
                  ≤ ∑ q ∈ (Finset.Icc 1 Q₀).filter IsAdm,
                      ((redRes q).biUnion (fun a => (Finset.range d).image (fun r0 => (q, a, r0)))).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ q ∈ (Finset.Icc 1 Q₀).filter IsAdm, ∑ _a ∈ redRes q, d := by
                    refine Finset.sum_le_sum (fun q _ => Finset.card_biUnion_le.trans ?_)
                    refine Finset.sum_le_sum (fun a _ => Finset.card_image_le.trans_eq (Finset.card_range d))
                _ ≤ ∑ q ∈ Finset.Icc 1 Q₀, d * Q₀ := by
                    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      (fun _ _ _ => Nat.zero_le _)).trans (Finset.sum_le_sum (fun q hq => ?_))
                    simp only [Finset.sum_const, card_redRes, smul_eq_mul]
                    have hqQ0 : Nat.totient q ≤ Q₀ := (Nat.totient_le q).trans (Finset.mem_Icc.mp hq).2
                    rw [mul_comm]; exact Nat.mul_le_mul_left d hqQ0
                _ = d * Q₀ ^ 2 := by simp [Nat.card_Icc, sq]; ring
            calc (∑ t ∈ Triples, ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2)
                ≤ ∑ _t ∈ Triples, (1 : ℝ) := Finset.sum_le_sum hle1
              _ = (Triples.card : ℝ) := by simp
              _ ≤ (d : ℝ) * (Q₀ : ℝ) ^ 2 := by exact_mod_cast hcard_T
          have hpull : (∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
              (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) * V_err) =
              (∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
                ∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                  ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) * V_err := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun q' _ => (Finset.sum_mul _ _ _).symm)
          rw [hpull]
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          calc (1 / (d : ℝ)) *
                ((∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
                  ∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                    ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) * V_err)
              ≤ (1 / (d : ℝ)) * (((d : ℝ) * (Q₀ : ℝ) ^ 2) * V_err) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)) (by positivity)
            _ = (Q₀ : ℝ) ^ 2 * V_err := by field_simp [hd_pos.ne']
        have hmain_part : (1 / (d : ℝ)) *
            (∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
              (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) *
              (2 * ((topBox g b (k - r)).card : ℝ) *
                ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖)) ≤
            2 * C_G * ((topBox g b (k - r)).card : ℝ) *
              (∑ q' ∈ Finset.Icc 2 (Q₀ * D),
                ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
                  ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
                  ∑ a' ∈ redRes q', ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum (fun q' _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum (fun a' _ => ?_)
          have hfib := sum_fiber_G_gauss_sq_le hCG_pos hCG (Q₀ := Q₀) (q' := q') (a' := a') hd1 hodd
          have hnn : 0 ≤ 2 * ((topBox g b (k - r)).card : ℝ) *
              ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖ := by positivity
          have hmul := mul_le_mul_of_nonneg_right hfib hnn
          linarith
        have hdist : (1 / (d : ℝ)) *
            (∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
              (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) *
              ‖∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a' : ℝ) * (n : ℝ) / (q' : ℝ)))‖) ≤
            (1 / (d : ℝ)) *
              (∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
                (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                  ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) *
                (2 * ((topBox g b (k - r)).card : ℝ) *
                  ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖)) +
            (1 / (d : ℝ)) *
              (∑ q' ∈ Finset.Icc 2 (Q₀ * D), ∑ a' ∈ redRes q',
                (∑ t ∈ Triples.filter (fun t => reduceFrac t.1 t.2.1 d t.2.2 = (q', a')),
                  ‖G_gauss t.1 t.2.1 / (Nat.totient t.1 : ℂ)‖ ^ 2) * V_err) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q' hq' => ?_)) (by positivity)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun a' ha' => ?_)
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hsplit_each q' hq' a' ha')
            (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        dsimp only [V_err] at hT_var ⊢
        linarith
      linarith
    -- Combine hdec, hcerr_d, hI_norm, hTarget_sum!
    have hrep_le : repLambda P (topBoxDiv g b k d) ≤ ‖I_small‖ + ‖((repLambda P (topBoxDiv g b k d) : ℝ) : ℂ) - I_small‖ := by
      have h1 : ‖((repLambda P (topBoxDiv g b k d) : ℝ) : ℂ)‖ ≤
          ‖I_small‖ + ‖((repLambda P (topBoxDiv g b k d) : ℝ) : ℂ) - I_small‖ := by
        have := norm_add_le I_small (((repLambda P (topBoxDiv g b k d) : ℝ) : ℂ) - I_small)
        simpa [add_sub_cancel] using this
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (repLambda_nonneg P _)] at h1
      exact h1
    have hI_le : ‖I_small‖ ≤
        2 * C_G * ((topBox g b k).card : ℝ) * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
        2 * C_G * ((topBox g b (k - r)).card : ℝ) *
          (∑ q' ∈ Finset.Icc 2 (Q₀ * D),
            ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
              ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
              ∑ a' ∈ redRes q', ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖) +
        (Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) *
          ((topBox g b k).card : ℝ) := hI_norm.trans hTarget_sum
    linarith [hdec.trans hcerr_d]
  -- Step 2: Sum hper_d over d ∈ 𝒟, swap the d and q' sums, and apply dyadic_farey_F_low_bound!
  have hcard_𝒟 : (𝒟.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8000) := by
    have hsub : 𝒟 ⊆ Finset.Icc 1 D := fun d hd => Finset.mem_Icc.mpr ⟨(h𝒟 d hd).1, (h𝒟 d hd).2.1⟩
    have h1 : 𝒟.card ≤ D := (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    exact (by exact_mod_cast h1 : (𝒟.card : ℝ) ≤ (D : ℝ)).trans (Nat.floor_le (by positivity))
  have hsum_step1 : (∑ d ∈ 𝒟, repLambda P (topBoxDiv g b k d)) ≤
      2 * C_G * ((topBox g b k).card : ℝ) *
        (∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
      2 * C_G * ((topBox g b (k - r)).card : ℝ) *
        (∑ q' ∈ Finset.Icc 2 (Q₀ * D),
          (∑ d ∈ 𝒟, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) *
          ∑ a' ∈ redRes q', ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖) +
      (𝒟.card : ℝ) * ((Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) +
        C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1))) *
          ((topBox g b k).card : ℝ) := by
    have h1 := Finset.sum_le_sum hper_d
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hp1 : (∑ d ∈ 𝒟, 2 * C_G * ((topBox g b k).card : ℝ) *
        ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ))) =
        2 * C_G * ((topBox g b k).card : ℝ) *
          ∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) := (Finset.mul_sum _ _ _).symm
    have hp2 : (∑ d ∈ 𝒟, 2 * C_G * ((topBox g b (k - r)).card : ℝ) *
        (∑ q' ∈ Finset.Icc 2 (Q₀ * D),
          ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
            ∑ a' ∈ redRes q', ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖)) =
        2 * C_G * ((topBox g b (k - r)).card : ℝ) *
          (∑ q' ∈ Finset.Icc 2 (Q₀ * D),
            (∑ d ∈ 𝒟, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
              ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) *
            ∑ a' ∈ redRes q', ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun q' _ => (Finset.sum_mul _ _ _).symm)
    have hp3 : (∑ _d ∈ 𝒟,
        ((Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) +
          C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1))) *
            ((topBox g b k).card : ℝ)) =
        (𝒟.card : ℝ) * ((Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) +
          C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1))) *
            ((topBox g b k).card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hp1, hp2, hp3] at h1
    exact h1
  -- Apply dyadic_farey_F_low_bound with q_min = 2, M = Q₀ * D
  have hdy := dyadic_farey_F_low_bound (by omega) hb hg_props.1 (q_min := 2) (M := Q₀ * D) le_rfl hlog_le
    hW (fun q' => ∑ d ∈ 𝒟, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
      ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))
    (fun q' hq' => ⟨Finset.sum_nonneg (fun _ _ => by positivity), hW_bound q' hq'⟩)
  have h2neg : (2 : ℝ) ^ (-(2 : ℝ) / 5) ≤ 1 := by
    rw [show -(2 : ℝ) / 5 = -((2 : ℝ) / 5) by ring, Real.rpow_neg (by norm_num)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
  have hdy_mid : 2 * C_G * ((topBox g b (k - r)).card : ℝ) *
      (∑ q' ∈ Finset.Icc 2 (Q₀ * D),
        (∑ d ∈ 𝒟, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
          ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) *
        ∑ a' ∈ redRes q', ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖) ≤
      40 * C_G * ((topBox g b k).card : ℝ) * ((g : ℝ) ^ ((1 : ℝ) / 50) * W) := by
    calc 2 * C_G * ((topBox g b (k - r)).card : ℝ) *
          (∑ q' ∈ Finset.Icc 2 (Q₀ * D),
            (∑ d ∈ 𝒟, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
              ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) *
            ∑ a' ∈ redRes q', ‖F_set (digitBox g (digitSet g b) r) (-((a' : ℝ) / (q' : ℝ)))‖)
        ≤ 2 * C_G * ((topBox g b (k - r)).card : ℝ) *
            (20 * W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * (2 : ℝ) ^ (-(2 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ ≤ 2 * C_G * ((topBox g b (k - r)).card : ℝ) *
            (20 * W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2neg (by
              have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
              have hgm : (0 : ℝ) ≤ (g : ℝ) - 1 := by linarith
              positivity))
            (by positivity)
      _ = 40 * C_G * (((topBox g b (k - r)).card : ℝ) * ((g : ℝ) - 1) ^ r) *
            ((g : ℝ) ^ ((1 : ℝ) / 50) * W) := by ring
      _ = 40 * C_G * ((topBox g b k).card : ℝ) * ((g : ℝ) ^ ((1 : ℝ) / 50) * W) := by rw [hcard_fac]
  -- Bound the error term by 2 * |topBox| * N^(-1/10000)
  have herr_tot : (𝒟.card : ℝ) * ((Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) +
        C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1))) ≤
      2 * (N : ℝ) ^ (-(1 : ℝ) / 10000) := by
    have h1 : (𝒟.card : ℝ) * ((Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ))) ≤
        (N : ℝ) ^ (-(1 : ℝ) / 10000) := by
      calc (𝒟.card : ℝ) * ((Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)))
          ≤ (N : ℝ) ^ ((1 : ℝ) / 8000) * ((Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_𝒟 (by positivity)
        _ = (N : ℝ) ^ ((1 : ℝ) / 8000) * (Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) := by ring
        _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 10000) := he2
    have h2 : (𝒟.card : ℝ) * (C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1))) ≤
        (N : ℝ) ^ (-(1 : ℝ) / 10000) := by
      have hexp : (N : ℝ) ^ ((1 : ℝ) / 8000) * (N : ℝ) ^ (-(1 : ℝ) / 4000) = (N : ℝ) ^ (-(1 : ℝ) / 8000) := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc (𝒟.card : ℝ) * (C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1)))
          ≤ (N : ℝ) ^ ((1 : ℝ) / 8000) * (C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right hcard_𝒟 (by
              have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
              have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
              positivity)
        _ = C_err * ((N : ℝ) ^ ((1 : ℝ) / 8000) * (N : ℝ) ^ (-(1 : ℝ) / 4000)) * (2 * (g : ℝ) / ((g : ℝ) - 1)) := by ring
        _ = C_err * (N : ℝ) ^ (-(1 : ℝ) / 8000) * (2 * (g : ℝ) / ((g : ℝ) - 1)) := by rw [hexp]
        _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 10000) := he1
    linarith
  have hsum_nn : 0 ≤ ∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have herr_mul := mul_le_mul_of_nonneg_right herr_tot (Nat.cast_nonneg (topBox g b k).card)
  have hT1 : 2 * C_G * ((topBox g b k).card : ℝ) * (∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) ≤
      (40 * C_G + 2) * ((topBox g b k).card : ℝ) * (∑ d ∈ 𝒟, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hsum_nn
  have hT2 : 40 * C_G * ((topBox g b k).card : ℝ) * ((g : ℝ) ^ ((1 : ℝ) / 50) * W) ≤
      (40 * C_G + 2) * ((topBox g b k).card : ℝ) * ((g : ℝ) ^ ((1 : ℝ) / 50) * W) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      (mul_nonneg (by positivity) hW)
  have hT3 : 2 * (N : ℝ) ^ (-(1 : ℝ) / 10000) * ((topBox g b k).card : ℝ) ≤
      (40 * C_G + 2) * ((topBox g b k).card : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 10000) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 40 * C_G + 2)
      (Nat.cast_nonneg (topBox g b k).card)) (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 10000)).le
    linarith
  dsimp only [C_div_m]
  linarith

end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares
