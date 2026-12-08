import Mathlib
import Main
import Conjectures.Goldbach.KcTargetLem132FewCharactersFail.Thresholds

open Filter Finset Real
open scoped BigOperators Topology

theorem Conjectures.Goldbach.KcTargetLem132FewCharactersFail : (∀ (ε A₁ K B : ℝ), 0 < ε → ε < 1 → 0 < A₁ → 1 ≤ K → 1 + (16 * A₁ + 32) / ε ≤ B →
  ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 3 ≤ X →
    let ℓ := Real.log X;
    let Kc := Nat.ceil (ℓ ^ K);
    ∀ F : ℝ, 1 ≤ F → F ≤ X ^ 3 →
      (ℓ ^ (8 * B / ε) ≤ F →
        ∀ T : Finset (Σ q : ℕ, DirichletCharacter ℂ q),
          (∀ x ∈ T, 1 ≤ x.1 ∧ (x.1 : ℝ) ≤ F ∧ x.2.IsPrimitive ∧
            ∃ n₁ n₂ : ℕ, n₁ ≤ n₂ ∧ n₂ < 2 * n₁ ∧ (1 / 4 : ℝ) * ℓ ^ B ≤ (n₁ : ℝ) ∧
              (n₂ : ℝ) ≤ 2 * (ℓ + 1) ^ (2 * B) ∧
              (1 / 2 : ℝ) * (n₁ : ℝ) * (ℓ + 1) ^ (-A₁ - 1) <
                ‖∑ p ∈ (Finset.Icc n₁ n₂).filter (fun p : ℕ => p.Prime), x.2 (p : ZMod x.1)‖) →
          (T.card : ℝ) ≤ (1 / 2 : ℝ) * F ^ ε) ∧
      (ℓ ^ (8 * (K + 1) / ε) ≤ F →
        ∀ T : Finset (Σ q : ℕ, DirichletCharacter ℂ q),
          (∀ x ∈ T, 1 ≤ x.1 ∧ (x.1 : ℝ) ≤ F ∧ x.2.IsPrimitive ∧
            ∃ (i : ℤ) (k₁ k₂ : ℕ) (j : ℤ), (1 / 2 : ℝ) * Real.exp (ℓ ^ ((4 : ℝ) / 5)) < (2 : ℝ) ^ i ∧
              (2 : ℝ) ^ i ≤ 4 * X ∧ k₁ < k₂ ∧ k₂ ≤ Kc ∧ |(j : ℝ)| ≤ ℓ ^ (2 * K + 1) + 1 ∧
              (2 : ℝ) ^ i * ℓ ^ (-K) <
                ‖∑ p ∈ (Finset.Icc 1 (Nat.ceil (8 * X))).filter (fun p : ℕ => p.Prime ∧
                    (2 : ℝ) ^ i * (1 + (k₁ : ℝ) / (Kc : ℝ)) < (p : ℝ) ∧
                    (p : ℝ) ≤ (2 : ℝ) ^ i * (1 + (k₂ : ℝ) / (Kc : ℝ))),
                  x.2 (p : ZMod x.1) * (p : ℂ) ^ ((((j : ℝ) * ℓ ^ (-K - 1) : ℝ) : ℂ) * Complex.I)‖) →
          (T.card : ℝ) ≤ (1 / 2 : ℝ) * F ^ ε)) := by
  classical
  intro ε A K B hε hε1 hA hK hB
  have hGRH : Goldbach.GRH := by
    intro q hq χ s hs0 hs1 hz
    exact LFunction_eq_zero_re q χ s hs0 hs1 hz
  obtain ⟨C, hC, hb⟩ := KcCharacterSums.prime_interval_twist hGRH
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    (KcFew132.thresholds C ε A K B hC hε hε1 hA hK hB)
  refine ⟨Real.exp L₀, ?_⟩
  intro X hX hX3 L Kc F hF hFX
  have hX0 : 0 < X := (Real.exp_pos L₀).trans_le hX
  have hL₀L : L₀ ≤ L := (Real.le_log_iff_exp_le hX0).mpr hX
  obtain ⟨hL5, hconst, hpoly, hfirst, hthreshold, hsecond⟩ := hL₀ L hL₀L
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hfrac : 16 * A + 32 ≤ (16 * A + 32) / ε := by
    apply (le_div_iff₀ hε).mpr
    nlinarith
  have hBpos : 1 < B := by linarith
  constructor
  · intro hFlower T hT
    have hcard : T.card ≤ 1 := by
      apply KcFew132.card_le_one
      rintro ⟨q, χ⟩ hχT
      obtain ⟨hq1, hqF, hprimitive, n₁, n₂, hn₁₂, hn₂₁, hn₁lo, hn₂hi, hlarge⟩ := hT ⟨q, χ⟩ hχT
      refine ⟨hq1, hprimitive, ?_⟩
      by_contra hχ
      change 1 ≤ q at hq1
      letI : NeZero q := ⟨by omega⟩
      have hqX : (q : ℝ) ≤ X ^ 3 := hqF.trans hFX
      have hP : L ^ (4 * (A + 2) + 8) ≤ (n₁ : ℝ) := hfirst.trans hn₁lo
      have hn₁3 : 3 ≤ (n₁ : ℝ) := KcFew132.large_P hL5 (by linarith) hP
      have hn₁X : (n₁ : ℝ) ≤ X := by
        have hh : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₁₂
        have h := hn₂hi.trans hpoly
        rw [Real.exp_log hX0] at h
        linarith
      have htw := KcFew132.uniform_prime_bound hC hb hL5 hX0 (by linarith : 0 < A + 2)
        hconst hP hn₁3 (by linarith : (n₁ : ℝ) ≤ 4 * X) q χ hχ hqX n₁ n₂ hn₁₂ le_rfl
        (by exact_mod_cast hn₂₁.le) 0 (by positivity)
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at htw
      have hm := mul_le_mul_of_nonneg_left hthreshold (Nat.cast_nonneg n₁)
      have hfin : ‖∑ p ∈ (Finset.Icc n₁ n₂).filter (fun p : ℕ => p.Prime), χ (p : ZMod q)‖ ≤
          (1 / 2 : ℝ) * (n₁ : ℝ) * (L + 1) ^ (-A - 1) := by
        convert htw.trans hm using 1 <;> ring
      exact (not_lt_of_ge hfin) hlarge
    have hc : (T.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    exact hc.trans (KcFew132.cardinal_absorb (by linarith) hε (by linarith : 1 ≤ 8 * B) hFlower)
  · intro hFlower T hT
    have hcard : T.card ≤ 1 := by
      apply KcFew132.card_le_one
      rintro ⟨q, χ⟩ hχT
      obtain ⟨hq1, hqF, hprimitive, i, k₁, k₂, j, hPlo, hPhi, hk₁₂, hk₂, hj, hlarge⟩ := hT ⟨q, χ⟩ hχT
      refine ⟨hq1, hprimitive, ?_⟩
      by_contra hχ
      change 1 ≤ q at hq1
      letI : NeZero q := ⟨by omega⟩
      have hqX : (q : ℝ) ≤ X ^ 3 := hqF.trans hFX
      have hP : L ^ (4 * (K + 1) + 8) ≤ (2 : ℝ) ^ i := hsecond.trans hPlo.le
      have hh := KcFew132.marked_bound hC hb hL5 hX0 hK hconst hP hPhi
        q χ hχ hqX k₁ k₂ hk₁₂ hk₂ j hj
      exact (not_lt_of_ge hh) hlarge
    have hc : (T.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    exact hc.trans (KcFew132.cardinal_absorb (by linarith) hε (by linarith : 1 ≤ 8 * (K + 1)) hFlower)
