import Mathlib

/-!
# Balanced-band shifted-prime witnesses force prime-factor support lower bound

For fixed `X ≥ 3` and `M > 0`, let `B` be the set of primes `p ≤ X` such that `p + 2 = r * q`
for primes `r < q` with `X / 2 < r * q ≤ X`, `X^(9/20) ≤ r ≤ X^(49/100)`, and `r ∣ M`.
Then `X / (1000 * (log X)^2) ≤ |B|` implies `X^(9/20) / (1000 * (log X)^2) ≤ ω(M)`.
-/

noncomputable section

namespace Conjectures.TwinPrimes.WeakChenBandSmallFactorSupportFloor_aux

private lemma rpow_nine_twentieths_le {X r : ℕ} (hX : 3 ≤ X) (hr : 2 ≤ r)
    (hXr : X ^ 9 ≤ r ^ 20) :
    (X : ℝ) ^ (9 / 20 : ℝ) ≤ (r : ℝ) := by
  have hXpos : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have hrpos : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hpow : (X : ℝ) ^ (9 : ℝ) ≤ (r : ℝ) ^ (20 : ℝ) := by
    have h1 : ((X ^ 9 : ℕ) : ℝ) ≤ ((r ^ 20 : ℕ) : ℝ) := by exact_mod_cast hXr
    simpa [Real.rpow_natCast] using h1
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hXpos 9) hpow (by norm_num : (0 : ℝ) ≤ 1 / 20)
  rw [← Real.rpow_mul hXpos, ← Real.rpow_mul hrpos] at h2
  norm_num at h2
  simpa using h2

private lemma fiber_card_le_div {X r : ℕ} (hr : 0 < r) {F : Finset ℕ}
    (hF : ∀ p ∈ F, ∃ q : ℕ, 1 ≤ q ∧ p + 2 = r * q ∧ r * q ≤ X) :
    F.card ≤ X / r := by
  have hmap : Set.MapsTo (fun p : ℕ => (p + 2) / r) (↑F : Set ℕ) (↑(Finset.Icc 1 (X / r)) : Set ℕ) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_Icc]
    obtain ⟨q, hq1, hpq, hrqX⟩ := hF p (Finset.mem_coe.mp hp)
    have hdiv : (p + 2) / r = q := by
      rw [hpq, Nat.mul_div_cancel_left q hr]
    rw [hdiv]
    refine ⟨hq1, ?_⟩
    exact (Nat.le_div_iff_mul_le hr).mpr (by simpa [mul_comm] using hrqX)
  have hinj : Set.InjOn (fun p : ℕ => (p + 2) / r) (↑F : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨q₁, _, hpq₁, _⟩ := hF p₁ (Finset.mem_coe.mp hp₁)
    obtain ⟨q₂, _, hpq₂, _⟩ := hF p₂ (Finset.mem_coe.mp hp₂)
    have hq₁ : (p₁ + 2) / r = q₁ := by rw [hpq₁, Nat.mul_div_cancel_left q₁ hr]
    have hq₂ : (p₂ + 2) / r = q₂ := by rw [hpq₂, Nat.mul_div_cancel_left q₂ hr]
    have hqq : q₁ = q₂ := by dsimp only at heq; rw [← hq₁, ← hq₂, heq]
    have hp12 : p₁ + 2 = p₂ + 2 := by rw [hpq₁, hpq₂, hqq]
    omega
  calc
    F.card ≤ (Finset.Icc 1 (X / r)).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = X / r := by simp

end Conjectures.TwinPrimes.WeakChenBandSmallFactorSupportFloor_aux

theorem Conjectures.TwinPrimes.WeakChenBandSmallFactorSupportFloor :
  (by
    classical
    exact
      ∀ X M : ℕ, 3 ≤ X → 0 < M →
        let B := (Finset.range (X+1)).filter (fun p => p.Prime ∧
          ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ p+2 = r*q ∧
            X < 2*(r*q) ∧ r*q ≤ X ∧ X^9 ≤ r^20 ∧ r^100 ≤ X^49 ∧ r ∣ M)
        (X : ℝ)/(1000*(Real.log (X : ℝ))^2) ≤ (B.card : ℝ) →
          (X : ℝ)^(9/20 : ℝ)/(1000*(Real.log (X : ℝ))^2) ≤ (M.primeFactors.card : ℝ)) := by
  intro X M hX hM B hB
  classical
  set S := M.primeFactors.filter (fun r => X ^ 9 ≤ r ^ 20)
  let F : ℕ → Finset ℕ := fun r =>
    B.filter (fun p => ∃ q : ℕ, 1 ≤ q ∧ p + 2 = r * q ∧ r * q ≤ X)
  have hB_sub : B ⊆ S.biUnion F := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨_, r, q, hrP, hqP, _, hpq, _, hrqX, hXr, _, hrM⟩ := hp'
    refine Finset.mem_biUnion.mpr ⟨r, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrP, hrM, hM.ne'⟩, hXr⟩
    · exact Finset.mem_filter.mpr ⟨hp, ⟨q, hqP.one_lt.le, hpq, hrqX⟩⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hXrpow_pos : (0 : ℝ) < (X : ℝ) ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hcard_nat : B.card ≤ ∑ r ∈ S, (F r).card :=
    (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
  have hcard_real : (B.card : ℝ) ≤ (S.card : ℝ) * ((X : ℝ) / (X : ℝ) ^ (9 / 20 : ℝ)) := by
    calc
      (B.card : ℝ) ≤ ((∑ r ∈ S, (F r).card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = ∑ r ∈ S, ((F r).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ r ∈ S, ((X : ℝ) / (X : ℝ) ^ (9 / 20 : ℝ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrMem := Finset.mem_filter.mp hr
        have hrP : r.Prime := (Nat.mem_primeFactors.mp hrMem.1).1
        have hXr : X ^ 9 ≤ r ^ 20 := hrMem.2
        have hFr : (F r).card ≤ X / r :=
          Conjectures.TwinPrimes.WeakChenBandSmallFactorSupportFloor_aux.fiber_card_le_div
            hrP.pos (fun p hp => (Finset.mem_filter.mp hp).2)
        have hdiv : ((X / r : ℕ) : ℝ) ≤ (X : ℝ) / (r : ℝ) := Nat.cast_div_le
        have hr_ge : (X : ℝ) ^ (9 / 20 : ℝ) ≤ (r : ℝ) :=
          Conjectures.TwinPrimes.WeakChenBandSmallFactorSupportFloor_aux.rpow_nine_twentieths_le
            hX hrP.two_le hXr
        have hfrac : (X : ℝ) / (r : ℝ) ≤ (X : ℝ) / (X : ℝ) ^ (9 / 20 : ℝ) :=
          div_le_div_of_nonneg_left hXpos.le hXrpow_pos hr_ge
        calc
          ((F r).card : ℝ) ≤ ((X / r : ℕ) : ℝ) := by exact_mod_cast hFr
          _ ≤ (X : ℝ) / (r : ℝ) := hdiv
          _ ≤ (X : ℝ) / (X : ℝ) ^ (9 / 20 : ℝ) := hfrac
      _ = (S.card : ℝ) * ((X : ℝ) / (X : ℝ) ^ (9 / 20 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hS_le : (S.card : ℝ) ≤ (M.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hbound : (X : ℝ) / (1000 * (Real.log (X : ℝ)) ^ 2) ≤
      (M.primeFactors.card : ℝ) * ((X : ℝ) / (X : ℝ) ^ (9 / 20 : ℝ)) := by
    calc
      (X : ℝ) / (1000 * (Real.log (X : ℝ)) ^ 2) ≤ (B.card : ℝ) := hB
      _ ≤ (S.card : ℝ) * ((X : ℝ) / (X : ℝ) ^ (9 / 20 : ℝ)) := hcard_real
      _ ≤ (M.primeFactors.card : ℝ) * ((X : ℝ) / (X : ℝ) ^ (9 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_right hS_le (by positivity)
  have hscale : (0 : ℝ) < (X : ℝ) ^ (9 / 20 : ℝ) / (X : ℝ) := div_pos hXrpow_pos hXpos
  have hmul := mul_le_mul_of_nonneg_right hbound hscale.le
  have hlhs :
      (X : ℝ) / (1000 * (Real.log (X : ℝ)) ^ 2) * ((X : ℝ) ^ (9 / 20 : ℝ) / (X : ℝ)) =
        (X : ℝ) ^ (9 / 20 : ℝ) / (1000 * (Real.log (X : ℝ)) ^ 2) := by
    have hXne : (X : ℝ) ≠ 0 := hXpos.ne'
    field_simp
  have hrhs :
      (M.primeFactors.card : ℝ) * ((X : ℝ) / (X : ℝ) ^ (9 / 20 : ℝ)) *
          ((X : ℝ) ^ (9 / 20 : ℝ) / (X : ℝ)) =
        (M.primeFactors.card : ℝ) := by
    have hXne : (X : ℝ) ≠ 0 := hXpos.ne'
    have hRne : (X : ℝ) ^ (9 / 20 : ℝ) ≠ 0 := hXrpow_pos.ne'
    field_simp
  rw [hlhs, hrhs] at hmul
  exact hmul
