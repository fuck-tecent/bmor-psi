import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
New formalization of the level D = H divisor-weight concentration for Visio-Vanitas.
Upstream repository: https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit
Upstream revision: 45d84ca2e8d1cbf91c205cdf0f42d087002edae4
Upstream file: verification/pkg3_typeI_and_obstructions/verify_w18_hb3_typeI.py
The upstream repository carries only the Python certificate for the finite check.
-/

open scoped BigOperators

namespace VisioW18DivisorWeightConcentration

lemma multiples_below_eq_singleton {H r : ℕ} (hr1 : 1 ≤ r) (hrH : r < H) (h2 : H < 2 * r) :
    (Finset.Icc 1 (H - 1)).filter (fun n => r ∣ n) = {r} := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hn1, hnH⟩, hrn⟩
    obtain ⟨k, rfl⟩ := hrn
    by_cases hk0 : k = 0
    · subst hk0
      simp at hn1
    · by_cases hk1 : k = 1
      · subst hk1
        simp
      · exfalso
        have hk2 : 2 ≤ k := by omega
        have hle : 2 * r ≤ r * k := by
          rw [mul_comm 2 r]
          exact Nat.mul_le_mul_left r hk2
        omega
  · rintro rfl
    exact ⟨⟨hr1, by omega⟩, dvd_rfl⟩

lemma sum_over_multiples {H r : ℕ} (W b : ℕ → ℤ) (hr1 : 1 ≤ r) (hrH : r < H) (h2 : H < 2 * r) :
    (∑ n ∈ (Finset.Icc 1 (H - 1)).filter (fun n => r ∣ n), W n * b n) = W r * b r := by
  rw [multiples_below_eq_singleton hr1 hrH h2, Finset.sum_singleton]

lemma typeA_sum_at_level_H {H : ℕ} (c b : ℕ → ℤ) (hH : 2 ≤ H)
    (hc : ∀ r : ℕ, c r ≠ 0 → r < H ∧ H < 2 * r) :
    (∑ n ∈ Finset.Icc 1 (H - 1),
        (∑ r ∈ (Finset.Icc 1 H).filter (fun r => r ∣ n), c r) * b n) =
      ∑ r ∈ (Finset.Icc 1 (H - 1)).filter (fun r => H < 2 * r), c r * b r := by
  set S : Finset ℕ := Finset.Icc 1 (H - 1)
  set E : Finset ℕ := S.filter (fun r => H < 2 * r)
  have hstep1 : ∀ n ∈ S,
      (∑ r ∈ (Finset.Icc 1 H).filter (fun r => r ∣ n), c r) * b n =
        ∑ r ∈ E.filter (fun r => r ∣ n), c r * b n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnH : n ≤ H - 1 := (Finset.mem_Icc.mp hn).2
    rw [Finset.sum_mul]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrE, hrn⟩
      rcases Finset.mem_filter.mp hrE with ⟨hrS, _⟩
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrS).1
      have hrH : r ≤ H - 1 := (Finset.mem_Icc.mp hrS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, hrn⟩
    · intro r hrA hrE
      by_cases hcr : c r = 0
      · simp [hcr]
      · exfalso
        rcases hc r hcr with ⟨_hrlt, h2⟩
        rcases Finset.mem_filter.mp hrA with ⟨_, hrn⟩
        have hrle : r ≤ n := Nat.le_of_dvd hn1 hrn
        have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrn (by omega)
        have hrS : r ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact hrE (Finset.mem_filter.mpr ⟨show r ∈ E from Finset.mem_filter.mpr ⟨hrS, h2⟩, hrn⟩)
  have hstep2 : (∑ n ∈ S, ∑ r ∈ E.filter (fun r => r ∣ n), c r * b n) =
      ∑ r ∈ E, ∑ n ∈ S.filter (fun n => r ∣ n), c r * b n := by
    have h1 : ∀ n ∈ S, (∑ r ∈ E.filter (fun r => r ∣ n), c r * b n) =
        ∑ r ∈ E, if r ∣ n then c r * b n else 0 := fun n _ =>
      Finset.sum_filter (s := E) (fun r : ℕ => r ∣ n) (fun r => c r * b n)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (Finset.sum_filter (s := S) (fun n : ℕ => r ∣ n) (fun n => c r * b n)).symm
  have hstep3 : (∑ r ∈ E, ∑ n ∈ S.filter (fun n => r ∣ n), c r * b n) = ∑ r ∈ E, c r * b r := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rcases Finset.mem_filter.mp hr with ⟨hrS, h2⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrS).1
    have hrH : r < H := by have := (Finset.mem_Icc.mp hrS).2; omega
    rw [multiples_below_eq_singleton hr1 hrH h2, Finset.sum_singleton]
  rw [Finset.sum_congr rfl hstep1, hstep2, hstep3]

lemma endpoint_two_mul_lt {H r : ℕ} (hrH : r < H) (h : 2 * (H - r) < H) : H < 2 * r := by
  omega

lemma endpoint_filter_subset (H : ℕ) :
    (Finset.Icc 1 (H - 1)).filter (fun r => (H - r).Prime ∧ H < 4 * (H - r) ∧ 2 * (H - r) < H) ⊆
      (Finset.Icc 1 (H - 1)).filter (fun r => H < 2 * r) := by
  intro r hr
  rcases Finset.mem_filter.mp hr with ⟨hrI, _, _, h2⟩
  have hrH : r < H := by have := (Finset.mem_Icc.mp hrI).2; omega
  exact Finset.mem_filter.mpr ⟨hrI, endpoint_two_mul_lt hrH h2⟩

lemma multiples_below_eq_of_subset {H : ℕ} (E : Finset ℕ)
    (hE : E ⊆ (Finset.Icc 1 (H - 1)).filter (fun r => H < 2 * r)) :
    (Finset.Icc 1 (H - 1)).filter (fun n => ∃ r ∈ E, r ∣ n) = E := by
  ext n
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hnI, r, hrE, hrn⟩
    rcases Finset.mem_filter.mp (hE hrE) with ⟨hrI, h2⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
    have hrH : r < H := by have := (Finset.mem_Icc.mp hrI).2; omega
    have hmem : n ∈ (Finset.Icc 1 (H - 1)).filter (fun n => r ∣ n) :=
      Finset.mem_filter.mpr ⟨hnI, hrn⟩
    rw [multiples_below_eq_singleton hr1 hrH h2, Finset.mem_singleton] at hmem
    rw [hmem]
    exact hrE
  · intro hnE
    have hnI : n ∈ Finset.Icc 1 (H - 1) := (Finset.mem_filter.mp (hE hnE)).1
    exact ⟨hnI, n, hnE, dvd_rfl⟩

end VisioW18DivisorWeightConcentration

theorem Conjectures.EmberEdisonNumberTheory.VisioW18DivisorWeightConcentration :
    ((∀ (H r : ℕ) (W b : ℕ → ℤ), 1 ≤ r → r < H → H < 2 * r →
        (Finset.Icc 1 (H - 1)).filter (fun n => r ∣ n) = {r} ∧
        (∑ n ∈ (Finset.Icc 1 (H - 1)).filter (fun n => r ∣ n), W n * b n) = W r * b r) ∧
     (∀ (H : ℕ) (c b : ℕ → ℤ), 2 ≤ H → (∀ r : ℕ, c r ≠ 0 → r < H ∧ H < 2 * r) →
        (∑ n ∈ Finset.Icc 1 (H - 1),
            (∑ r ∈ (Finset.Icc 1 H).filter (fun r => r ∣ n), c r) * b n) =
          ∑ r ∈ (Finset.Icc 1 (H - 1)).filter (fun r => H < 2 * r), c r * b r) ∧
     (∀ (H : ℕ) (E : Finset ℕ),
        E ⊆ (Finset.Icc 1 (H - 1)).filter (fun r => H < 2 * r) →
        (Finset.Icc 1 (H - 1)).filter (fun n => ∃ r ∈ E, r ∣ n) = E) ∧
     (∀ H ∈ ({60, 72, 128, 210, 256} : Finset ℕ),
        (Finset.Icc 1 (H - 1)).filter (fun n => ∃ r ∈ (Finset.Icc 1 (H - 1)).filter
          (fun r => (H - r).Prime ∧ H < 4 * (H - r) ∧ 2 * (H - r) < H), r ∣ n) =
        (Finset.Icc 1 (H - 1)).filter
          (fun r => (H - r).Prime ∧ H < 4 * (H - r) ∧ 2 * (H - r) < H))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H r W b hr1 hrH h2
    exact ⟨VisioW18DivisorWeightConcentration.multiples_below_eq_singleton hr1 hrH h2,
      VisioW18DivisorWeightConcentration.sum_over_multiples W b hr1 hrH h2⟩
  · intro H c b hH hc
    exact VisioW18DivisorWeightConcentration.typeA_sum_at_level_H c b hH hc
  · intro H E hE
    exact VisioW18DivisorWeightConcentration.multiples_below_eq_of_subset E hE
  · intro H _
    exact VisioW18DivisorWeightConcentration.multiples_below_eq_of_subset
      ((Finset.Icc 1 (H - 1)).filter
        (fun r => (H - r).Prime ∧ H < 4 * (H - r) ∧ 2 * (H - r) < H))
      (VisioW18DivisorWeightConcentration.endpoint_filter_subset H)
