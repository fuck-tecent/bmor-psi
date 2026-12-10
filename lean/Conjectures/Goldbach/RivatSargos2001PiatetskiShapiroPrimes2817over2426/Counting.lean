import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RivatSargos2001

noncomputable section
open Finset

/-- The integer sampled by the Piatetski–Shapiro sequence. -/
def floorPower (c : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ c⌋₊

/-- The finite set appearing literally in the frozen statement. -/
def primeValues (c x : ℝ) : Finset ℕ := by
  classical
  exact (Icc 2 ⌊x⌋₊).filter (fun p : ℕ =>
    p.Prime ∧ ∃ n ∈ Icc 2 ⌊x⌋₊, ⌊(n : ℝ) ^ c⌋₊ = p)

/-- The official decidability convention yields the same finite set. -/
theorem frozen_eq_primeValues (c x : ℝ) :
    (letI := Classical.propDecidable;
     (Icc 2 ⌊x⌋₊).filter (fun p : ℕ =>
       p.Prime ∧ ∃ n ∈ Icc 2 ⌊x⌋₊, ⌊(n : ℝ) ^ c⌋₊ = p)) = primeValues c x := by
  classical
  ext p
  simp only [primeValues, mem_filter]


/-- Indices whose sampled prime is at most x. -/
def primeIndices (c x : ℝ) : Finset ℕ := by
  classical
  exact (Icc 2 ⌊x⌋₊).filter (fun n : ℕ => (floorPower c n).Prime ∧ floorPower c n ≤ ⌊x⌋₊)

/-- Indices in the usual inverse-power truncation. -/
def truncatedIndices (c x : ℝ) : Finset ℕ := by
  classical
  exact (Icc 2 ⌊x ^ (1 / c)⌋₊).filter (fun n : ℕ => (floorPower c n).Prime)

theorem floorPower_strictMono {c : ℝ} (hc : 1 ≤ c) : StrictMono (floorPower c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have he : 0 ≤ c - 1 := sub_nonneg.mpr hc
  have hexp (a : ℝ) (ha : 0 ≤ a) : a ^ c = a * a ^ (c - 1) := by
    calc
      a ^ c = a ^ ((1 : ℝ) + (c - 1)) := by rw [show 1 + (c - 1) = c by ring]
      _ = a * a ^ (c - 1) := by rw [Real.rpow_add_of_nonneg ha zero_le_one he, Real.rpow_one]
  have hgap : (n : ℝ) ^ c + 1 ≤ ((n : ℝ) + 1) ^ c := by
    rw [hexp _ (Nat.cast_nonneg n), hexp _ (by positivity)]
    calc
      (n : ℝ) * (n : ℝ) ^ (c - 1) + 1 ≤
          (n : ℝ) * ((n : ℝ) + 1) ^ (c - 1) + ((n : ℝ) + 1) ^ (c - 1) := add_le_add
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) he) (Nat.cast_nonneg n))
          (Real.one_le_rpow (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]) he)
      _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (c - 1) := by ring
  have h := Nat.floor_mono hgap
  rw [Nat.floor_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
  simpa only [floorPower, Nat.cast_succ] using Nat.lt_of_succ_le h

theorem primeValues_eq_image (c x : ℝ) :
    primeValues c x = (primeIndices c x).image (floorPower c) := by
  classical
  ext p
  constructor
  · intro hp
    simp only [primeValues, mem_filter] at hp
    obtain ⟨hpI, hpprime, n, hnI, heq⟩ := hp
    change floorPower c n = p at heq
    subst p
    exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hnI, hpprime, (mem_Icc.mp hpI).2⟩, rfl⟩
  · intro hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    obtain ⟨hnI, hprime, hle⟩ := mem_filter.mp hn
    simp only [primeValues, mem_filter]
    exact ⟨mem_Icc.mpr ⟨hprime.two_le, hle⟩, hprime, n, hnI, rfl⟩

theorem primeValues_card_eq {c : ℝ} (hc : 1 ≤ c) (x : ℝ) :
    (primeValues c x).card = (primeIndices c x).card := by
  rw [primeValues_eq_image, card_image_of_injective _ (floorPower_strictMono hc).injective]

private theorem inverse_rpow {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    (x ^ (1 / c)) ^ c = x := by
  rw [← Real.rpow_mul hx, div_mul_cancel₀ _ hc.ne', Real.rpow_one]

theorem truncatedIndices_subset {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    truncatedIndices c x ⊆ primeIndices c x := by
  classical
  intro n hn
  obtain ⟨hnI, hp⟩ := mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hnI
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hpow : (n : ℝ) ^ c ≤ x := by
    rw [← inverse_rpow hc0 hx]
    exact Real.rpow_le_rpow (Nat.cast_nonneg n)
      ((Nat.le_floor_iff (Real.rpow_nonneg hx _)).mp hhi) hc0.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnle := (Real.self_le_rpow_of_one_le hn1 hc).trans hpow
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, (Nat.le_floor_iff hx).mpr hnle⟩, hp,
    Nat.floor_mono hpow⟩

/-- The first index above the inverse-power cutoff is the only possible extra term. -/
theorem primeIndices_subset_insert {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    primeIndices c x ⊆ insert (⌊x ^ (1 / c)⌋₊ + 1) (truncatedIndices c x) := by
  classical
  intro n hn
  obtain ⟨hnI, hp, hle⟩ := mem_filter.mp hn
  let k := ⌊x ^ (1 / c)⌋₊ + 1
  by_cases hnk : n = k
  · exact mem_insert.mpr (Or.inl hnk)
  · apply mem_insert.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨(mem_Icc.mp hnI).1, ?_⟩, hp⟩
    have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hcut : x ^ (1 / c) < (k : ℝ) := by
      simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (x ^ (1 / c))
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hx _) hcut hc0
    rw [inverse_rpow hc0 hx] at hpow
    have hk : ⌊x⌋₊ ≤ floorPower c k := Nat.floor_mono hpow.le
    have hnot : ¬ k < n := fun h => (not_lt_of_ge hle) (hk.trans_lt (floorPower_strictMono hc h))
    dsimp [k] at hnot hnk
    omega

theorem primeValues_card_truncation {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    (truncatedIndices c x).card ≤ (primeValues c x).card ∧
    (primeValues c x).card ≤ (truncatedIndices c x).card + 1 := by
  rw [primeValues_card_eq hc]
  exact ⟨card_le_card (truncatedIndices_subset hc hx),
    (card_le_card (primeIndices_subset_insert hc hx)).trans (card_insert_le _ _)⟩

end
end RivatSargos2001
