import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.TripleMesh
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/TripleIntervals.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Reciprocal mass in intervals of prime exponents

We use the first Mertens estimate from ChenProgressionsNThirtieth.MertensCore.
Lowering the logarithm of the left endpoint by one accounts for a possible
prime exactly at that endpoint. All error terms are uniform in the index.
-/

noncomputable section
namespace HBFixedSieve.Triples

open Filter

def slack : ℝ := 10001 / 10000

theorem slack_pos : 0 < slack := by norm_num [slack]

def primes (x : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime

theorem mem_primes {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ primes x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  simp only [primes, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => ⟨h.2, (Nat.cast_le.mpr h.1.2).trans (Nat.floor_le hx)⟩,
    fun h => ⟨⟨h.1.one_le, Nat.le_floor h.2⟩, h.1⟩⟩

def bin (H i : ℕ) : Finset ℕ :=
  (primes (Real.exp (edge (i + 1) * Real.log H))).filter fun p =>
    edge i * Real.log H ≤ Real.log (p : ℝ)

theorem mem_bin {H i p : ℕ} : p ∈ bin H i ↔
    p.Prime ∧ edge i * Real.log H ≤ Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ edge (i + 1) * Real.log H := by
  rw [bin, Finset.mem_filter, mem_primes (Real.exp_pos _).le]
  refine ⟨fun h => ⟨h.1.1, h.2, ?_⟩, fun h => ⟨⟨h.1, ?_⟩, h.2.1⟩⟩
  · exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr h.1.1.pos)).mpr h.1.2
  · exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr h.1.pos)).mp h.2.2

private theorem mertens_sum (x : ℝ) :
    (∑ p ∈ primes x, Real.log (p : ℝ) / p) = ChenMertens.primeLogDivSum x := by
  unfold ChenMertens.primeLogDivSum
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [primes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  exact and_congr_left fun hp => by have := hp.pos; omega

private theorem mertens_intervals :
    ∃ C : ℝ, ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      (∑ p ∈ primes (Real.exp b) \ primes (Real.exp a), Real.log (p : ℝ) / p) ≤ b - a + C := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |ChenMertens.primeLogDivSum x - Real.log x| ≤ C :=
    ⟨_, fun _ hx => ChenMertens.mertens_first hx⟩
  refine ⟨2 * C, fun {a b} ha hab => ?_⟩
  have hsub : primes (Real.exp a) ⊆ primes (Real.exp b) := by
    intro p hp
    obtain ⟨hp', hle⟩ := (mem_primes (Real.exp_pos _).le).mp hp
    exact (mem_primes (Real.exp_pos _).le).mpr ⟨hp', hle.trans (Real.exp_le_exp.mpr hab)⟩
  have h₁ := (abs_le.mp (hC (Real.exp a) (Real.one_le_exp_iff.mpr ha))).1
  have h₂ := (abs_le.mp (hC (Real.exp b) (Real.one_le_exp_iff.mpr (ha.trans hab)))).2
  rw [Real.log_exp] at h₁ h₂
  have ht := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ) / p) hsub
  rw [mertens_sum, mertens_sum] at ht
  linarith

theorem log_grows : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem bin_reciprocal : ∀ᶠ H : ℕ in atTop, ∀ i : ℕ,
    (∑ p ∈ bin H i, 1 / (p : ℝ)) ≤ slack * width / edge i := by
  obtain ⟨C, hC⟩ := mertens_intervals
  filter_upwards [log_grows.eventually (eventually_ge_atTop (4 : ℝ)),
    log_grows.eventually (eventually_ge_atTop (4000000000 * (1 + C)))] with H h₄ hL
  intro i
  let L := Real.log (H : ℝ)
  have hL₀ : 0 < L := lt_of_lt_of_le (by norm_num) h₄
  have ha : 0 ≤ edge i * L - 1 := by
    have h := mul_le_mul_of_nonneg_right (edge_lower i) hL₀.le
    change 4 ≤ L at h₄
    linarith
  have hab : edge i * L - 1 ≤ edge (i + 1) * L := by
    rw [edge_succ, add_mul]
    linarith [mul_nonneg width_pos.le hL₀.le]
  have hsub : bin H i ⊆ primes (Real.exp (edge (i + 1) * L)) \
      primes (Real.exp (edge i * L - 1)) := by
    intro p hp
    obtain ⟨hu, hl⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_sdiff.mpr ⟨hu, fun h => ?_⟩
    obtain ⟨hpr, hle⟩ := (mem_primes (Real.exp_pos _).le).mp h
    have hh := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpr.pos)).mpr hle
    change edge i * L ≤ Real.log (p : ℝ) at hl
    linarith
  apply (le_div_iff₀ (edge_pos i)).mpr
  apply le_of_mul_le_mul_right _ hL₀
  calc
    _ = ∑ p ∈ bin H i, edge i * L / (p : ℝ) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ p ∈ bin H i, Real.log (p : ℝ) / p :=
      Finset.sum_le_sum fun p hp =>
        div_le_div_of_nonneg_right (mem_bin.mp hp).2.1 (Nat.cast_nonneg p)
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))).trans
      ((hC ha hab).trans (by
        change 4000000000 * (1 + C) ≤ L at hL
        rw [edge_succ]
        unfold slack width
        linarith))

end HBFixedSieve.Triples
