import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefix
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangProducts

/-!
SPDX-License-Identifier: Apache-2.0

The digit from a path forms one row of the complex convolution.
The lower cutoff h is fixed, so these rows are rough uniformly
in the mesh and in the path. Adapted from Goldbach-Proofs,
PortWangSieveS2SecondCutoffBaseLower/Products.lean and Weights.lean
at revision acd786e73c02e7cfeba4e7cda998230a839c7413.
-/

noncomputable section
namespace WuChen.Mesh

open Filter WangS4.Pack
open WangSieve (band_mem eventually_on_block)
open scoped Classical

def primeRow (n N i : ℕ) : ArithmeticFunction ℂ := liftSeed (digit n N i)

private lemma primeRow_mem {n N i p : ℕ} (hp : primeRow n N i p ≠ 0) :
    p ∈ cellPrimes n N i := by
  apply digit_mem_of_ne_zero
  change (digit n N i p : ℂ) ≠ 0 at hp
  exact fun he => hp (by rw [he, Complex.ofReal_zero])

theorem row_ready : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
    ∀ n : ℕ, ∀ i ∈ cells n h a,
      Length k (top n i) (primeRow n N i) ∧ Rough k (primeRow n N i) ∧
        Bounded 0 (primeRow n N i) := by
  filter_upwards [rough_cut (half_pos h_pos), eventually_on_block (eventually_ge_atTop 2)]
    with k hc hn N hl hu n i hi
  refine ⟨?_, ?_, lift_bound (digit_abs_le_one n N i)⟩
  · intro p hp
    exact (band_mem.mp (primeRow_mem hp)).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (top_nonneg n i))
  intro p hp
  have h2 := hn N hl
  have hN : 1 ≤ N := by omega
  obtain ⟨hpr, _, _, hb, _⟩ := band_mem.mp (cellPrimes_sub hN (edge_h n) hi (primeRow_mem hp))
  refine support_iff.mpr ⟨hpr.pos, ?_⟩
  intro q hq hqp
  rw [(Nat.prime_dvd_prime_iff_eq hq hpr).mp hqp]
  intro hm
  exact (hc.trans_lt ((block_half h2 hl h_pos.le).trans_lt hb)).not_ge
    (Nat.cast_le.mpr (Nat.mem_primesLE.mp hm).1)

theorem lift_mark (n N : ℕ) (xs : List ℕ) :
    liftSeed (mark n N xs) = (xs.map (primeRow n N)).prod := by
  induction xs with
  | nil =>
    rw [mark_nil, List.map_nil, List.prod_nil]
    ext p
    change (((1 : ArithmeticFunction ℝ) p) : ℂ) = (1 : ArithmeticFunction ℂ) p
    by_cases hp : p = 1 <;> simp [hp]
  | cons i xs ih =>
    rw [mark_cons, lift_mul, ih, List.map_cons, List.prod_cons]
    rfl

def prefixRow (n N i : ℕ) : ArithmeticFunction ℂ :=
  if i ∈ cells n h a then primeRow n N i else 0

theorem prefix_rows : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
    ∀ n : ℕ, Rows k (top n) (prefixRow n N) := by
  filter_upwards [row_ready] with k hk N hl hu n
  have ht (i : ℕ) : Length k (top n i) (prefixRow n N i) ∧ Rough k (prefixRow n N i) ∧
      Bounded 0 (prefixRow n N i) := by
    unfold prefixRow
    split
    · exact hk N hl hu n i (by assumption)
    simp [Length, Rough, Bounded]
  refine ⟨fun i p => ?_, fun i => (ht i).1, fun i => (ht i).2.1⟩
  simpa only [pow_zero] using (ht i).2.2 p

theorem lift_mark' (N : ℕ) {n : ℕ} {xs : List ℕ} (hx : ∀ i ∈ xs, i ∈ cells n h a) :
    liftSeed (mark n N xs) = (xs.map (prefixRow n N)).prod := by
  rw [lift_mark]
  exact congrArg List.prod (List.map_congr_left fun i hi => (ite_eq_left (hx i hi)).symm)

theorem rows_sum {α β : Type*} {k : ℕ} {v : α → ℝ} {u : β → ℝ}
    {f : α → ArithmeticFunction ℂ} {g : β → ArithmeticFunction ℂ}
    (hv : Rows k v f) (hu : Rows k u g) : Rows k (Sum.elim v u) (Sum.elim f g) := by
  constructor
  · rintro (i|j)
    · exact hv.bounded i
    exact hu.bounded j
  · rintro (i|j)
    · exact hv.size i
    exact hu.size j
  rintro (i|j)
  · exact hv.rough i
  exact hu.rough j

theorem sum_rows_product {α β : Type*} (xs : List α) (ys : List β)
    (f : α → ArithmeticFunction ℂ) (g : β → ArithmeticFunction ℂ) :
    ((xs.map Sum.inl ++ ys.map Sum.inr).map (Sum.elim f g)).prod =
      (xs.map f).prod * (ys.map g).prod := by
  rw [List.map_append, List.prod_append, List.map_map, List.map_map]
  rfl

end WuChen.Mesh
end
