import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.TripleIntervals
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchPNT

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/TripleFibers.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Counting the last prime

For fixed first and second primes we count all primes up to the product
cutoff. The logarithm at this cutoff differs from the predicted exponent
by at most two mesh widths times log H and an absolute constant. The
resulting error is uniform, so one prime number theorem threshold works
for every cell of the triangle.
-/

noncomputable section
namespace HBFixedSieve.Triples

open Filter

def limit (H : ℕ) : ℝ := 1001 / 1000 * H / 4

def cutoff (H a b : ℕ) : ℝ := limit H / ((a : ℝ) * b)

def slab (H i j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (bin H i).biUnion fun a => (bin H j).biUnion fun b =>
    (primes (cutoff H a b)).image fun c => (a, b, c)

theorem limit_nonneg (H : ℕ) : 0 ≤ limit H := by unfold limit; positivity

theorem cutoff_pos {H a b : ℕ} (hH : 0 < (H : ℝ)) (ha : a.Prime) (hb : b.Prime) :
    0 < cutoff H a b := by
  have := ha.pos
  have := hb.pos
  unfold cutoff limit
  positivity

private theorem cutoff_log {H i j a b : ℕ} (hH : 0 < (H : ℝ))
    (hL : 1000000 ≤ Real.log H) (hij : i + j ≤ 100000)
    (ha : a ∈ bin H i) (hb : b ∈ bin H j) :
    rest i j * Real.log H ≤ slack * Real.log (cutoff H a b) := by
  obtain ⟨hap, _, ha'⟩ := mem_bin.mp ha
  obtain ⟨hbp, _, hb'⟩ := mem_bin.mp hb
  have ha₀ : 0 < (a : ℝ) := Nat.cast_pos.mpr hap.pos
  have hb₀ : 0 < (b : ℝ) := Nat.cast_pos.mpr hbp.pos
  have hrest := mul_le_mul_of_nonneg_right (rest_lower hij) (Real.log_natCast_nonneg H)
  have h₁ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1001 / 1000)
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  rw [edge_succ] at ha' hb'
  unfold cutoff limit
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hH.ne', Real.log_mul ha₀.ne' hb₀.ne']
  unfold rest at hrest ⊢
  unfold width at ha' hb'
  unfold slack
  linarith

private theorem fiber_bound : ∀ᶠ H : ℕ in atTop,
    ∀ i j : ℕ, i + j ≤ 100000 → ∀ a ∈ bin H i, ∀ b ∈ bin H j,
      ((primes (cutoff H a b)).card : ℝ) ≤
        slack ^ 2 * limit H / Real.log H / rest i j * (1 / (a : ℝ) * (1 / (b : ℝ))) := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (pnt_upper (by norm_num : (0 : ℝ) < 1/10000))
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    log_grows.eventually (eventually_ge_atTop (1000000 : ℝ)),
    log_grows.eventually (eventually_ge_atTop (8 * Real.log Y))] with H hH hL hYH
  intro i j hij a ha b hb
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hL₀ : 0 < Real.log H := lt_of_lt_of_le (by norm_num) hL
  have hv : 0 < rest i j := lt_of_lt_of_le (by norm_num) (rest_lower hij)
  have hpos := cutoff_pos hH' (mem_bin.mp ha).1 (mem_bin.mp hb).1
  have hlog := cutoff_log hH' hL hij ha hb
  have hmin : Real.log H / 8 ≤ Real.log (cutoff H a b) := by
    have hvL := mul_le_mul_of_nonneg_right (rest_lower hij) hL₀.le
    unfold slack at hlog
    linarith
  have hh : Y ≤ cutoff H a b := by
    by_contra! h
    have h' := Real.log_lt_log hpos h
    linarith
  have hlog₀ : 0 < Real.log (cutoff H a b) := by linarith
  have hπ : ((primes (cutoff H a b)).card : ℝ) ≤
      slack * cutoff H a b / Real.log (cutoff H a b) := by
    rw [show slack = 1 + 1 / 10000 by norm_num [slack]]
    exact hY _ hh
  refine hπ.trans ?_
  calc
    _ ≤ slack * cutoff H a b * slack / (rest i j * Real.log H) := by
      rw [div_le_div_iff₀ hlog₀ (by positivity), mul_assoc (slack * cutoff H a b)]
      exact mul_le_mul_of_nonneg_left hlog (mul_nonneg slack_pos.le hpos.le)
    _ = _ := by
      unfold cutoff
      ring

private theorem slab_card (H i j : ℕ) :
    ((slab H i j).card : ℝ) ≤
      ∑ a ∈ bin H i, ∑ b ∈ bin H j, ((primes (cutoff H a b)).card : ℝ) := by
  have hc : (slab H i j).card ≤
      ∑ a ∈ bin H i, ∑ b ∈ bin H j, (primes (cutoff H a b)).card := by
    unfold slab
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  exact_mod_cast hc

theorem slab_bound : ∀ᶠ H : ℕ in atTop, ∀ i j : ℕ, i + j ≤ 100000 →
    ((slab H i j).card : ℝ) ≤
      slack ^ 4 * limit H / Real.log H * width ^ 2 * upper i j := by
  filter_upwards [fiber_bound, bin_reciprocal] with H hf hr
  intro i j hij
  have hL := Real.log_natCast_nonneg H
  have hlimit := limit_nonneg H
  have hv : 0 < rest i j := lt_of_lt_of_le (by norm_num) (rest_lower hij)
  have hs := slack_pos
  have hw := width_pos
  have hi := edge_pos i
  have hj := edge_pos j
  let C := slack ^ 2 * limit H / Real.log H / rest i j
  have hc : 0 ≤ C := by unfold C; positivity
  refine (slab_card H i j).trans ?_
  calc
    _ ≤ ∑ a ∈ bin H i, ∑ b ∈ bin H j, C * (1 / (a : ℝ) * (1 / (b : ℝ))) :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum (hf i j hij a ha)
    _ = C * ((∑ a ∈ bin H i, 1 / (a : ℝ)) * ∑ b ∈ bin H j, 1 / (b : ℝ)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ C * (slack * width / edge i * (slack * width / edge j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hr i) (hr j)
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hc
    _ = slack ^ 4 * limit H / Real.log H * width ^ 2 *
        (1 / (edge i * edge j * rest i j)) := by
      unfold C
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_upper hij) (by positivity)

end HBFixedSieve.Triples
