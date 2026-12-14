import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeaf
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuMesh
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealMass

/-!
SPDX-License-Identifier: Apache-2.0

A path at fixed mesh resolution has limiting mass given by a finite
product of differences of logarithms. Keeping the actual nonnegative
prime sums until after the sieve estimate makes the same argument work
for the upper leaf and for the negative of the lower leaf.
-/

noncomputable section
namespace WuChen.Leaf
open Finset Filter WangSieve Mesh
open scoped Topology

def prefixMass (n N : ℕ) (xs : List ℕ) : ℝ :=
  (xs.map fun i => ∑ p ∈ band (bot n i) (top n i) N, 1 / ((p:ℝ)-1)).prod

theorem prefixMass_nonneg (n N : ℕ) (xs : List ℕ) : 0 ≤ prefixMass n N xs := by
  unfold prefixMass
  apply List.prod_nonneg
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  refine sum_nonneg fun p hp => div_nonneg zero_le_one (sub_nonneg.mpr ?_)
  exact_mod_cast (band_info hp).1.pos

variable {n : ℕ} {xs : List ℕ} {z d ε : ℝ}

theorem prefixMass_tendsto (hz : 0 < z) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (ht : ∀ i ∈ xs, top n i ≤ 1) :
    Tendsto (fun N => prefixMass n N xs) atTop (𝓝 (xs.map (wt n)).prod) := by
  induction xs with
  | nil => simp [prefixMass]
  | cons i xs ih =>
    have h₁ := Ideal.band_tendsto (hz.trans_le (hx i (by simp)))
      (bot_lt n i).le (ht i (by simp))
    have h₂ := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
      (fun j hj => ht j (List.mem_cons_of_mem _ hj))
    exact h₁.mul h₂

private theorem within (K L : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (K+δ)*L < K*L+ε/2 := by
  have hu : 0 < |L|+1 := by positivity
  let δ := ε/2 / (|L|+1)
  have hp : 0 < δ := div_pos (half_pos hε) hu
  refine ⟨δ,hp,?_⟩
  rw [add_mul]
  have hl : L < |L|+1 := (le_abs_self L).trans_lt (lt_add_one _)
  exact add_lt_add_right ((mul_lt_mul_of_pos_left hl hp).trans_eq
    (div_mul_cancel₀ _ hu.ne')) _

theorem normalize (hz : 0 < z) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (ht : ∀ i ∈ xs, top n i ≤ 1) (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ u : ℝ, u ≤ (K+δ) * sing N / Real.log N →
      (N:ℝ) * (prefixMass n N xs * u) + ε/2 * base N ≤
        (K * (xs.map (wt n)).prod + ε) * base N := by
  obtain ⟨δ,hδ,h⟩ := within K (xs.map (wt n)).prod hε
  refine ⟨δ,hδ,?_⟩
  have hc := (prefixMass_tendsto hz hx ht).const_mul (K+δ)
  filter_upwards [hc.eventually_le_const h, eventually_gt_atTop 1] with N hc' hN u hu
  calc
    _ ≤ (N:ℝ) * (prefixMass n N xs * ((K+δ) * sing N / Real.log N)) + ε/2 * base N := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hu (prefixMass_nonneg n N xs)) (Nat.cast_nonneg N)) _
    _ = ((K+δ) * prefixMass n N xs) * base N + ε/2 * base N := by unfold base; ring
    _ ≤ (K * (xs.map (wt n)).prod + ε/2) * base N + ε/2 * base N := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right hc' (base_pos universal_half hN).le) _
    _ = _ := by ring

theorem level_ready (hz : 0 < z) (hd : 2*z ≤ d) :
    ∀ᶠ N : ℕ in atTop, 1 < ⌊(N:ℝ)^d⌋₊ ∧
      ∀ η : ℝ, ∀ p ∈ band η z N, p < ⌊(N:ℝ)^d⌋₊ := by
  filter_upwards [(floor_power_tendsto (by linarith : 0 < d)).eventually_gt_atTop 1,
    cut_level hz.le zero_lt_one (by linarith : z*1 < d)] with N hD hcut
  rw [div_one,Real.rpow_one] at hcut
  exact ⟨hD, fun _ _ hp => (Nat.cast_lt (α := ℝ)).mp
    ((band_mem.mp hp).2.2.2.2.trans_lt hcut)⟩

end WuChen.Leaf
end
