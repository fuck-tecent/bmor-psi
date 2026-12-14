import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-!
SPDX-License-Identifier: Apache-2.0

Using the dyadic decomposition from Goldbach-Proofs contributors,
Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation,
ChowlaLiouvilleTop.dyadic_halving_decomp.  Two prefixes with the same
lower cutoff allow the lower endpoint of the interval to be arbitrary.
-/

namespace ASingle

open Finset

private lemma sum_cost {S : Finset ℕ} {g : ℕ → ℂ} {A R : ℝ}
    (hA : 0 ≤ A) (hS : (S.card : ℝ) ≤ R) (hg : ∀ i ∈ S, ‖g i‖ ≤ A) :
    ‖∑ i ∈ S, g i‖ ≤ R * A := by
  calc
    _ ≤ ∑ i ∈ S, ‖g i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, A := sum_le_sum hg
    _ = S.card * A := by simp
    _ ≤ R * A := mul_le_mul_of_nonneg_right hS hA

private lemma dyadic_prefix {X W₀ U V : ℕ} {B C L : ℝ} (f : ℕ → ℂ)
    (hW₀ : 1 ≤ W₀) (hV : W₀ ≤ V) (hVU : V ≤ U) (hU : U ≤ X)
    (hL : Real.log (X : ℝ) ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : ∀ m ∈ Ioc W₀ U, ‖f m‖ ≤ C)
    (hbox : ∀ M, W₀ ≤ M → 2 * M ≤ U → ‖∑ m ∈ Ioc M (2 * M), f m‖ ≤ B) :
    ‖∑ m ∈ Ioc W₀ V, f m‖ ≤ 2 * L * B + (2 * L + 2 * (W₀ : ℝ)) * C := by
  let u (t : ℕ) := V / 2 ^ t
  let T := if W₀ ≤ V then Nat.log 2 (V / W₀) else 0
  have hd := ChowlaLiouvilleTop.dyadic_halving_decomp W₀ V hW₀ f
  dsimp only at hd
  have hT : ((range T).card : ℝ) ≤ 2 * L := by
    rw [card_range]
    have hp : 2 ^ T ≤ X := by
      unfold T
      rw [ite_eq_left hV]
      have hp0 : 0 < V / W₀ := Nat.div_pos hV hW₀
      exact (Nat.pow_log_le_self 2 hp0.ne').trans
        ((Nat.div_le_self _ _).trans (hVU.trans hU))
    have hp' : (2 : ℝ) ^ T ≤ X := by exact_mod_cast hp
    have hl := (Real.log_le_log (by positivity) hp').trans hL
    rw [Real.log_pow] at hl
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) T)]
  have hblocks :
      ‖∑ t ∈ range T, ∑ m ∈ Ioc (u (t + 1)) (2 * u (t + 1)), f m‖ ≤ 2 * L * B := by
    apply sum_cost hB hT
    intro t ht
    obtain ⟨hlo, hhi⟩ := hd.1 t (mem_range.mp ht)
    exact hbox _ hlo (hhi.trans hVU)
  have hpoints :
      ‖∑ t ∈ range T, if Odd (u t) then f (u t) else 0‖ ≤ 2 * L * C := by
    apply sum_cost hC hT
    intro t ht
    split_ifs
    · have hlo : W₀ ≤ u (t + 1) := (hd.1 t (mem_range.mp ht)).1
      have hu : u (t + 1) = u t / 2 := by
        dsimp only [u]
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hu] at hlo
      exact hf _ (mem_Ioc.mpr ⟨by omega, (Nat.div_le_self _ _).trans hVU⟩)
    · simpa using hC
  have hrem : ‖∑ m ∈ Ioc W₀ (u T), f m‖ ≤ 2 * (W₀ : ℝ) * C := by
    have hend : u T < 2 * W₀ := (hd.2.1 hV).2
    apply sum_cost hC
    · have hcard : (Ioc W₀ (u T)).card ≤ 2 * W₀ := by
        rw [Nat.card_Ioc]
        omega
      exact_mod_cast hcard
    · intro m hm
      obtain ⟨hm₁, hm₂⟩ := mem_Ioc.mp hm
      exact hf m (mem_Ioc.mpr ⟨hm₁, hm₂.trans ((Nat.div_le_self _ _).trans hVU)⟩)
  rw [hd.2.2, add_mul, ← add_assoc]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hblocks hpoints)) hrem)

/-- An arbitrary terminal interval is the difference of two dyadic prefixes. -/
lemma interval_dyadic {X W₀ W U : ℕ} {B C L : ℝ} (f : ℕ → ℂ)
    (hW₀ : 1 ≤ W₀) (hW : W₀ ≤ W) (hU : U ≤ X)
    (hL : Real.log (X : ℝ) ≤ L) (hL1 : 1 ≤ L)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : ∀ m ∈ Ioc W₀ U, ‖f m‖ ≤ C)
    (hbox : ∀ M, W₀ ≤ M → 2 * M ≤ U → ‖∑ m ∈ Ioc M (2 * M), f m‖ ≤ B) :
    ‖∑ m ∈ Ioc W U, f m‖ ≤ 4 * L * B + (4 * L + 4 * (W₀ : ℝ)) * C := by
  rcases le_total U W with h | h
  · rw [Ioc_eq_empty (not_lt.mpr h), sum_empty, norm_zero]
    have hL0 : 0 ≤ L := zero_le_one.trans hL1
    positivity
  have hsplit : (∑ m ∈ Ioc W U, f m) =
      (∑ m ∈ Ioc W₀ U, f m) - (∑ m ∈ Ioc W₀ W, f m) := by
    rw [← Ioc_union_Ioc_eq_Ioc hW h, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    abel
  rw [hsplit]
  have htop := dyadic_prefix f hW₀ (hW.trans h) le_rfl hU hL hB hC hf hbox
  have hlow := dyadic_prefix f hW₀ hW h hU hL hB hC hf hbox
  exact (norm_sub_le _ _).trans ((add_le_add htop hlow).trans_eq (by ring))

end ASingle
