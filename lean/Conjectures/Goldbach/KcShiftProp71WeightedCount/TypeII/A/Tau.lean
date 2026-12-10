import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Basic
import Conjectures.Goldbach.KcShiftLem31DivisorProgression

/-! Block H-A: divisor-function bounds for the absolute sums of Section 3 (owner KSA).
Four-fold sums over `m, r, n, s` are bounded by sums over `u = m n`, `l = r s` weighted by
`τ(u) τ(l)`; sums over a graph `u ↔ l` are bounded by `(Σ τ(u)² + Σ τ(l)²)/2`; and the
second moments in progressions come from KcShiftLem31DivisorProgression. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

/-- Two-variable sums in the product `m n`. -/
lemma sum_mn_le (I₁ I₂ : Finset ℕ) (T : ℕ)
    (hI : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ T) (f g : ℕ → ℝ) (B : ℝ)
    (hf : ∀ m, 0 ≤ f m ∧ f m ≤ B) (hg : ∀ n, 0 ≤ g n ∧ g n ≤ B)
    (G : ℕ → ℝ) (hG : ∀ u, 0 ≤ G u) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, G (m * n) * (f m * g n) ≤
      B ^ 2 * ∑ u ∈ Finset.Icc 1 T, G u * (u.divisors.card : ℝ) := by
  classical
  have hB : 0 ≤ B := le_trans (hf 0).1 (hf 0).2
  have h1 : ∑ m ∈ I₁, ∑ n ∈ I₂, G (m * n) * (f m * g n) ≤
      ∑ p ∈ I₁ ×ˢ I₂, B ^ 2 * G (p.1 * p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
    have hfg : f m * g n ≤ B ^ 2 := by
      rw [sq]; exact mul_le_mul (hf m).2 (hg n).2 (hg n).1 hB
    have := hG (m * n)
    nlinarith [mul_nonneg (hf m).1 (hg n).1]
  refine le_trans h1 ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
  have hmaps : ∀ p ∈ I₁ ×ˢ I₂, p.1 * p.2 ∈ Finset.Icc 1 T := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    exact Finset.mem_Icc.mpr (hI p.1 h1 p.2 h2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun u hu => ?_
  have hfib : ∀ p ∈ (I₁ ×ˢ I₂).filter (fun p => p.1 * p.2 = u),
      G (p.1 * p.2) = G u := fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hG u)
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
  have hcard : ((I₁ ×ˢ I₂).filter (fun p => p.1 * p.2 = u)).card ≤ u.divisors.card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hp'.2.symm⟩, by omega⟩
    · intro p hp p' hp' heq
      have hp1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hp2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
      have h1' : p.1 = p'.1 := heq
      have hpos : 0 < p.1 := by
        have := (hI p.1 (Finset.mem_product.mp hp1.1).1 p.2 (Finset.mem_product.mp hp1.1).2).1
        rcases Nat.eq_zero_or_pos p.1 with h | h
        · rw [h] at this; simp at this
        · exact h
      have h2' : p.2 = p'.2 := by
        have : p.1 * p.2 = p.1 * p'.2 := by rw [hp1.2]; rw [h1', hp2.2]
        exact Nat.eq_of_mul_eq_mul_left hpos this
      exact Prod.ext h1' h2'
  exact_mod_cast hcard

/-- Four-fold sums in the products `m n` and `r s`. -/
lemma sum4_le (P : ℕ → ℕ → Prop) [DecidableRel P] (I₁ I₂ : Finset ℕ) (T : ℕ)
    (hI : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ T) (f g : ℕ → ℝ) (B : ℝ)
    (hf : ∀ m, 0 ≤ f m ∧ f m ≤ B) (hg : ∀ n, 0 ≤ g n ∧ g n ≤ B) :
    ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if P (m * n) (r * s) then f m * f r * g n * g s else 0) ≤
      B ^ 4 * ∑ u ∈ Finset.Icc 1 T, ∑ l ∈ Finset.Icc 1 T,
        (if P u l then (u.divisors.card : ℝ) * (l.divisors.card : ℝ) else 0) := by
  classical
  have hB : 0 ≤ B := le_trans (hf 0).1 (hf 0).2
  set H : ℕ → ℝ := fun u => ∑ l ∈ Finset.Icc 1 T,
    (if P u l then (l.divisors.card : ℝ) else 0) with hH
  have hH0 : ∀ u, 0 ≤ H u := fun u => Finset.sum_nonneg fun l _ => by
    split_ifs <;> positivity
  have hinner : ∀ u, ∑ r ∈ I₁, ∑ s ∈ I₂, (if P u (r * s) then 1 else 0) * (f r * g s) ≤
      B ^ 2 * H u := by
    intro u
    have := sum_mn_le I₁ I₂ T hI f g B hf hg (fun l => if P u l then 1 else 0)
      (fun l => by split_ifs <;> norm_num)
    refine le_trans this (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  have e1 : ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      (if P (m * n) (r * s) then f m * f r * g n * g s else 0) =
      ∑ m ∈ I₁, ∑ n ∈ I₂, (∑ r ∈ I₁, ∑ s ∈ I₂,
        (if P (m * n) (r * s) then 1 else 0) * (f r * g s)) * (f m * g n) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [e1]
  have h2 : ∑ m ∈ I₁, ∑ n ∈ I₂, (∑ r ∈ I₁, ∑ s ∈ I₂,
        (if P (m * n) (r * s) then 1 else 0) * (f r * g s)) * (f m * g n) ≤
      ∑ m ∈ I₁, ∑ n ∈ I₂, (B ^ 2 * H (m * n)) * (f m * g n) :=
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_right (hinner _) (mul_nonneg (hf m).1 (hg n).1)
  refine le_trans h2 ?_
  have h3 := sum_mn_le I₁ I₂ T hI f g B hf hg (fun u => B ^ 2 * H u)
    (fun u => mul_nonneg (sq_nonneg B) (hH0 u))
  refine le_trans h3 (le_of_eq ?_)
  rw [show B ^ 4 = B ^ 2 * B ^ 2 by ring, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hH, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-- Sums over a graph `u ↔ l`. -/
lemma sum_graph_le (U : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (S₁ S₂ : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ u, 0 ≤ w u)
    (hS : ∀ u ∈ U, ∀ l ∈ U, P u l → u ∈ S₁ ∧ l ∈ S₂)
    (h1 : ∀ u ∈ U, ∀ l ∈ U, ∀ l' ∈ U, P u l → P u l' → l = l')
    (h2 : ∀ u ∈ U, ∀ u' ∈ U, ∀ l ∈ U, P u l → P u' l → u = u') :
    ∑ u ∈ U, ∑ l ∈ U, (if P u l then w u * w l else 0) ≤
      (∑ u ∈ S₁, w u ^ 2 + ∑ l ∈ S₂, w l ^ 2) / 2 := by
  classical
  have hamgm : ∀ u l, (if P u l then w u * w l else 0) ≤
      ((if P u l then w u ^ 2 else 0) + (if P u l then w l ^ 2 else 0)) / 2 := by
    intro u l
    split_ifs
    · nlinarith [sq_nonneg (w u - w l)]
    · norm_num
  have hA : ∀ u ∈ U, ∑ l ∈ U, (if P u l then w u ^ 2 else 0) ≤
      if u ∈ S₁ then w u ^ 2 else 0 := by
    intro u hu
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (U.filter (fun l => P u l)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun l hl l' hl' => ?_
      have hl1 := Finset.mem_filter.mp hl
      have hl2 := Finset.mem_filter.mp hl'
      exact h1 u hu l hl1.1 l' hl2.1 hl1.2 hl2.2
    rcases Nat.eq_zero_or_pos (U.filter (fun l => P u l)).card with h0 | hpos
    · rw [h0]; split_ifs <;> simp [sq_nonneg]
    · obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
      have hl1 := Finset.mem_filter.mp hl
      rw [if_pos (hS u hu l hl1.1 hl1.2).1]
      have : ((U.filter (fun l => P u l)).card : ℝ) ≤ 1 := by exact_mod_cast hc
      nlinarith [sq_nonneg (w u)]
  have hB : ∀ l ∈ U, ∑ u ∈ U, (if P u l then w l ^ 2 else 0) ≤
      if l ∈ S₂ then w l ^ 2 else 0 := by
    intro l hl
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (U.filter (fun u => P u l)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu u' hu' => ?_
      have hu1 := Finset.mem_filter.mp hu
      have hu2 := Finset.mem_filter.mp hu'
      exact h2 u hu1.1 u' hu2.1 l hl hu1.2 hu2.2
    rcases Nat.eq_zero_or_pos (U.filter (fun u => P u l)).card with h0 | hpos
    · rw [h0]; split_ifs <;> simp [sq_nonneg]
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      have hu1 := Finset.mem_filter.mp hu
      rw [if_pos (hS u hu1.1 l hl hu1.2).2]
      have : ((U.filter (fun u => P u l)).card : ℝ) ≤ 1 := by exact_mod_cast hc
      nlinarith [sq_nonneg (w l)]
  have hsub1 : ∑ u ∈ U, (if u ∈ S₁ then w u ^ 2 else 0) ≤ ∑ u ∈ S₁, w u ^ 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ _ => sq_nonneg _)
  have hsub2 : ∑ l ∈ U, (if l ∈ S₂ then w l ^ 2 else 0) ≤ ∑ l ∈ S₂, w l ^ 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ _ => sq_nonneg _)
  calc ∑ u ∈ U, ∑ l ∈ U, (if P u l then w u * w l else 0)
      ≤ ∑ u ∈ U, ∑ l ∈ U,
          ((if P u l then w u ^ 2 else 0) + (if P u l then w l ^ 2 else 0)) / 2 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun l _ => hamgm u l
    _ = (∑ u ∈ U, ∑ l ∈ U, (if P u l then w u ^ 2 else 0) +
          ∑ u ∈ U, ∑ l ∈ U, (if P u l then w l ^ 2 else 0)) / 2 := by
        rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = (∑ u ∈ U, ∑ l ∈ U, (if P u l then w u ^ 2 else 0) +
          ∑ l ∈ U, ∑ u ∈ U, (if P u l then w l ^ 2 else 0)) / 2 := by
        have hcomm : ∑ u ∈ U, ∑ l ∈ U, (if P u l then w l ^ 2 else 0) =
            ∑ l ∈ U, ∑ u ∈ U, (if P u l then w l ^ 2 else 0) := Finset.sum_comm
        rw [hcomm]
    _ ≤ (∑ u ∈ S₁, w u ^ 2 + ∑ l ∈ S₂, w l ^ 2) / 2 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact add_le_add (le_trans (Finset.sum_le_sum hA) hsub1)
          (le_trans (Finset.sum_le_sum hB) hsub2)

end KcShiftTII.HA
