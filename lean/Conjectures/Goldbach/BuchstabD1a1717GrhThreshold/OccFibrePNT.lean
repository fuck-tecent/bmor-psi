import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccSlice

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/FibrePNT.lean.
The last cut has moved to one third.
-/

/-! Uniform bounds for the last prime in a multiplicative interval.
The lower endpoint is included by slightly enlarging the interval.
The lower power bound gives a common threshold for all nonempty fibres. -/

namespace OC.Grid
open Chebyshev Filter Finset
open scoped Topology

private lemma theta_scale {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun x : ℝ => theta (c*x) / x) atTop (𝓝 c) := by
  rcases hc.eq_or_lt with h | h
  · subst c
    simp only [zero_mul, theta_zero, zero_div]
    exact tendsto_const_nhds
  have ht := (tendsto_theta_div_atTop.comp (tendsto_id.const_mul_atTop h)).const_mul c
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change c * (theta (c*x) / (c*x)) = theta (c*x) / x
  field_simp

private lemma interval_upper {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (he : 0 < e) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ a*X ≤ p ∧ (p:ℝ) ≤ b*X) →
      (∑ p ∈ S, Real.log p) ≤ (b-a+e)*X := by
  let l := max 0 (a-e/2)
  have hl : 0 ≤ l := le_max_left _ _
  have hla : l ≤ a := max_le ha (by linarith)
  have he' : b-l < b-a+e := by linarith [show a-e/2 ≤ l from le_max_right _ _]
  have ht := (theta_scale (ha.trans hab.le)).sub (theta_scale hl)
  filter_upwards [ht.eventually_le_const he', eventually_gt_atTop (0:ℝ)] with X htX hX S hS
  rw [← sub_div, div_le_iff₀ hX] at htX
  apply le_trans _ htX
  have hs : Nat.primesLE ⌊l*X⌋₊ ⊆ Nat.primesLE ⌊b*X⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right (hla.trans hab.le) hX.le))
  rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE,← sum_sdiff_eq_sub hs]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)
  intro p hp
  obtain ⟨hp',hlo,hhi⟩ := hS p hp
  refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hhi,hp'⟩, ?_⟩
  have hlt : l*X < (p:ℝ) := by
    rw [show l = max 0 (a-e/2) from rfl, max_mul_of_nonneg _ _ hX.le, zero_mul]
    exact max_lt (by exact_mod_cast hp'.pos)
      ((mul_lt_mul_of_pos_right (by linarith : a-e/2 < a) hX).trans_le hlo)
  intro h
  exact hlt.not_ge ((Nat.le_floor_iff (mul_nonneg hl hX.le)).mp (Nat.mem_primesLE.mp h).1)

theorem fibre_upper {d n : ℕ} {i : Fin d → ℕ} (hi : 0.08 ≤ remLo n i)
    {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ q : Fin d → ℕ, 0 < val q →
      ((fibre N n i a b q).card : ℝ) * Real.log N ≤
        (b-a+e) * N * (1 / remLo n i) * (1 / (val q : ℝ)) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (interval_upper ha hab he)
  have hr : 0 < remLo n i := by linarith
  have ht := ((tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually_ge_atTop T, eventually_gt_atTop 0] with N hT' hN q hq
  have hq' : (0:ℝ) < val q := by exact_mod_cast hq
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hbe : 0 < b-a+e := by linarith
  rcases (fibre N n i a b q).eq_empty_or_nonempty with hz | ⟨p,hp⟩
  · rw [hz,card_empty,Nat.cast_zero,zero_mul]
    positivity
  let X := (N:ℝ) / val q
  have hX : 0 < X := div_pos hN' hq'
  have hbound (r : ℕ) (h : r ∈ fibre N n i a b q) :
      r.Prime ∧ a*X ≤ r ∧ (r:ℝ) ≤ b*X := by
    obtain ⟨_,hp',_,h₁,h₂⟩ := mem_filter.mp h
    dsimp only [X]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hq', le_div_iff₀ hq', mul_comm (r:ℝ)]
    exact ⟨hp',h₁,h₂⟩
  have hlow : T ≤ X := by
    change T ≤ (N:ℝ) ^ remLo n i / 2 at hT'
    apply hT'.trans
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
    exact (mem_filter.mp hp).2.2.1.trans
      ((hbound p hp).2.2.trans (mul_le_mul_of_nonneg_right hb hX.le))
  have hsum := hT X hlow _ hbound
  have hlogs : (∑ _p ∈ fibre N n i a b q, remLo n i * Real.log N) ≤ (b-a+e)*X := by
    refine le_trans (sum_le_sum ?_) hsum
    intro r h
    rw [← Real.log_rpow hN']
    exact Real.log_le_log (by positivity) (mem_filter.mp h).2.2.1
  rw [sum_const,nsmul_eq_mul] at hlogs
  apply le_of_mul_le_mul_right _ hr
  calc
    _ = ((fibre N n i a b q).card : ℝ) * (remLo n i * Real.log N) := by ring
    _ ≤ (b-a+e)*X := hlogs
    _ = _ := by unfold X; field_simp

end OC.Grid
