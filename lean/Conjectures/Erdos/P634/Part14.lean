import Mathlib
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Defs
import Mathlib.Tactic.LinearCombination
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part13

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_14_01
namespace Erdos634.Draft.NearBaseVertex

open Erdos634.Geometry Erdos634.CertCoord

structure LocalFan (h ℓ L H c₀ : ℝ) where
  C : Type
  E : Type
  c₁ : C
  u0 : C → ℝ
  u1 : C → ℝ
  w0 : C → ℝ
  w1 : C → ℝ
  lu : C → ℝ
  lw : C → ℝ
  n0 : E → ℝ
  n1 : E → ℝ
  v0 : E → ℝ
  v1 : E → ℝ
  lv : E → ℝ
  
  hlu : ∀ c, lu c ^ 2 = u0 c ^ 2 + u1 c ^ 2 ∧ 0 ≤ lu c
  hlw : ∀ c, lw c ^ 2 = w0 c ^ 2 + w1 c ^ 2 ∧ 0 ≤ lw c
  hℓu : ∀ c, ℓ ≤ lu c
  hℓw : ∀ c, ℓ ≤ lw c
  hhu : ∀ c, 0 ≤ h + u1 c
  hhw : ∀ c, 0 ≤ h + w1 c
  hang : ∀ c, -c₀ * lu c * lw c ≤ u0 c * w0 c + u1 c * w1 c
  hind : ∀ c, u0 c * w1 c - u1 c * w0 c ≠ 0
  
  hn : ∀ k, n0 k ^ 2 + n1 k ^ 2 = 1
  hlv : ∀ k, lv k ^ 2 = v0 k ^ 2 + v1 k ^ 2 ∧ 0 ≤ lv k
  hH : ∀ k, H ≤ n0 k * v0 k + n1 k * v1 k
  hL : ∀ k, lv k ≤ L
  hhv : ∀ k, 0 ≤ h + v1 k
  
  cover : ∀ d0 d1 : ℝ,
    (∃ c, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ d0 = s * u0 c + t * w0 c ∧ d1 = s * u1 c + t * w1 c) ∨
    (∃ k, 0 ≤ n0 k * d0 + n1 k * d1)
  disjEE : ∀ k k', k ≠ k' → ∀ d0 d1 : ℝ,
    ¬ (0 < n0 k * d0 + n1 k * d1 ∧ 0 < n0 k' * d0 + n1 k' * d1)
  disjCE : ∀ c k (s t : ℝ), 0 < s → 0 < t →
    n0 k * (s * u0 c + t * w0 c) + n1 k * (s * u1 c + t * w1 c) ≤ 0

theorem flank_P {h ℓ K u0 u1 lu : ℝ} (hh : 0 < h) (hK : K ^ 2 = ℓ ^ 2 - h ^ 2) (hK0 : 0 < K)
    (hlu : lu ^ 2 = u0 ^ 2 + u1 ^ 2) (hlu0 : 0 ≤ lu) (hℓ : ℓ ≤ lu) (hℓ0 : 0 < ℓ)
    (hhu : 0 ≤ h + u1) : 0 ≤ K * u1 + h * u0 ∨ 0 ≤ K * u1 - h * u0 := by
  by_contra hc; push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hu1 : u1 < 0 := by nlinarith
  
  have k1 : h ^ 2 * u0 ^ 2 < K ^ 2 * u1 ^ 2 := by
    have : h * |u0| < -(K * u1) := by
      rcases abs_cases u0 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> linarith
    have h0 : 0 ≤ h * |u0| := by positivity
    have := mul_self_lt_mul_self h0 this
    have e1 : h * |u0| * (h * |u0|) = h ^ 2 * u0 ^ 2 := by
      rw [show h * |u0| * (h * |u0|) = h ^ 2 * (|u0| * |u0|) by ring, abs_mul_abs_self]; ring
    nlinarith
  have k2 : h ^ 2 * ℓ ^ 2 ≤ h ^ 2 * lu ^ 2 := by
    have : ℓ ^ 2 ≤ lu ^ 2 := pow_le_pow_left₀ hℓ0.le hℓ 2
    exact mul_le_mul_of_nonneg_left this (sq_nonneg h)
  rw [hK] at k1
  have hl2 : h ^ 2 * lu ^ 2 = h ^ 2 * u0 ^ 2 + h ^ 2 * u1 ^ 2 := by rw [hlu]; ring
  have k3 : h ^ 2 < u1 ^ 2 := by
    have : ℓ ^ 2 * u1 ^ 2 > h ^ 2 * ℓ ^ 2 := by nlinarith
    have hℓ2 : 0 < ℓ ^ 2 := by positivity
    nlinarith
  nlinarith

set_option maxHeartbeats 400000 in

theorem mixed_false {h ℓ K c₀ u0 u1 w0 w1 lu lw : ℝ} (hh : 0 < h) (hℓ0 : 0 < ℓ)
    (hK : K ^ 2 = ℓ ^ 2 - h ^ 2) (hK0 : 0 < K) (hc₀ : 0 ≤ c₀) (h1 : 2 * h ^ 2 < ℓ ^ 2 * (1 - c₀))
    (hlu : lu ^ 2 = u0 ^ 2 + u1 ^ 2) (hlu0 : 0 ≤ lu) (hℓu : ℓ ≤ lu)
    (hlw : lw ^ 2 = w0 ^ 2 + w1 ^ 2) (hlw0 : 0 ≤ lw) (hℓw : ℓ ≤ lw)
    (hang : -c₀ * lu * lw ≤ u0 * w0 + u1 * w1)
    (hu1 : 0 ≤ K * u1 + h * u0) (hu2 : K * u1 - h * u0 < 0)
    (hw2 : 0 ≤ K * w1 - h * w0) (hw1 : K * w1 + h * w0 < 0) : False := by
  have hu0 : 0 < u0 := by
    have : 0 < h * u0 := by linarith
    exact pos_of_mul_pos_right this hh.le
  have hw0 : w0 < 0 := by
    have : 0 < h * (-w0) := by linarith
    have := pos_of_mul_pos_right this hh.le
    linarith
  
  have au : K * |u1| ≤ h * u0 := by
    rcases abs_cases u1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> linarith
  have aw : K * |w1| ≤ h * (-w0) := by
    rcases abs_cases w1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> linarith
  have a1 : K ^ 2 * (u1 * w1) ≤ h ^ 2 * (u0 * (-w0)) := by
    have p1 : 0 ≤ K * |u1| := by positivity
    have p2 : 0 ≤ K * |w1| := by positivity
    have := mul_le_mul au aw p2 (by positivity)
    have e : K * |u1| * (K * |w1|) = K ^ 2 * |u1 * w1| := by rw [abs_mul]; ring
    have h3 : u1 * w1 ≤ |u1 * w1| := le_abs_self _
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg K)
    linarith
  
  have bu : K * lu ≤ ℓ * u0 := by
    have hsq : (K * lu) ^ 2 ≤ (ℓ * u0) ^ 2 := by
      have : K ^ 2 * u1 ^ 2 ≤ h ^ 2 * u0 ^ 2 := by
        have := mul_le_mul au au (by positivity) (by positivity)
        have e : K * |u1| * (K * |u1|) = K ^ 2 * u1 ^ 2 := by
          rw [show K * |u1| * (K * |u1|) = K ^ 2 * (|u1| * |u1|) by ring, abs_mul_abs_self]; ring
        linarith
      have this' : (ℓ ^ 2 - h ^ 2) * u1 ^ 2 ≤ h ^ 2 * u0 ^ 2 := by rw [← hK]; exact this
      rw [mul_pow, mul_pow, hlu, hK]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (mul_pos hℓ0 hu0).le two_ne_zero).mp hsq
  have bw : K * lw ≤ ℓ * (-w0) := by
    have hsq : (K * lw) ^ 2 ≤ (ℓ * (-w0)) ^ 2 := by
      have : K ^ 2 * w1 ^ 2 ≤ h ^ 2 * w0 ^ 2 := by
        have := mul_le_mul aw aw (by positivity) (mul_pos hh (neg_pos.mpr hw0)).le
        have e : K * |w1| * (K * |w1|) = K ^ 2 * w1 ^ 2 := by
          rw [show K * |w1| * (K * |w1|) = K ^ 2 * (|w1| * |w1|) by ring, abs_mul_abs_self]; ring
        linarith
      have this' : (ℓ ^ 2 - h ^ 2) * w1 ^ 2 ≤ h ^ 2 * w0 ^ 2 := by rw [← hK]; exact this
      rw [mul_pow, mul_pow, hlw, hK]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (mul_pos hℓ0 (neg_pos.mpr hw0)).le
      two_ne_zero).mp hsq
  have d1 : K ^ 2 * (lu * lw) ≤ ℓ ^ 2 * (u0 * (-w0)) := by
    have := mul_le_mul bu bw (by positivity) (mul_pos hℓ0 hu0).le
    linarith
  
  have c1 : K ^ 2 * (u0 * w0 + u1 * w1) ≤ -(K ^ 2 - h ^ 2) * (u0 * (-w0)) := by linarith
  have hKh : 0 < K ^ 2 - h ^ 2 := by
    have := mul_nonneg (sq_nonneg ℓ) hc₀
    linarith
  
  have c2 : ℓ ^ 2 * (u0 * w0 + u1 * w1) ≤ -(K ^ 2 - h ^ 2) * (lu * lw) := by
    have hK2 : 0 < K ^ 2 := by positivity
    have e1 : ℓ ^ 2 * (K ^ 2 * (u0 * w0 + u1 * w1)) ≤ ℓ ^ 2 * (-(K ^ 2 - h ^ 2) * (u0 * (-w0))) :=
      mul_le_mul_of_nonneg_left c1 (by positivity)
    have e2 : (K ^ 2 - h ^ 2) * (K ^ 2 * (lu * lw)) ≤ (K ^ 2 - h ^ 2) * (ℓ ^ 2 * (u0 * (-w0))) :=
      mul_le_mul_of_nonneg_left d1 hKh.le
    have e3 : K ^ 2 * (ℓ ^ 2 * (u0 * w0 + u1 * w1)) ≤ K ^ 2 * (-(K ^ 2 - h ^ 2) * (lu * lw)) := by
      linarith
    exact le_of_mul_le_mul_left e3 hK2
  have hlulw : 0 < lu * lw := by
    have : 0 < lu := lt_of_lt_of_le hℓ0 hℓu
    have : 0 < lw := lt_of_lt_of_le hℓ0 hℓw
    positivity
  have c3 : ℓ ^ 2 * (-c₀ * lu * lw) ≤ ℓ ^ 2 * (u0 * w0 + u1 * w1) :=
    mul_le_mul_of_nonneg_left hang (by positivity)
  rw [hK] at c2
  have : (ℓ ^ 2 - 2 * h ^ 2 - c₀ * ℓ ^ 2) * (lu * lw) ≤ 0 := by linarith
  have hpos : 0 < ℓ ^ 2 - 2 * h ^ 2 - c₀ * ℓ ^ 2 := by linarith
  linarith [mul_pos hpos hlulw]

theorem corner_not_F {h ℓ K c₀ u0 u1 w0 w1 lu lw s t : ℝ} (hh : 0 < h) (hℓ0 : 0 < ℓ)
    (hK : K ^ 2 = ℓ ^ 2 - h ^ 2) (hK0 : 0 < K) (hc₀ : 0 ≤ c₀) (h1 : 2 * h ^ 2 < ℓ ^ 2 * (1 - c₀))
    (hlu : lu ^ 2 = u0 ^ 2 + u1 ^ 2) (hlu0 : 0 ≤ lu) (hℓu : ℓ ≤ lu)
    (hlw : lw ^ 2 = w0 ^ 2 + w1 ^ 2) (hlw0 : 0 ≤ lw) (hℓw : ℓ ≤ lw)
    (hhu : 0 ≤ h + u1) (hhw : 0 ≤ h + w1)
    (hang : -c₀ * lu * lw ≤ u0 * w0 + u1 * w1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hF1 : K * (s * u1 + t * w1) + h * (s * u0 + t * w0) < 0)
    (hF2 : K * (s * u1 + t * w1) - h * (s * u0 + t * w0) < 0) : False := by
  have Pu := flank_P hh hK hK0 hlu hlu0 hℓu hℓ0 hhu
  have Pw := flank_P hh hK hK0 hlw hlw0 hℓw hℓ0 hhw
  have hang' : -c₀ * lw * lu ≤ w0 * u0 + w1 * u1 := by linarith [hang]
  
  have lin1 : 0 ≤ K * u1 + h * u0 → 0 ≤ K * w1 + h * w0 → False := fun a b => by
    have := add_nonneg (mul_nonneg hs a) (mul_nonneg ht b); nlinarith
  have lin2 : 0 ≤ K * u1 - h * u0 → 0 ≤ K * w1 - h * w0 → False := fun a b => by
    have := add_nonneg (mul_nonneg hs a) (mul_nonneg ht b); nlinarith
  rcases Pu with a | a <;> rcases Pw with b | b
  · exact lin1 a b
  · by_cases a2 : 0 ≤ K * u1 - h * u0
    · exact lin2 a2 b
    by_cases b1 : 0 ≤ K * w1 + h * w0
    · exact lin1 a b1
    push Not at a2 b1
    exact mixed_false hh hℓ0 hK hK0 hc₀ h1 hlu hlu0 hℓu hlw hlw0 hℓw hang a a2 b b1
  · by_cases a1 : 0 ≤ K * u1 + h * u0
    · exact lin1 a1 b
    by_cases b2 : 0 ≤ K * w1 - h * w0
    · exact lin2 a b2
    push Not at a1 b2
    exact mixed_false hh hℓ0 hK hK0 hc₀ h1 hlw hlw0 hℓw hlu hlu0 hℓu hang' b b2 a a1
  · exact lin2 a b

theorem exists_F_across {h ℓ K n0 n1 : ℝ} (hh : 0 < h) (hK : K ^ 2 = ℓ ^ 2 - h ^ 2) (hK0 : 0 < K)
    (hn : n0 ^ 2 + n1 ^ 2 = 1) (hn1 : n1 ≤ 0) (hsteep : h ^ 2 < ℓ ^ 2 * n0 ^ 2) :
    ∃ d0 d1 : ℝ, K * d1 + h * d0 < 0 ∧ K * d1 - h * d0 < 0 ∧ n0 * d0 + n1 * d1 < 0 := by
  
  have hn0 : n0 ≠ 0 := by rintro rfl; nlinarith
  have hbd0 : n0 ^ 2 ≤ 1 := by nlinarith
  have hbd1 : n1 ^ 2 ≤ 1 := by nlinarith
  have habs0 : |n0| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact hbd0
  have habs1 : |n1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact hbd1
  have hgap : h * (-n1) < K * |n0| := by
    have hsq : (h * (-n1)) ^ 2 < (K * |n0|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, hK]; nlinarith
    have : 0 ≤ K * |n0| := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 this hsq
  set g := K * |n0| - h * (-n1) with hg
  have hg0 : 0 < g := by linarith
  set δ := g / (2 * (K + h)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδg : δ * (K + h) < g := by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  
  have hpert : δ * (K * (-n1) + h * |n0|) ≤ δ * (K + h) := by
    apply mul_le_mul_of_nonneg_left _ hδ0.le
    have : -n1 ≤ 1 := by have := neg_le_abs n1; linarith
    nlinarith [mul_le_mul_of_nonneg_left this hK0.le, mul_le_mul_of_nonneg_left habs0 hh.le]
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · 
    have ha : |n0| = -n0 := abs_of_neg hneg
    refine ⟨-n1 - δ * n0, n0 - δ * n1, ?_, ?_, ?_⟩
    · rw [ha] at hg hpert; nlinarith [mul_pos hh hδ0]
    · rw [ha] at hg hpert; nlinarith [mul_pos hh hδ0]
    · have : n0 * (-n1 - δ * n0) + n1 * (n0 - δ * n1) = -δ := by linear_combination (-δ) * hn
      linarith
  · 
    have ha : |n0| = n0 := abs_of_pos hpos
    refine ⟨n1 - δ * n0, -n0 - δ * n1, ?_, ?_, ?_⟩
    · rw [ha] at hg hpert; nlinarith [mul_pos hh hδ0]
    · rw [ha] at hg hpert; nlinarith [mul_pos hh hδ0]
    · have : n0 * (n1 - δ * n0) + n1 * (-n0 - δ * n1) = -δ := by linear_combination (-δ) * hn
      linarith

theorem third_vertex_below {h ℓ L H n0 n1 v0 v1 lv : ℝ} (hh : 0 < h) (hℓ0 : 0 < ℓ) (hH0 : 0 ≤ H)
    (hL0 : 0 ≤ L) (hn : n0 ^ 2 + n1 ^ 2 = 1) (hn1 : n1 ≤ 0) (htilt : ℓ ^ 2 * n0 ^ 2 ≤ h ^ 2)
    (hlv : lv ^ 2 = v0 ^ 2 + v1 ^ 2) (hlv0 : 0 ≤ lv) (hLv : lv ≤ L) (hHv : H ≤ n0 * v0 + n1 * v1)
    (h2 : h ^ 2 * ((ℓ + L) ^ 2 + H ^ 2) < H ^ 2 * ℓ ^ 2) : h + v1 < 0 := by
  set a := -n1 * v0 + n0 * v1 with ha
  set b := n0 * v0 + n1 * v1 with hb
  have hv1 : v1 = a * n0 + b * n1 := by rw [ha, hb]; linear_combination (-v1) * hn
  have hab : a ^ 2 + b ^ 2 = lv ^ 2 := by rw [ha, hb, hlv]; linear_combination (v0 ^ 2 + v1 ^ 2) * hn
  
  have haL : |a| ≤ L := by
    have : a ^ 2 ≤ L ^ 2 := by nlinarith [pow_le_pow_left₀ hlv0 hLv 2, sq_nonneg b]
    exact (pow_le_pow_iff_left₀ (abs_nonneg a) hL0 two_ne_zero).mp (by rw [sq_abs]; exact this)
  have hn0h : ℓ * |n0| ≤ h := by
    have : (ℓ * |n0|) ^ 2 ≤ h ^ 2 := by rw [mul_pow, sq_abs]; exact htilt
    exact (pow_le_pow_iff_left₀ (by positivity) hh.le two_ne_zero).mp this
  
  have t1 : ℓ * (a * n0) ≤ L * h := by
    have : ℓ * (a * n0) ≤ |a| * (ℓ * |n0|) := by
      have : a * n0 ≤ |a| * |n0| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith
    have : |a| * (ℓ * |n0|) ≤ L * h := mul_le_mul haL hn0h (by positivity) hL0
    linarith
  
  have t2 : b * n1 ≤ H * n1 := by nlinarith
  
  have t3 : h * (ℓ + L) < ℓ * H * (-n1) := by
    have hn1sq : ℓ ^ 2 - h ^ 2 ≤ ℓ ^ 2 * n1 ^ 2 := by nlinarith
    have hsq : (h * (ℓ + L)) ^ 2 < (ℓ * H * (-n1)) ^ 2 := by
      have : H ^ 2 * (ℓ ^ 2 - h ^ 2) ≤ H ^ 2 * (ℓ ^ 2 * n1 ^ 2) :=
        mul_le_mul_of_nonneg_left hn1sq (sq_nonneg H)
      nlinarith
    have : 0 ≤ ℓ * H * (-n1) := by
      have : 0 ≤ -n1 := by linarith
      positivity
    exact lt_of_pow_lt_pow_left₀ 2 this hsq
  have : ℓ * (h + v1) < 0 := by
    rw [hv1]; nlinarith
  by_contra hc; push Not at hc
  nlinarith

set_option maxHeartbeats 400000 in

theorem nb_of_fan {h ℓ L H c₀ : ℝ} (F : LocalFan h ℓ L H c₀) (hh : 0 < h) (hℓ0 : 0 < ℓ)
    (hH0 : 0 ≤ H) (hL0 : 0 ≤ L) (hc₀ : 0 ≤ c₀) (h1 : 2 * h ^ 2 < ℓ ^ 2 * (1 - c₀))
    (h2 : h ^ 2 * ((ℓ + L) ^ 2 + H ^ 2) < H ^ 2 * ℓ ^ 2) : False := by
  have hhℓ : h ^ 2 < ℓ ^ 2 := by nlinarith
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ K ^ 2 = ℓ ^ 2 - h ^ 2 :=
    ⟨√(ℓ ^ 2 - h ^ 2), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  
  have noC : ∀ c (s t d0 d1 : ℝ), 0 ≤ s → 0 ≤ t → d0 = s * F.u0 c + t * F.w0 c →
      d1 = s * F.u1 c + t * F.w1 c → K * d1 + h * d0 < 0 → K * d1 - h * d0 < 0 → False := by
    intro c s t d0 d1 hs ht e0 e1 hF1 hF2
    subst e0 e1
    exact corner_not_F hh hℓ0 hK hK0 hc₀ h1 (F.hlu c).1 (F.hlu c).2 (F.hℓu c) (F.hlw c).1
      (F.hlw c).2 (F.hℓw c) (F.hhu c) (F.hhw c) (F.hang c) hs ht hF1 hF2
  
  have edgeF : ∀ d0 d1 : ℝ, K * d1 + h * d0 < 0 → K * d1 - h * d0 < 0 →
      ∃ k, 0 ≤ F.n0 k * d0 + F.n1 k * d1 := by
    intro d0 d1 hF1 hF2
    rcases F.cover d0 d1 with ⟨c, s, t, hs, ht, e0, e1⟩ | hk
    · exact (noC c s t d0 d1 hs ht e0 e1 hF1 hF2).elim
    · exact hk
  
  obtain ⟨k₁, hk₁⟩ := edgeF 0 (-1) (by nlinarith) (by nlinarith)
  have hn1 : F.n1 k₁ ≤ 0 := by linarith
  
  have htilt : ℓ ^ 2 * F.n0 k₁ ^ 2 ≤ h ^ 2 := by
    by_contra hsteep; push Not at hsteep
    obtain ⟨d0, d1, hF1, hF2, hneg⟩ := exists_F_across hh hK hK0 (F.hn k₁) hn1 hsteep
    obtain ⟨k₂, hk₂⟩ := edgeF d0 d1 hF1 hF2
    have hne : k₁ ≠ k₂ := by rintro rfl; linarith
    
    have hopp : F.n0 k₁ * F.n0 k₂ + F.n1 k₁ * F.n1 k₂ ≤ -1 := by
      by_contra hc; push Not at hc
      apply F.disjEE k₁ k₂ hne (F.n0 k₁ + F.n0 k₂) (F.n1 k₁ + F.n1 k₂)
      have e1 := F.hn k₁; have e2 := F.hn k₂
      constructor <;> nlinarith
    have hsum0 : F.n0 k₁ + F.n0 k₂ = 0 ∧ F.n1 k₁ + F.n1 k₂ = 0 := by
      have e1 := F.hn k₁; have e2 := F.hn k₂
      have : (F.n0 k₁ + F.n0 k₂) ^ 2 + (F.n1 k₁ + F.n1 k₂) ^ 2 ≤ 0 := by nlinarith
      constructor <;> nlinarith [sq_nonneg (F.n0 k₁ + F.n0 k₂), sq_nonneg (F.n1 k₁ + F.n1 k₂)]
    
    have q1 := F.disjCE F.c₁ k₁ 1 1 one_pos one_pos
    have q2 := F.disjCE F.c₁ k₂ 1 1 one_pos one_pos
    have q3 := F.disjCE F.c₁ k₁ 2 1 two_pos one_pos
    have q4 := F.disjCE F.c₁ k₂ 2 1 two_pos one_pos
    have e0 : F.n0 k₂ = -F.n0 k₁ := by linarith [hsum0.1]
    have e1' : F.n1 k₂ = -F.n1 k₁ := by linarith [hsum0.2]
    rw [e0, e1'] at q2 q4
    have hu : F.n0 k₁ * F.u0 F.c₁ + F.n1 k₁ * F.u1 F.c₁ = 0 := by linarith
    have hw : F.n0 k₁ * F.w0 F.c₁ + F.n1 k₁ * F.w1 F.c₁ = 0 := by linarith
    apply F.hind F.c₁
    have hn := F.hn k₁
    have x0 : F.n0 k₁ * (F.u0 F.c₁ * F.w1 F.c₁ - F.u1 F.c₁ * F.w0 F.c₁) = 0 := by
      linear_combination F.w1 F.c₁ * hu - F.u1 F.c₁ * hw
    have x1 : F.n1 k₁ * (F.u0 F.c₁ * F.w1 F.c₁ - F.u1 F.c₁ * F.w0 F.c₁) = 0 := by
      linear_combination -(F.w0 F.c₁) * hu + F.u0 F.c₁ * hw
    linear_combination (-(F.u0 F.c₁ * F.w1 F.c₁ - F.u1 F.c₁ * F.w0 F.c₁)) * hn
      + F.n0 k₁ * x0 + F.n1 k₁ * x1
  
  have hb := third_vertex_below hh hℓ0 hH0 hL0 (F.hn k₁) hn1 htilt (F.hlv k₁).1 (F.hlv k₁).2
    (F.hL k₁) (F.hH k₁) h2
  linarith [F.hhv k₁]

def fan_example : LocalFan 1 1 1 1 0 where
  C := Bool
  E := Unit
  c₁ := true
  u0 := fun c => if c then 1 else 0
  u1 := fun c => if c then 0 else 1
  w0 := fun c => if c then 0 else -1
  w1 := fun c => if c then 1 else 0
  lu := fun _ => 1
  lw := fun _ => 1
  n0 := fun _ => 0
  n1 := fun _ => -1
  v0 := fun _ => 0
  v1 := fun _ => -1
  lv := fun _ => 1
  hlu := by intro c; cases c <;> norm_num
  hlw := by intro c; cases c <;> norm_num
  hℓu := by intro c; norm_num
  hℓw := by intro c; norm_num
  hhu := by intro c; cases c <;> norm_num
  hhw := by intro c; cases c <;> norm_num
  hang := by intro c; cases c <;> norm_num
  hind := by intro c; cases c <;> norm_num
  hn := by intro k; norm_num
  hlv := by intro k; norm_num
  hH := by intro k; norm_num
  hL := by intro k; norm_num
  hhv := by intro k; norm_num
  cover := by
    intro d0 d1
    by_cases hd1 : d1 ≤ 0
    · right; exact ⟨(), by show (0:ℝ) ≤ 0 * d0 + -1 * d1; linarith⟩
    · left
      push Not at hd1
      by_cases hd0 : 0 ≤ d0
      · exact ⟨true, d0, d1, hd0, hd1.le, by simp, by simp⟩
      · push Not at hd0
        exact ⟨false, d1, -d0, hd1.le, by linarith, by simp, by simp⟩
  disjEE := by intro k k' hkk'; exact absurd (Subsingleton.elim k k') hkk'
  disjCE := by
    intro c k s t hs ht
    cases c
    · show (0:ℝ) * (s * 0 + t * -1) + -1 * (s * 1 + t * 0) ≤ 0
      linarith
    · show (0:ℝ) * (s * 1 + t * 0) + -1 * (s * 0 + t * 1) ≤ 0
      linarith

theorem cross_apply (u v : Plane) : cross u v = u 0 * v 1 - u 1 * v 0 := rfl

theorem dist_sq' (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem basis_apply (T : Tri) (j : Fin 3) : T.basis j = T.pts j := rfl

theorem coord_self (T : Tri) (j : Fin 3) : T.basis.coord j (T.pts j) = 1 := by
  rw [← basis_apply]; exact T.basis.coord_apply_eq j

theorem coord_other (T : Tri) {i j : Fin 3} (h : i ≠ j) : T.basis.coord i (T.pts j) = 0 := by
  rw [← basis_apply]; exact T.basis.coord_apply_ne h

theorem coord_det (T : Tri) (m : Fin 3) (y : Plane) :
    T.basis.coord m y * T.det = cross (T.pts (m + 2) - T.pts (m + 1)) (y - T.pts (m + 1)) := by
  have h := T.coord_mul_det (m + 1) y
  have e1 : m + 1 + 2 = m := by fin_cases m <;> rfl
  have e2 : m + 1 + 1 = m + 2 := by fin_cases m <;> rfl
  rw [e1, e2] at h; exact h

theorem mem_interior_of_pos (T : Tri) {z : Plane} (h : ∀ i, 0 < T.basis.coord i z) :
    z ∈ interior T.carrier := by
  obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos h
  exact mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩

theorem mem_carrier_iff (T : Tri) (y : Plane) : y ∈ T.carrier ↔ ∀ i, 0 ≤ T.basis.coord i y := by
  rw [T.carrier_eq_nonneg_coord]; rfl

noncomputable def sgn (T : Tri) : ℝ := if 0 < T.det then 1 else -1

theorem sgn_mul_det_pos (T : Tri) : 0 < sgn T * T.det := by
  unfold sgn; split_ifs with h
  · linarith
  · have := T.det_ne_zero
    have : T.det < 0 := lt_of_le_of_ne (not_lt.mp h) this
    linarith

theorem sgn_sq (T : Tri) : sgn T ^ 2 = 1 := by unfold sgn; split_ifs <;> norm_num

theorem edge_interior (T : Tri) (m : Fin 3) {x : Plane} (h1 : 0 < T.basis.coord (m + 1) x)
    (h2 : 0 < T.basis.coord (m + 2) x) :
    ∃ ρ > 0, ∀ z, dist z x < ρ → 0 < T.basis.coord m z → z ∈ interior T.carrier := by
  obtain ⟨ρ, hρ, heq⟩ := T.inter_ball_eq_halfplane m h1 h2
  refine ⟨ρ, hρ, fun z hz hm => ?_⟩
  have hopen : IsOpen ({y | 0 < T.basis.coord m y} ∩ Metric.ball x ρ) :=
    (isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)).inter
      Metric.isOpen_ball
  refine mem_interior.mpr ⟨_, fun y hy => ?_, hopen, ⟨hm, hz⟩⟩
  have : y ∈ {y | 0 ≤ T.basis.coord m y} ∩ Metric.ball x ρ :=
    ⟨(show 0 < T.basis.coord m y from hy.1).le, hy.2⟩
  rw [← heq] at this; exact this.1

theorem coord_det_shift (T : Tri) (m : Fin 3) (x D : Plane) (ε : ℝ) :
    T.basis.coord m (x + ε • D) * T.det
      = T.basis.coord m x * T.det + ε * cross (T.pts (m + 2) - T.pts (m + 1)) D := by
  rw [coord_det, coord_det]
  simp only [cross_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem corner_cone (T : Tri) (k : Fin 3) {x D : Plane} (hx : T.pts k = x) {ε : ℝ} (hε : 0 < ε)
    (hy : x + ε • D ∈ T.carrier) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      D 0 = s * (T.pts (k + 1) 0 - x 0) + t * (T.pts (k + 2) 0 - x 0) ∧
      D 1 = s * (T.pts (k + 1) 1 - x 1) + t * (T.pts (k + 2) 1 - x 1) := by
  have hc := (mem_carrier_iff T _).mp hy
  have hΔ : cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det := T.det_cyclic k
  have hdet := T.det_ne_zero
  have h1 := coord_det_shift T (k + 1) x D ε
  have h2 := coord_det_shift T (k + 2) x D ε
  have e1 : k + 1 + 2 = k := by fin_cases k <;> rfl
  have e2 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have e3 : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl
  have e4 : k + 2 + 1 = k := by fin_cases k <;> rfl
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have hx1 : T.basis.coord (k + 1) x = 0 := by
    rw [← hx]; exact coord_other T (by fin_cases k <;> decide)
  have hx2 : T.basis.coord (k + 2) x = 0 := by
    rw [← hx]; exact coord_other T (by fin_cases k <;> decide)
  rw [hx1, zero_mul, zero_add] at h1
  rw [hx2, zero_mul, zero_add] at h2
  set c1 := T.basis.coord (k + 1) (x + ε • D)
  set c2 := T.basis.coord (k + 2) (x + ε • D)
  refine ⟨c1 / ε, c2 / ε, div_nonneg (hc _) hε.le, div_nonneg (hc _) hε.le, ?_, ?_⟩
  · rw [← hx]
    simp only [cross_apply, PiLp.sub_apply] at hΔ h1 h2
    have key : (D 0 * ε) * T.det
        = (c1 * (T.pts (k + 1) 0 - T.pts k 0) + c2 * (T.pts (k + 2) 0 - T.pts k 0)) * T.det := by
      rw [← hΔ] at h1 h2 ⊢
      linear_combination (-(T.pts (k + 1) 0 - T.pts k 0)) * h1 + (-(T.pts (k + 2) 0 - T.pts k 0)) * h2
    have := mul_right_cancel₀ hdet key
    field_simp
    linarith
  · rw [← hx]
    simp only [cross_apply, PiLp.sub_apply] at hΔ h1 h2
    have key : (D 1 * ε) * T.det
        = (c1 * (T.pts (k + 1) 1 - T.pts k 1) + c2 * (T.pts (k + 2) 1 - T.pts k 1)) * T.det := by
      rw [← hΔ] at h1 h2 ⊢
      linear_combination (-(T.pts (k + 1) 1 - T.pts k 1)) * h1 + (-(T.pts (k + 2) 1 - T.pts k 1)) * h2
    have := mul_right_cancel₀ hdet key
    field_simp
    linarith

theorem corner_interior (T : Tri) (k : Fin 3) {x : Plane} (hx : T.pts k = x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) (hε1 : ε * (s + t) < 1) :
    x + ε • (s • (T.pts (k + 1) - x) + t • (T.pts (k + 2) - x)) ∈ interior T.carrier := by
  set D := s • (T.pts (k + 1) - x) + t • (T.pts (k + 2) - x) with hD
  have hΔ : cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det := T.det_cyclic k
  have hdet := T.det_ne_zero
  have h0 := coord_det_shift T k x D ε
  have h1 := coord_det_shift T (k + 1) x D ε
  have h2 := coord_det_shift T (k + 2) x D ε
  have e1 : k + 1 + 2 = k := by fin_cases k <;> rfl
  have e2 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have e3 : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl
  have e4 : k + 2 + 1 = k := by fin_cases k <;> rfl
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have hx0 : T.basis.coord k x = 1 := by rw [← hx]; exact coord_self T k
  have hx1 : T.basis.coord (k + 1) x = 0 := by
    rw [← hx]; exact coord_other T (by fin_cases k <;> decide)
  have hx2 : T.basis.coord (k + 2) x = 0 := by
    rw [← hx]; exact coord_other T (by fin_cases k <;> decide)
  rw [hx0] at h0; rw [hx1] at h1; rw [hx2] at h2
  rw [← hx] at hD
  subst hx
  simp only [hD, cross_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at h0 h1 h2 hΔ
  have c0 : T.basis.coord k (T.pts k + ε • D) * T.det = (1 - ε * (s + t)) * T.det := by
    rw [h0, ← hΔ]; ring
  have c1 : T.basis.coord (k + 1) (T.pts k + ε • D) * T.det = (ε * s) * T.det := by
    rw [h1, ← hΔ]; ring
  have c2 : T.basis.coord (k + 2) (T.pts k + ε • D) * T.det = (ε * t) * T.det := by
    rw [h2, ← hΔ]; ring
  have q0 := mul_right_cancel₀ hdet c0
  have q1 := mul_right_cancel₀ hdet c1
  have q2 := mul_right_cancel₀ hdet c2
  apply mem_interior_of_pos
  have hfin : ∀ i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by
    intro i; fin_cases k <;> fin_cases i <;> decide
  intro i
  rcases hfin i with rfl | rfl | rfl
  · rw [q0]; linarith
  · rw [q1]; positivity
  · rw [q2]; positivity

theorem cover_tile {n : ℕ} (T : Fin n → Tri) (x : Plane) {r : ℝ} (hr : 0 < r)
    (hcov : Metric.ball x r ⊆ ⋃ i, (T i).carrier) (hn : 0 < n) {D : Plane} (hD : D ≠ 0) :
    ∃ (i : Fin n) (ε : ℝ), 0 < ε ∧ x ∈ (T i).carrier ∧ x + ε • D ∈ (T i).carrier := by
  classical
  let f : Fin n → ℝ := fun i => if x ∈ (T i).carrier then 1 else Metric.infDist x (T i).carrier
  have hf : ∀ i, 0 < f i := by
    intro i
    by_cases h : x ∈ (T i).carrier
    · simp [f, h]
    · simp only [f, h, if_false]
      exact ((T i).isCompact.isClosed.notMem_iff_infDist_pos
        ⟨(T i).pts 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩).mp h
  obtain ⟨ρ, hρ, hle⟩ := exists_common_radius hn f hf
  have hDn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  set δ := min ρ r / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδρ : δ < ρ := by have := min_le_left ρ r; linarith
  have hδr : δ < r := by have := min_le_right ρ r; linarith
  set ε := δ / ‖D‖ with hεdef
  have hε : 0 < ε := by positivity
  have hdist : dist (x + ε • D) x = δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le, hεdef,
      div_mul_cancel₀ _ hDn.ne']
  have hy : x + ε • D ∈ Metric.ball x r := by rw [Metric.mem_ball, hdist]; exact hδr
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
  refine ⟨i, ε, hε, ?_, hi⟩
  by_contra hxi
  have h1 : Metric.infDist x (T i).carrier ≤ dist x (x + ε • D) := Metric.infDist_le_dist_of_mem hi
  have h2 : ρ ≤ Metric.infDist x (T i).carrier := by
    have := hle i; simp only [f, hxi, if_false] at this; exact this
  rw [dist_comm, hdist] at h1
  linarith

theorem dist_add_smul (x V : Plane) {ε : ℝ} (hε : 0 ≤ ε) : dist (x + ε • V) x = ε * ‖V‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]

theorem small_eps (V : Plane) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ε < B ∧ ε * ‖V‖ < ρ := by
  have hN := norm_nonneg V
  refine ⟨min (B / 2) (ρ / (2 * (‖V‖ + 1))), by positivity, ?_, ?_⟩
  · have := min_le_left (B / 2) (ρ / (2 * (‖V‖ + 1))); linarith
  · have h1 := min_le_right (B / 2) (ρ / (2 * (‖V‖ + 1)))
    have h2 : min (B / 2) (ρ / (2 * (‖V‖ + 1))) * ‖V‖ ≤ ρ / (2 * (‖V‖ + 1)) * ‖V‖ :=
      mul_le_mul_of_nonneg_right h1 hN
    have h3 : ρ / (2 * (‖V‖ + 1)) * ‖V‖ < ρ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith

theorem abs_det (T : Tri) : |T.det| = sgn T * T.det := by
  unfold sgn; split_ifs with h
  · rw [abs_of_pos h]; ring
  · have : T.det < 0 := lt_of_le_of_ne (not_lt.mp h) T.det_ne_zero
    rw [abs_of_neg this]; ring

theorem normal_dot (T : Tri) (m : Fin 3) (el : ℝ) (D : Plane) :
    (-(sgn T) * (T.pts (m + 2) 1 - T.pts (m + 1) 1) / el) * D 0
      + (sgn T * (T.pts (m + 2) 0 - T.pts (m + 1) 0) / el) * D 1
      = sgn T * cross (T.pts (m + 2) - T.pts (m + 1)) D / el := by
  simp only [cross_apply, PiLp.sub_apply]; ring

theorem el_pos (T : Tri) (m : Fin 3) : 0 < dist (T.pts (m + 2)) (T.pts (m + 1)) :=
  dist_pos.mpr (T.indep.injective.ne (by fin_cases m <;> decide))

theorem hn_h (T : Tri) (m : Fin 3) :
    (-(sgn T) * (T.pts (m + 2) 1 - T.pts (m + 1) 1) / dist (T.pts (m + 2)) (T.pts (m + 1))) ^ 2
      + (sgn T * (T.pts (m + 2) 0 - T.pts (m + 1) 0) / dist (T.pts (m + 2)) (T.pts (m + 1))) ^ 2
      = 1 := by
  have hel := el_pos T m
  have hsq := dist_sq' (T.pts (m + 2)) (T.pts (m + 1))
  have hs := sgn_sq T
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), hsq]
  linear_combination ((T.pts (m + 2) 0 - T.pts (m + 1) 0) ^ 2
    + (T.pts (m + 2) 1 - T.pts (m + 1) 1) ^ 2) * hs

theorem hind_h (T : Tri) (k : Fin 3) {x : Plane} (hk : T.pts k = x) :
    (T.pts (k + 1) 0 - x 0) * (T.pts (k + 2) 1 - x 1)
      - (T.pts (k + 1) 1 - x 1) * (T.pts (k + 2) 0 - x 0) ≠ 0 := by
  have h := T.det_cyclic k
  rw [hk] at h
  simp only [cross_apply, PiLp.sub_apply] at h
  rw [h]; exact T.det_ne_zero

theorem hH_h (T : Tri) (m : Fin 3) {x : Plane} {H : ℝ} (hx0 : T.basis.coord m x = 0)
    (halt : H * dist (T.pts (m + 1)) (T.pts (m + 2))
      ≤ |cross (T.pts (m + 1) - T.pts m) (T.pts (m + 2) - T.pts m)|) :
    H ≤ (-(sgn T) * (T.pts (m + 2) 1 - T.pts (m + 1) 1) / dist (T.pts (m + 2)) (T.pts (m + 1)))
          * (T.pts m 0 - x 0)
      + (sgn T * (T.pts (m + 2) 0 - T.pts (m + 1) 0) / dist (T.pts (m + 2)) (T.pts (m + 1)))
          * (T.pts m 1 - x 1) := by
  have hel := el_pos T m
  have hd := normal_dot T m (dist (T.pts (m + 2)) (T.pts (m + 1))) (T.pts m - x)
  simp only [PiLp.sub_apply] at hd
  rw [hd]
  have c1 := coord_det T m (T.pts m)
  have c2 := coord_det T m x
  rw [coord_self] at c1
  rw [hx0] at c2
  have hcr : cross (T.pts (m + 2) - T.pts (m + 1)) (T.pts m - x) = T.det := by
    simp only [cross_apply, PiLp.sub_apply] at c1 c2 ⊢
    linear_combination -c1 + c2
  rw [hcr, le_div_iff₀ hel, ← abs_det]
  rw [T.det_cyclic m, dist_comm] at halt
  exact halt

theorem hL_h (T : Tri) (m : Fin 3) {x : Plane} {L : ℝ} (hx : x ∈ T.carrier)
    (hlong : ∀ j k, dist (T.pts j) (T.pts k) ≤ L) : dist (T.pts m) x ≤ L := by
  have hsub : Set.range T.pts ⊆ Metric.closedBall (T.pts m) L := by
    rintro _ ⟨j, rfl⟩; rw [Metric.mem_closedBall]; exact hlong j m
  have := convexHull_min hsub (convex_closedBall _ _) hx
  rw [Metric.mem_closedBall, dist_comm] at this; exact this

theorem edge_cone_dir (T : Tri) (m : Fin 3) {x D : Plane} (hx0 : T.basis.coord m x = 0)
    {ε : ℝ} (hε : 0 < ε) (hy : x + ε • D ∈ T.carrier) :
    0 ≤ sgn T * cross (T.pts (m + 2) - T.pts (m + 1)) D := by
  have hc := ((mem_carrier_iff T _).mp hy) m
  have h := coord_det_shift T m x D ε
  rw [hx0, zero_mul, zero_add] at h
  have hp := sgn_mul_det_pos T
  have : 0 ≤ ε * (sgn T * cross (T.pts (m + 2) - T.pts (m + 1)) D) := by
    have : ε * (sgn T * cross (T.pts (m + 2) - T.pts (m + 1)) D)
        = T.basis.coord m (x + ε • D) * (sgn T * T.det) := by linear_combination (sgn T) * h.symm
    rw [this]; positivity
  by_contra hneg; push Not at hneg
  have := mul_neg_of_pos_of_neg hε hneg
  linarith

theorem edge_open_interior (T : Tri) (m : Fin 3) {x : Plane} (hx0 : T.basis.coord m x = 0)
    (hpos : ∀ j, j ≠ m → 0 < T.basis.coord j x) :
    ∃ ρ > 0, ∀ (D : Plane) (ε : ℝ), 0 < ε → ε * ‖D‖ < ρ →
      0 < sgn T * cross (T.pts (m + 2) - T.pts (m + 1)) D → x + ε • D ∈ interior T.carrier := by
  obtain ⟨ρ, hρ, hint⟩ := edge_interior T m (hpos _ (by fin_cases m <;> decide))
    (hpos _ (by fin_cases m <;> decide))
  refine ⟨ρ, hρ, fun D ε hε hεD hc => hint _ (by rw [dist_add_smul x D hε.le]; exact hεD) ?_⟩
  have h := coord_det_shift T m x D ε
  rw [hx0, zero_mul, zero_add] at h
  have hp := sgn_mul_det_pos T
  have e : T.basis.coord m (x + ε • D) * (sgn T * T.det)
      = ε * (sgn T * cross (T.pts (m + 2) - T.pts (m + 1)) D) := by linear_combination (sgn T) * h
  have : 0 < T.basis.coord m (x + ε • D) * (sgn T * T.det) := by rw [e]; positivity
  exact pos_of_mul_pos_left this hp.le

theorem vertex_not_edge (T : Tri) (k : Fin 3) {x : Plane} (hk : T.pts k = x) (m : Fin 3)
    (hpos : ∀ j, j ≠ m → 0 < T.basis.coord j x) : False := by
  have h1 : T.basis.coord (k + 1) x = 0 := by
    rw [← hk]; exact coord_other T (by fin_cases k <;> decide)
  have h2 : T.basis.coord (k + 2) x = 0 := by
    rw [← hk]; exact coord_other T (by fin_cases k <;> decide)
  by_cases hm : k + 1 = m
  · have := hpos (k + 2) (by rw [← hm]; fin_cases k <;> decide)
    linarith
  · have := hpos (k + 1) hm
    linarith

theorem succ_ne' (k : Fin 3) : k + 1 ≠ k := by fin_cases k <;> decide
theorem succ_succ_ne' (k : Fin 3) : k + 2 ≠ k := by fin_cases k <;> decide

theorem localFan_of_tiles {n : ℕ} (T : Fin n → Tri) (x : Plane) {r : ℝ} (hr : 0 < r)
    (hcov : Metric.ball x r ⊆ ⋃ i, (T i).carrier)
    (hdisj : Pairwise fun i j => Disjoint (interior (T i).carrier) (interior (T j).carrier))
    (hup : ∀ i k, 0 ≤ (T i).pts k 1) (hcorner : ∃ i k, (T i).pts k = x)
    {ℓ L H c₀ : ℝ}
    (hside : ∀ i j k, j ≠ k → ℓ ≤ dist ((T i).pts j) ((T i).pts k))
    (hlong : ∀ i j k, dist ((T i).pts j) ((T i).pts k) ≤ L)
    (hcos : ∀ i (j : Fin 3), -c₀ * dist ((T i).pts (j + 1)) ((T i).pts j)
        * dist ((T i).pts (j + 2)) ((T i).pts j)
      ≤ ((T i).pts (j + 1) 0 - (T i).pts j 0) * ((T i).pts (j + 2) 0 - (T i).pts j 0)
        + ((T i).pts (j + 1) 1 - (T i).pts j 1) * ((T i).pts (j + 2) 1 - (T i).pts j 1))
    (halt : ∀ i (j : Fin 3), H * dist ((T i).pts (j + 1)) ((T i).pts (j + 2))
      ≤ |cross ((T i).pts (j + 1) - (T i).pts j) ((T i).pts (j + 2) - (T i).pts j)|) :
    Nonempty (LocalFan (x 1) ℓ L H c₀) := by
  classical
  obtain ⟨i₀, k₀, hk₀⟩ := hcorner
  have hn : 0 < n := Fin.pos i₀
  exact ⟨{
    C := {p : Fin n × Fin 3 // (T p.1).pts p.2 = x}
    E := {p : Fin n × Fin 3 //
      (T p.1).basis.coord p.2 x = 0 ∧ ∀ j, j ≠ p.2 → 0 < (T p.1).basis.coord j x}
    c₁ := ⟨(i₀, k₀), hk₀⟩
    u0 := fun c => (T c.1.1).pts (c.1.2 + 1) 0 - x 0
    u1 := fun c => (T c.1.1).pts (c.1.2 + 1) 1 - x 1
    w0 := fun c => (T c.1.1).pts (c.1.2 + 2) 0 - x 0
    w1 := fun c => (T c.1.1).pts (c.1.2 + 2) 1 - x 1
    lu := fun c => dist ((T c.1.1).pts (c.1.2 + 1)) x
    lw := fun c => dist ((T c.1.1).pts (c.1.2 + 2)) x
    n0 := fun p => -(sgn (T p.1.1)) * ((T p.1.1).pts (p.1.2 + 2) 1 - (T p.1.1).pts (p.1.2 + 1) 1)
      / dist ((T p.1.1).pts (p.1.2 + 2)) ((T p.1.1).pts (p.1.2 + 1))
    n1 := fun p => sgn (T p.1.1) * ((T p.1.1).pts (p.1.2 + 2) 0 - (T p.1.1).pts (p.1.2 + 1) 0)
      / dist ((T p.1.1).pts (p.1.2 + 2)) ((T p.1.1).pts (p.1.2 + 1))
    v0 := fun p => (T p.1.1).pts p.1.2 0 - x 0
    v1 := fun p => (T p.1.1).pts p.1.2 1 - x 1
    lv := fun p => dist ((T p.1.1).pts p.1.2) x
    hlu := fun c => ⟨dist_sq' _ _, dist_nonneg⟩
    hlw := fun c => ⟨dist_sq' _ _, dist_nonneg⟩
    hℓu := fun c => by
      have := hside c.1.1 (c.1.2 + 1) c.1.2 (succ_ne' _)
      rw [c.2] at this; exact this
    hℓw := fun c => by
      have := hside c.1.1 (c.1.2 + 2) c.1.2 (succ_succ_ne' _)
      rw [c.2] at this; exact this
    hhu := fun c => by
      have := hup c.1.1 (c.1.2 + 1)
      show 0 ≤ x 1 + ((T c.1.1).pts (c.1.2 + 1) 1 - x 1); linarith
    hhw := fun c => by
      have := hup c.1.1 (c.1.2 + 2)
      show 0 ≤ x 1 + ((T c.1.1).pts (c.1.2 + 2) 1 - x 1); linarith
    hang := fun c => by
      have := hcos c.1.1 c.1.2
      rw [c.2] at this; exact this
    hind := fun c => hind_h (T c.1.1) c.1.2 c.2
    hn := fun p => hn_h (T p.1.1) p.1.2
    hlv := fun p => ⟨dist_sq' _ _, dist_nonneg⟩
    hH := fun p => hH_h (T p.1.1) p.1.2 p.2.1 (halt p.1.1 p.1.2)
    hL := fun p => by
      apply hL_h (T p.1.1) p.1.2 _ (hlong p.1.1)
      rw [mem_carrier_iff]
      intro j
      by_cases hj : j = p.1.2
      · rw [hj, p.2.1]
      · exact (p.2.2 j hj).le
    hhv := fun p => by
      have := hup p.1.1 p.1.2
      show 0 ≤ x 1 + ((T p.1.1).pts p.1.2 1 - x 1); linarith
    cover := by
      intro d0 d1
      by_cases hd : d0 = 0 ∧ d1 = 0
      · left
        refine ⟨⟨(i₀, k₀), hk₀⟩, 0, 0, le_rfl, le_rfl, ?_, ?_⟩
        · simp [hd.1]
        · simp [hd.2]
      · have hD : mkPt d0 d1 ≠ 0 := by
          intro h; apply hd
          have h0 := congrArg (fun v : Plane => v 0) h
          have h1 := congrArg (fun v : Plane => v 1) h
          simp only [mkPt_zero, mkPt_one] at h0 h1
          exact ⟨by simpa using h0, by simpa using h1⟩
        obtain ⟨i, ε, hε, hxi, hyi⟩ := cover_tile T x hr hcov hn hD
        by_cases hv : ∃ k, (T i).pts k = x
        · obtain ⟨k, hk⟩ := hv
          obtain ⟨s, t, hs, ht, h0, h1⟩ := corner_cone (T i) k hk hε hyi
          left
          refine ⟨⟨(i, k), hk⟩, s, t, hs, ht, ?_, ?_⟩
          · simpa using h0
          · simpa using h1
        · push Not at hv
          rcases (T i).classify (fun k h => hv k h.symm) with hall | ⟨m, hm0, hmpos⟩ | ⟨k, hneg⟩
          · exfalso
            have hne : i ≠ i₀ := by rintro rfl; exact hv k₀ hk₀
            obtain ⟨ρ, hρ, hsub⟩ := (T i).ball_subset_of_pos hall
            obtain ⟨τ, hτ, hτB, hτV⟩ := small_eps ((1 : ℝ) • ((T i₀).pts (k₀ + 1) - x)
              + (1 : ℝ) • ((T i₀).pts (k₀ + 2) - x)) hρ (B := 1 / 2) (by norm_num)
            have hz1 := corner_interior (T i₀) k₀ hk₀ one_pos one_pos hτ (by linarith)
            have hz2 : x + τ • ((1 : ℝ) • ((T i₀).pts (k₀ + 1) - x)
                + (1 : ℝ) • ((T i₀).pts (k₀ + 2) - x)) ∈ interior (T i).carrier := by
              apply interior_maximal hsub Metric.isOpen_ball
              rw [Metric.mem_ball, dist_add_smul _ _ hτ.le]; exact hτV
            exact Set.disjoint_left.mp (hdisj hne) hz2 hz1
          · right
            refine ⟨⟨(i, m), hm0, hmpos⟩, ?_⟩
            have hc := edge_cone_dir (T i) m hm0 hε hyi
            have hd' := normal_dot (T i) m (dist ((T i).pts (m + 2)) ((T i).pts (m + 1))) (mkPt d0 d1)
            simp only [mkPt_zero, mkPt_one] at hd'
            have hel := el_pos (T i) m
            have : 0 ≤ sgn (T i) * cross ((T i).pts (m + 2) - (T i).pts (m + 1)) (mkPt d0 d1)
                / dist ((T i).pts (m + 2)) ((T i).pts (m + 1)) := div_nonneg hc hel.le
            beta_reduce
            linarith
          · exfalso
            have := ((mem_carrier_iff _ _).mp hxi) k
            linarith
    disjEE := by
      rintro ⟨⟨i, m⟩, hm0, hmpos⟩ ⟨⟨i', m'⟩, hm0', hmpos'⟩ hpp' d0 d1 ⟨h, h'⟩
      beta_reduce at h h'
      by_cases hii : i = i'
      · subst hii
        by_cases hmm : m = m'
        · subst hmm; exact hpp' rfl
        · have := hmpos m' (Ne.symm hmm)
          linarith
      · have hd1 := normal_dot (T i) m (dist ((T i).pts (m + 2)) ((T i).pts (m + 1))) (mkPt d0 d1)
        have hd2 := normal_dot (T i') m' (dist ((T i').pts (m' + 2)) ((T i').pts (m' + 1)))
          (mkPt d0 d1)
        simp only [mkPt_zero, mkPt_one] at hd1 hd2
        have hel1 := el_pos (T i) m
        have hel2 := el_pos (T i') m'
        have hc1 : 0 < sgn (T i) * cross ((T i).pts (m + 2) - (T i).pts (m + 1)) (mkPt d0 d1) := by
          have : 0 < sgn (T i) * cross ((T i).pts (m + 2) - (T i).pts (m + 1)) (mkPt d0 d1)
              / dist ((T i).pts (m + 2)) ((T i).pts (m + 1)) := by linarith
          exact (div_pos_iff_of_pos_right hel1).mp this
        have hc2 : 0 < sgn (T i') * cross ((T i').pts (m' + 2) - (T i').pts (m' + 1))
            (mkPt d0 d1) := by
          have : 0 < sgn (T i') * cross ((T i').pts (m' + 2) - (T i').pts (m' + 1)) (mkPt d0 d1)
              / dist ((T i').pts (m' + 2)) ((T i').pts (m' + 1)) := by linarith
          exact (div_pos_iff_of_pos_right hel2).mp this
        obtain ⟨ρ, hρ, hint⟩ := edge_open_interior (T i) m hm0 hmpos
        obtain ⟨ρ', hρ', hint'⟩ := edge_open_interior (T i') m' hm0' hmpos'
        obtain ⟨ε, hε, -, hεD⟩ := small_eps (mkPt d0 d1) (lt_min hρ hρ') one_pos
        exact Set.disjoint_left.mp (hdisj hii)
          (hint _ ε hε (lt_of_lt_of_le hεD (min_le_left _ _)) hc1)
          (hint' _ ε hε (lt_of_lt_of_le hεD (min_le_right _ _)) hc2)
    disjCE := by
      rintro ⟨⟨j, k⟩, hk⟩ ⟨⟨i, m⟩, hm0, hmpos⟩ s t hs ht
      beta_reduce
      by_contra hcon; push Not at hcon
      have hij : i ≠ j := by
        intro hh; subst hh; exact vertex_not_edge _ k hk m hmpos
      have hV0 : (s • ((T j).pts (k + 1) - x) + t • ((T j).pts (k + 2) - x)) 0
          = s * ((T j).pts (k + 1) 0 - x 0) + t * ((T j).pts (k + 2) 0 - x 0) := by simp
      have hV1 : (s • ((T j).pts (k + 1) - x) + t • ((T j).pts (k + 2) - x)) 1
          = s * ((T j).pts (k + 1) 1 - x 1) + t * ((T j).pts (k + 2) 1 - x 1) := by simp
      have hd := normal_dot (T i) m (dist ((T i).pts (m + 2)) ((T i).pts (m + 1)))
        (s • ((T j).pts (k + 1) - x) + t • ((T j).pts (k + 2) - x))
      rw [hV0, hV1] at hd
      have hel := el_pos (T i) m
      have hc : 0 < sgn (T i) * cross ((T i).pts (m + 2) - (T i).pts (m + 1))
          (s • ((T j).pts (k + 1) - x) + t • ((T j).pts (k + 2) - x)) := by
        have : 0 < sgn (T i) * cross ((T i).pts (m + 2) - (T i).pts (m + 1))
            (s • ((T j).pts (k + 1) - x) + t • ((T j).pts (k + 2) - x))
            / dist ((T i).pts (m + 2)) ((T i).pts (m + 1)) := by linarith
        exact (div_pos_iff_of_pos_right hel).mp this
      obtain ⟨ρ, hρ, hint⟩ := edge_open_interior (T i) m hm0 hmpos
      obtain ⟨ε, hε, hεB, hεV⟩ := small_eps
        (s • ((T j).pts (k + 1) - x) + t • ((T j).pts (k + 2) - x)) hρ (B := 1 / (s + t))
        (by positivity)
      have hst : 0 < s + t := by linarith
      have hz1 := corner_interior (T j) k hk hs ht hε (by
        rw [lt_div_iff₀ hst] at hεB; linarith)
      have hz2 := hint _ ε hε hεV hc
      exact Set.disjoint_left.mp (hdisj hij) hz2 hz1 }⟩

theorem nb_tiles {n : ℕ} (T : Fin n → Tri) (x : Plane) {r : ℝ} (hr : 0 < r)
    (hcov : Metric.ball x r ⊆ ⋃ i, (T i).carrier)
    (hdisj : Pairwise fun i j => Disjoint (interior (T i).carrier) (interior (T j).carrier))
    (hup : ∀ i k, 0 ≤ (T i).pts k 1) (hcorner : ∃ i k, (T i).pts k = x)
    {ℓ L H c₀ : ℝ}
    (hside : ∀ i j k, j ≠ k → ℓ ≤ dist ((T i).pts j) ((T i).pts k))
    (hlong : ∀ i j k, dist ((T i).pts j) ((T i).pts k) ≤ L)
    (hcos : ∀ i (j : Fin 3), -c₀ * dist ((T i).pts (j + 1)) ((T i).pts j)
        * dist ((T i).pts (j + 2)) ((T i).pts j)
      ≤ ((T i).pts (j + 1) 0 - (T i).pts j 0) * ((T i).pts (j + 2) 0 - (T i).pts j 0)
        + ((T i).pts (j + 1) 1 - (T i).pts j 1) * ((T i).pts (j + 2) 1 - (T i).pts j 1))
    (halt : ∀ i (j : Fin 3), H * dist ((T i).pts (j + 1)) ((T i).pts (j + 2))
      ≤ |cross ((T i).pts (j + 1) - (T i).pts j) ((T i).pts (j + 2) - (T i).pts j)|)
    (hh : 0 < x 1) (hℓ0 : 0 < ℓ) (hH0 : 0 ≤ H) (hL0 : 0 ≤ L) (hc₀ : 0 ≤ c₀)
    (h1 : 2 * x 1 ^ 2 < ℓ ^ 2 * (1 - c₀))
    (h2 : x 1 ^ 2 * ((ℓ + L) ^ 2 + H ^ 2) < H ^ 2 * ℓ ^ 2) : False := by
  obtain ⟨F⟩ := localFan_of_tiles T x hr hcov hdisj hup hcorner hside hlong hcos halt
  exact nb_of_fan F hh hℓ0 hH0 hL0 hc₀ h1 h2

theorem plane_ext'' {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simpa

theorem carrier_sub {T : Tri} {a b c : ℝ} (hv : ∀ i, c ≤ a * T.pts i 0 + b * T.pts i 1) :
    ∀ y ∈ T.carrier, c ≤ a * y 0 + b * y 1 := by
  have hconv : Convex ℝ {p : Plane | c ≤ a * p 0 + b * p 1} := by
    intro p hp q hq s t hs ht hst
    simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    have e : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hp hs, mul_le_mul_of_nonneg_left hq ht]
  have hsub : Set.range T.pts ⊆ {p : Plane | c ≤ a * p 0 + b * p 1} := by
    rintro _ ⟨i, rfl⟩; exact hv i
  exact fun y hy => convexHull_min hsub hconv hy

theorem disjoint_of_sides {T T' : Tri} {a b c : ℝ} (hab : 0 < a ^ 2 + b ^ 2)
    (h1 : ∀ y ∈ T.carrier, c ≤ a * y 0 + b * y 1)
    (h2 : ∀ y ∈ T'.carrier, a * y 0 + b * y 1 ≤ c) :
    Disjoint (interior T.carrier) (interior T'.carrier) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have e1 := h1 z (interior_subset hz)
  have e2 := h2 z (interior_subset hz')
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  set v := mkPt a b
  set ε := δ / (2 * (‖v‖ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hin : z - ε • v ∈ Metric.ball z δ := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hε0.le, hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have := h1 _ (interior_subset (hball hin))
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v, mkPt_zero, mkPt_one] at this
  nlinarith

noncomputable def Q0 : Tri := mkTri 0 5 1 5 0 6 (by norm_num [det3])
noncomputable def Q1 : Tri := mkTri 0 5 0 6 (-1) 5 (by norm_num [det3])
noncomputable def Q2 : Tri := mkTri 0 5 (-1) 5 0 4 (by norm_num [det3])
noncomputable def Q3 : Tri := mkTri 0 5 0 4 1 5 (by norm_num [det3])
noncomputable def QT : Fin 4 → Tri := ![Q0, Q1, Q2, Q3]

theorem cos_ge_neg_one (p q r : Plane) :
    -1 * dist p q * dist r q ≤ (p 0 - q 0) * (r 0 - q 0) + (p 1 - q 1) * (r 1 - q 1) := by
  have h1 := dist_sq' p q
  have h2 := dist_sq' r q
  have hd1 := dist_nonneg (x := p) (y := q)
  have hd2 := dist_nonneg (x := r) (y := q)
  set u0 := p 0 - q 0; set u1 := p 1 - q 1; set w0 := r 0 - q 0; set w1 := r 1 - q 1
  have hsq : (u0 * w0 + u1 * w1) ^ 2 ≤ (dist p q * dist r q) ^ 2 := by
    rw [mul_pow, h1, h2]; nlinarith [sq_nonneg (u0 * w1 - u1 * w0)]
  have := abs_le_of_sq_le_sq' hsq (by positivity)
  linarith [this.1]

theorem tiles_witness :
    Nonempty (LocalFan ((mkPt 0 5) 1) 0
      (∑ i : Fin 4, ∑ j : Fin 3, ∑ k : Fin 3, dist ((QT i).pts j) ((QT i).pts k)) 0 1) := by
  apply localFan_of_tiles QT (mkPt 0 5) (r := 1 / 2) (by norm_num)
  · 
    intro y hy
    rw [Metric.mem_ball] at hy
    have hy2 : dist y (mkPt 0 5) ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hy dist_nonneg two_ne_zero
    rw [dist_sq'] at hy2
    simp only [mkPt_zero, mkPt_one] at hy2
    have ha1 : y 0 < 1 / 2 := by nlinarith [sq_nonneg (y 1 - 5)]
    have ha2 : -(1 / 2) < y 0 := by nlinarith [sq_nonneg (y 1 - 5)]
    have hb1 : y 1 - 5 < 1 / 2 := by nlinarith [sq_nonneg (y 0)]
    have hb2 : -(1 / 2) < y 1 - 5 := by nlinarith [sq_nonneg (y 0)]
    have hy' : y = mkPt (y 0) (y 1) := plane_ext'' (by simp) (by simp)
    rw [Set.mem_iUnion]
    rcases le_total 0 (y 0) with h0 | h0 <;> rcases le_total 5 (y 1) with h1 | h1
    · refine ⟨0, ?_⟩; rw [hy']
      exact mem_carrier_of_dets (x₀ := 0) (y₀ := 5) (x₁ := 1) (y₁ := 5) (x₂ := 0) (y₂ := 6)
        (by norm_num [det3]) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)
        (by simp only [det3]; nlinarith)
    · refine ⟨3, ?_⟩; rw [hy']
      exact mem_carrier_of_dets (x₀ := 0) (y₀ := 5) (x₁ := 0) (y₁ := 4) (x₂ := 1) (y₂ := 5)
        (by norm_num [det3]) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)
        (by simp only [det3]; nlinarith)
    · refine ⟨1, ?_⟩; rw [hy']
      exact mem_carrier_of_dets (x₀ := 0) (y₀ := 5) (x₁ := 0) (y₁ := 6) (x₂ := -1) (y₂ := 5)
        (by norm_num [det3]) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)
        (by simp only [det3]; nlinarith)
    · refine ⟨2, ?_⟩; rw [hy']
      exact mem_carrier_of_dets (x₀ := 0) (y₀ := 5) (x₁ := -1) (y₁ := 5) (x₂ := 0) (y₂ := 4)
        (by norm_num [det3]) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)
        (by simp only [det3]; nlinarith)
  · 
    have s0x : ∀ y ∈ Q0.carrier, 0 ≤ 1 * y 0 + 0 * y 1 := carrier_sub (by
      intro j; fin_cases j <;> norm_num [Q0, mkTri])
    have s0y : ∀ y ∈ Q0.carrier, 5 ≤ 0 * y 0 + 1 * y 1 := carrier_sub (by
      intro j; fin_cases j <;> norm_num [Q0, mkTri])
    have s1x : ∀ y ∈ Q1.carrier, 0 ≤ (-1) * y 0 + 0 * y 1 := carrier_sub (by
      intro j; fin_cases j <;> norm_num [Q1, mkTri])
    have s1y : ∀ y ∈ Q1.carrier, 5 ≤ 0 * y 0 + 1 * y 1 := carrier_sub (by
      intro j; fin_cases j <;> norm_num [Q1, mkTri])
    have s2x : ∀ y ∈ Q2.carrier, 0 ≤ (-1) * y 0 + 0 * y 1 := carrier_sub (by
      intro j; fin_cases j <;> norm_num [Q2, mkTri])
    have s2y : ∀ y ∈ Q2.carrier, -5 ≤ 0 * y 0 + (-1) * y 1 := carrier_sub (by
      intro j; fin_cases j <;> norm_num [Q2, mkTri])
    have s3x : ∀ y ∈ Q3.carrier, 0 ≤ 1 * y 0 + 0 * y 1 := carrier_sub (by
      intro j; fin_cases j <;> norm_num [Q3, mkTri])
    have s3y : ∀ y ∈ Q3.carrier, -5 ≤ 0 * y 0 + (-1) * y 1 := carrier_sub (by
      intro j; fin_cases j <;> norm_num [Q3, mkTri])
    have lx : ∀ T T' : Tri, (∀ y ∈ T.carrier, 0 ≤ 1 * y 0 + 0 * y 1) →
        (∀ y ∈ T'.carrier, 0 ≤ (-1) * y 0 + 0 * y 1) →
        Disjoint (interior T.carrier) (interior T'.carrier) := by
      intro T T' hi hj
      exact disjoint_of_sides (a := 1) (b := 0) (c := 0) (by norm_num) hi
        (fun y hy => by have := hj y hy; linarith)
    have ly : ∀ T T' : Tri, (∀ y ∈ T.carrier, 5 ≤ 0 * y 0 + 1 * y 1) →
        (∀ y ∈ T'.carrier, -5 ≤ 0 * y 0 + (-1) * y 1) →
        Disjoint (interior T.carrier) (interior T'.carrier) := by
      intro T T' hi hj
      exact disjoint_of_sides (a := 0) (b := 1) (c := 5) (by norm_num) hi
        (fun y hy => by have := hj y hy; linarith)
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact lx _ _ s0x s1x | exact lx _ _ s0x s2x | exact lx _ _ s3x s1x | exact lx _ _ s3x s2x
      | exact (lx _ _ s0x s1x).symm | exact (lx _ _ s0x s2x).symm
      | exact (lx _ _ s3x s1x).symm | exact (lx _ _ s3x s2x).symm
      | exact ly _ _ s0y s3y | exact ly _ _ s1y s2y | exact (ly _ _ s0y s3y).symm
      | exact (ly _ _ s1y s2y).symm
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [QT, Q0, Q1, Q2, Q3, mkTri]
  · exact ⟨0, 0, rfl⟩
  · intro i j k _; exact dist_nonneg
  · intro i j k
    exact (Finset.single_le_sum (f := fun k => dist ((QT i).pts j) ((QT i).pts k))
      (fun _ _ => dist_nonneg) (Finset.mem_univ k)).trans
      ((Finset.single_le_sum (f := fun j => ∑ k : Fin 3, dist ((QT i).pts j) ((QT i).pts k))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (f := fun i => ∑ j : Fin 3, ∑ k : Fin 3, dist ((QT i).pts j) ((QT i).pts k))
          (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)))
          (Finset.mem_univ i)))
  · intro i j; exact cos_ge_neg_one _ _ _
  · intro i j; rw [zero_mul]; exact abs_nonneg _

end Erdos634.Draft.NearBaseVertex
end PackMod_14_01

section PackMod_14_02
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSPhi

open DirichletCharacter
open Erdos634.LemmaSC (bracket eulerPrimes)
open Erdos634.DirichletCRT (conductor_eq primitiveCharacter_eq)

theorem changeLevel_nat {d n : ℕ} (hd : d ∣ n) (ω : DirichletCharacter ℂ d) (b : ℕ)
    (hb : b.Coprime n) : changeLevel hd ω (b : ZMod n) = ω (b : ZMod d) := by
  have := changeLevel_eq_cast_of_dvd ω hd (ZMod.unitOfCoprime b hb)
  rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd] at this
  exact this

theorem primChar_nat_of_isPrimitive {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ.IsPrimitive) (b : ℕ) : ψ.primitiveCharacter (b : ZMod ψ.conductor) = ψ (b : ZMod N) := by
  have hc : ψ.conductor = N := hψ
  by_cases hb : b.Coprime N
  · conv_rhs => rw [← changeLevel_primitiveCharacter ψ]
    rw [changeLevel_nat _ _ b hb]
  · have h1 : ¬ IsUnit (b : ZMod ψ.conductor) := by rw [ZMod.isUnit_iff_coprime, hc]; exact hb
    have h2 : ¬ IsUnit (b : ZMod N) := by rw [ZMod.isUnit_iff_coprime]; exact hb
    rw [MulChar.map_nonunit _ h1, MulChar.map_nonunit _ h2]

theorem primChar_mul_nat {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁.Coprime m₂)
    {χ : DirichletCharacter ℂ (m₁ * m₂)} {ψ : DirichletCharacter ℂ m₁} {η : DirichletCharacter ℂ m₂}
    (hχ : χ = changeLevel (Nat.dvd_mul_right m₁ m₂) ψ * changeLevel (Nat.dvd_mul_left m₂ m₁) η)
    (b : ℕ) :
    χ.primitiveCharacter (b : ZMod χ.conductor) =
      ψ.primitiveCharacter (b : ZMod ψ.conductor) * η.primitiveCharacter (b : ZMod η.conductor) := by
  haveI : NeZero (m₁ * m₂) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hc := conductor_eq h hχ
  rw [primitiveCharacter_eq h hχ, MulChar.coeToFun_mul, Pi.mul_apply]
  by_cases hb : b.Coprime χ.conductor
  · have hb' := hb; rw [hc] at hb'
    rw [changeLevel_nat _ _ b hb, changeLevel_nat _ _ b hb]
  · have h1 : ¬ IsUnit (b : ZMod χ.conductor) := by rw [ZMod.isUnit_iff_coprime]; exact hb
    rw [MulChar.map_nonunit _ h1, MulChar.map_nonunit _ h1, zero_mul]
    rw [hc, Nat.coprime_mul_iff_right, not_and_or] at hb
    rcases hb with hb | hb
    · rw [MulChar.map_nonunit ψ.primitiveCharacter (by rw [ZMod.isUnit_iff_coprime]; exact hb),
        zero_mul]
    · rw [MulChar.map_nonunit η.primitiveCharacter (by rw [ZMod.isUnit_iff_coprime]; exact hb),
        mul_zero]

section Comp
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m] (hr : 1 ≤ r) (hpm : ¬ p ∣ m)
  {ψ : DirichletCharacter ℂ (p ^ r)} (hψ : ψ.IsPrimitive) (η : DirichletCharacter ℂ m)

instance neZero_pr : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
instance neZero_prm : NeZero (p ^ r * m) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩

theorem cop_pr (hpm : ¬ p ∣ m) : (p ^ r).Coprime m :=
  Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm)

noncomputable abbrev chi (ψ : DirichletCharacter ℂ (p ^ r)) (η : DirichletCharacter ℂ m) :
    DirichletCharacter ℂ (p ^ r * m) :=
  changeLevel (Nat.dvd_mul_right (p ^ r) m) ψ * changeLevel (Nat.dvd_mul_left m (p ^ r)) η

include hpm hψ in
theorem conductor_chi : (chi ψ η).conductor = p ^ r * η.conductor := by
  rw [conductor_eq (cop_pr hpm) rfl, show ψ.conductor = p ^ r from hψ]

def dm (m a : ℕ) : ℕ := m / m.gcd a

include hr hpm hψ in

theorem bracket_p_dvd (a : ℕ) (ha : p ∣ a) : bracket (chi ψ η) a = 0 := by
  unfold bracket
  rw [if_neg]
  rw [conductor_chi hpm hψ η]
  intro hdv
  set n := p ^ r * m
  have hg : n.gcd a ∣ n := Nat.gcd_dvd_left n a
  have h1 : p ^ r ∣ n / n.gcd a := dvd_trans (Nat.dvd_mul_right _ _) hdv
  have h2 : p ^ r * n.gcd a ∣ n := by
    have := Nat.mul_dvd_mul_right h1 (n.gcd a)
    rwa [Nat.div_mul_cancel hg] at this
  have h3 : n.gcd a ∣ m := (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos r) h2)
  have h4 : p ∣ n.gcd a := Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m) ha
  exact hpm (dvd_trans h4 h3)

include hpm in
theorem gcd_eq (a : ℕ) (ha : ¬ p ∣ a) : (p ^ r * m).gcd a = m.gcd a :=
  Nat.Coprime.gcd_mul_left_cancel m (Nat.Coprime.pow_left r
    ((Nat.Prime.coprime_iff_not_dvd hp.out).2 ha))

include hpm in
theorem euler_eq (d f : ℕ) (hd : d ∣ m) (hd0 : d ≠ 0) (hf0 : f ≠ 0) :
    eulerPrimes (p ^ r * d) (p ^ r * f) = eulerPrimes d f := by
  ext ℓ
  simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors]
  have hP0 : p ^ r ≠ 0 := NeZero.ne _
  constructor
  · rintro ⟨⟨hl, hdv, -⟩, hn⟩
    have hlp : ¬ ℓ ∣ p ^ r := fun h' => hn (dvd_mul_of_dvd_left h' _)
    refine ⟨⟨hl, (hl.dvd_mul.1 hdv).resolve_left hlp, hd0⟩, fun h' => hn (dvd_mul_of_dvd_right h' _)⟩
  · rintro ⟨⟨hl, hdv, -⟩, hn⟩
    refine ⟨⟨hl, dvd_mul_of_dvd_right hdv _, Nat.mul_ne_zero hP0 hd0⟩, fun h' => ?_⟩
    rcases hl.dvd_mul.1 h' with h' | h'
    · have := (Nat.prime_dvd_prime_iff_eq hl hp.out).1 (hl.dvd_of_dvd_pow h')
      subst this; exact hpm (dvd_trans hdv hd)
    · exact hn h'

include hpm hψ in

theorem bracket_unit (a : ℕ) (ha : ¬ p ∣ a) :
    bracket (chi ψ η) a =
      if η.conductor ∣ dm m a then
        ((m.totient : ℂ) / (dm m a).totient) * ψ ((a / m.gcd a : ℕ) : ZMod (p ^ r))
          * η.primitiveCharacter ((a / m.gcd a : ℕ) : ZMod η.conductor)
          * ∏ ℓ ∈ eulerPrimes (dm m a) η.conductor,
              (1 - ψ⁻¹ (ℓ : ZMod (p ^ r)) * η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor))
      else 0 := by
  have hcop := cop_pr (r := r) hpm
  have hg := gcd_eq (r := r) hpm a ha
  have hdm : dm m a ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m a)
  have hd0 : dm m a ≠ 0 := by
    intro h0
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left m a)
    rw [show m / m.gcd a = 0 from h0, zero_mul] at this
    exact NeZero.ne m this.symm
  have hnd : p ^ r * m / m.gcd a = p ^ r * dm m a := Nat.mul_div_assoc _ (Nat.gcd_dvd_left m a)
  have hP : 0 < p ^ r := pow_pos hp.out.pos r
  unfold bracket
  rw [hg, hnd]
  by_cases hf : η.conductor ∣ dm m a
  · rw [if_pos (by rw [conductor_chi hpm hψ η]; exact Nat.mul_dvd_mul_left _ hf), if_pos hf]
    have hE : eulerPrimes (p ^ r * dm m a) (chi ψ η).conductor = eulerPrimes (dm m a) η.conductor := by
      rw [conductor_chi hpm hψ η]; exact euler_eq hpm _ _ hdm hd0 (conductor_ne_zero η)
    have hT : (((p ^ r * m).totient : ℕ) : ℂ) / ((p ^ r * dm m a).totient : ℕ)
        = (m.totient : ℂ) / (dm m a).totient := by
      rw [Nat.totient_mul hcop, Nat.totient_mul (hcop.coprime_dvd_right hdm)]
      push_cast
      exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.totient_pos.2 hP).ne')
    rw [hE, hT, primChar_mul_nat (cop_pr hpm) rfl, primChar_nat_of_isPrimitive hψ]
    have hprod : ∀ ℓ ∈ eulerPrimes (dm m a) η.conductor,
        (1 - (chi ψ η).primitiveCharacter⁻¹ (ℓ : ZMod (chi ψ η).conductor))
          = (1 - ψ⁻¹ (ℓ : ZMod (p ^ r)) * η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor)) := by
      intro ℓ _
      simp only [MulChar.inv_apply_eq_inv']
      rw [primChar_mul_nat (cop_pr hpm) rfl, primChar_nat_of_isPrimitive hψ, mul_inv]
    rw [prod_congr rfl hprod]
    ring
  · rw [if_neg hf, if_neg]
    intro h
    rw [conductor_chi hpm hψ η] at h
    exact hf (Nat.dvd_of_mul_dvd_mul_left hP h)

include hpm hψ in

theorem bracket_I (a β γ : ℕ) (ha : ¬ p ∣ a)
    (hbg : a / m.gcd a ≡ β * dm m a + p ^ r * γ [MOD p ^ r * dm m a]) :
    bracket (chi ψ η) a = η.primitiveCharacter ((p ^ r : ℕ) : ZMod η.conductor) *
      if η.conductor ∣ dm m a then
        ((m.totient : ℂ) / (dm m a).totient) * η.primitiveCharacter (γ : ZMod η.conductor)
          * ψ ((β * dm m a : ℕ) : ZMod (p ^ r))
          * ∏ ℓ ∈ eulerPrimes (dm m a) η.conductor,
              (1 - ψ⁻¹ (ℓ : ZMod (p ^ r)) * η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor))
      else 0 := by
  rw [bracket_unit hpm hψ η a ha]
  by_cases hf : η.conductor ∣ dm m a
  · rw [if_pos hf, if_pos hf]
    have h1 : ((a / m.gcd a : ℕ) : ZMod (p ^ r)) = ((β * dm m a : ℕ) : ZMod (p ^ r)) := by
      rw [ZMod.natCast_eq_natCast_iff]
      refine (hbg.of_mul_right _).trans ?_
      show (HMod.hMod ((β * dm m a + p ^ r * γ)) (p ^ r)) = (HMod.hMod ((β * dm m a)) (p ^ r))
      exact Nat.add_mul_mod_self_left _ _ _
    have h2 : ((a / m.gcd a : ℕ) : ZMod η.conductor)
        = ((p ^ r : ℕ) : ZMod η.conductor) * (γ : ZMod η.conductor) := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (hbg.of_dvd (dvd_mul_of_dvd_right hf _))]
      push_cast
      rw [(ZMod.natCast_eq_zero_iff _ _).2 hf, mul_zero, zero_add]
    rw [h1, h2, map_mul]
    ring
  · rw [if_neg hf, if_neg hf, mul_zero]

theorem sum_indicator {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (L x : ZMod N) (hL : IsUnit L) :
    ∑ u : (ZMod N)ˣ, ψ (u : ZMod N) * (if (u : ZMod N) * L = x then 1 else 0) = ψ x * (ψ L)⁻¹ := by
  by_cases hx : IsUnit x
  · obtain ⟨Lu, rfl⟩ := hL
    obtain ⟨xu, rfl⟩ := hx
    set u0 : (ZMod N)ˣ := xu * Lu⁻¹
    have hu0 : ((u0 : (ZMod N)ˣ) : ZMod N) * (Lu : ZMod N) = xu := by
      rw [← Units.val_mul, inv_mul_cancel_right]
    rw [sum_eq_single u0]
    · rw [if_pos hu0, mul_one]
      have hψL : ψ (Lu : ZMod N) ≠ 0 := Erdos634.DirichletCRT.unit_val_ne_zero ψ _
      rw [eq_mul_inv_iff_mul_eq₀ hψL, ← map_mul, hu0]
    · intro u _ hne
      rw [if_neg, mul_zero]
      intro h
      apply hne
      have : (((u * Lu : (ZMod N)ˣ)) : ZMod N) = ((u0 * Lu : (ZMod N)ˣ) : ZMod N) := by
        rw [Units.val_mul, Units.val_mul, h, hu0]
      exact mul_right_cancel (Units.ext this)
    · intro h; exact absurd (mem_univ _) h
  · rw [MulChar.map_nonunit ψ hx, zero_mul]
    refine sum_eq_zero (fun u _ => ?_)
    rw [if_neg, mul_zero]
    intro h; exact hx (h ▸ u.isUnit.mul hL)

open scoped Classical in

noncomputable def Phi {ι : Type*} [Fintype ι] (p r m : ℕ) (η : DirichletCharacter ℂ m)
    (a β γ : ι → ℕ) (e : ι → ℚ) (u : (ZMod (p ^ r))ˣ) : ℂ :=
  ∑ j, if ¬ p ∣ a j ∧ η.conductor ∣ dm m (a j) then
    (e j : ℂ) * ((m.totient : ℂ) / (dm m (a j)).totient) * η.primitiveCharacter (γ j : ZMod η.conductor)
      * ∑ S ∈ (eulerPrimes (dm m (a j)) η.conductor).powerset,
          (∏ ℓ ∈ S, (-η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor)))
            * (if (u : ZMod (p ^ r)) * ∏ ℓ ∈ S, (ℓ : ZMod (p ^ r)) = ((β j * dm m (a j) : ℕ) : ZMod (p ^ r))
                then 1 else 0)
  else 0

include hpm in
theorem euler_unit (d f ℓ : ℕ) (hd : d ∣ m) (hl : ℓ ∈ eulerPrimes d f) : IsUnit (ℓ : ZMod (p ^ r)) := by
  simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors] at hl
  obtain ⟨⟨hl, hld, -⟩, -⟩ := hl
  rw [ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right r ((Nat.coprime_primes hl hp.out).2 ?_)
  rintro rfl; exact hpm (dvd_trans hld hd)

include hr hpm hψ in

theorem phi_formula {ι : Type*} [Fintype ι] (a β γ : ι → ℕ) (e : ι → ℚ)
    (hbg : ∀ j, ¬ p ∣ a j →
      a j / m.gcd (a j) ≡ β j * dm m (a j) + p ^ r * γ j [MOD p ^ r * dm m (a j)]) :
    ∑ j, (e j : ℂ) * bracket (chi ψ η) (a j) =
      η.primitiveCharacter ((p ^ r : ℕ) : ZMod η.conductor) *
        ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * Phi p r m η a β γ e u := by
  classical
  unfold Phi
  have hswap : ∀ F : (ZMod (p ^ r))ˣ → ι → ℂ,
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * ∑ j, F u j =
        ∑ j, ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * F u j := by
    intro F; simp_rw [mul_sum]; exact sum_comm
  rw [hswap, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases hpa : p ∣ a j
  · rw [bracket_p_dvd hr hpm hψ η _ hpa, mul_zero]
    refine (mul_eq_zero_of_right _ (sum_eq_zero (fun u _ => ?_))).symm
    rw [if_neg (fun h => h.1 hpa), mul_zero]
  rw [bracket_I hpm hψ η _ _ _ hpa (hbg j hpa)]
  have hdm : dm m (a j) ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m (a j))
  by_cases hf : η.conductor ∣ dm m (a j)
  · rw [if_pos hf]
    simp_rw [if_pos (show ¬ p ∣ a j ∧ η.conductor ∣ dm m (a j) from ⟨hpa, hf⟩)]
    set E := eulerPrimes (dm m (a j)) η.conductor
    set x : ZMod (p ^ r) := ((β j * dm m (a j) : ℕ) : ZMod (p ^ r))
    set K : ℂ := (e j : ℂ) * ((m.totient : ℂ) / (dm m (a j)).totient) *
      η.primitiveCharacter (γ j : ZMod η.conductor)
    set c : ℕ → ℂ := fun ℓ => -η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor)
    have hLu : ∀ S ∈ E.powerset, IsUnit (∏ ℓ ∈ S, (ℓ : ZMod (p ^ r))) := by
      intro S hS
      exact prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
        (fun ℓ hℓ => euler_unit hpm _ _ ℓ hdm (mem_powerset.1 hS hℓ))
    have hin : ∀ S ∈ E.powerset,
        ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) *
          ((∏ ℓ ∈ S, c ℓ) *
            (if (u : ZMod (p ^ r)) * ∏ ℓ ∈ S, (ℓ : ZMod (p ^ r)) = x then 1 else 0))
        = ψ x * ∏ ℓ ∈ S, (-(ψ⁻¹ (ℓ : ZMod (p ^ r)) * η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor))) := by
      intro S hS
      have h1 := sum_indicator ψ _ x (hLu S hS)
      rw [map_prod, ← prod_inv_distrib] at h1
      calc _ = (∏ ℓ ∈ S, c ℓ) * ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) *
            (if (u : ZMod (p ^ r)) * ∏ ℓ ∈ S, (ℓ : ZMod (p ^ r)) = x then 1 else 0) := by
              rw [mul_sum]; exact sum_congr rfl (fun u _ => by ring)
        _ = ψ x * ∏ ℓ ∈ S, (c ℓ * (ψ (ℓ : ZMod (p ^ r)))⁻¹) := by rw [h1, prod_mul_distrib]; ring
        _ = _ := by
              congr 1; refine prod_congr rfl (fun ℓ _ => ?_)
              rw [MulChar.inv_apply_eq_inv' ψ]; simp only [c]; ring
    have hmove : ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) *
        (K * ∑ S ∈ E.powerset, (∏ ℓ ∈ S, c ℓ) *
          (if (u : ZMod (p ^ r)) * ∏ ℓ ∈ S, (ℓ : ZMod (p ^ r)) = x then 1 else 0))
        = K * ∑ S ∈ E.powerset, ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) *
          ((∏ ℓ ∈ S, c ℓ) *
            (if (u : ZMod (p ^ r)) * ∏ ℓ ∈ S, (ℓ : ZMod (p ^ r)) = x then 1 else 0)) := by
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_congr rfl (fun S _ => sum_congr rfl (fun u _ => by ring))
    rw [hmove, sum_congr rfl hin, ← mul_sum, ← prod_one_add]
    simp only [← sub_eq_add_neg]
    ring
  · rw [if_neg hf, mul_zero, mul_zero]
    refine (mul_eq_zero_of_right _ (sum_eq_zero (fun u _ => ?_))).symm
    rw [if_neg (fun h => hf h.2), mul_zero]

include hpm in

theorem exists_beta_gamma (a : ℕ) :
    ∃ β γ : ℕ, a / m.gcd a ≡ β * dm m a + p ^ r * γ [MOD p ^ r * dm m a] := by
  have hcop := cop_pr (r := r) hpm
  have hdm : dm m a ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m a)
  have hd0 : dm m a ≠ 0 := by
    intro h0
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left m a)
    rw [show m / m.gcd a = 0 from h0, zero_mul] at this
    exact NeZero.ne m this.symm
  haveI : NeZero (dm m a) := ⟨hd0⟩
  have hc : (p ^ r).Coprime (dm m a) := hcop.coprime_dvd_right hdm
  set b := a / m.gcd a
  set d := dm m a
  refine ⟨((b : ZMod (p ^ r)) * (d : ZMod (p ^ r))⁻¹).val, ((b : ZMod d) * ((p ^ r : ℕ) : ZMod d)⁻¹).val, ?_⟩
  refine (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨?_, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero, mul_assoc,
      mul_comm ((d : ZMod (p ^ r))⁻¹), ZMod.coe_mul_inv_eq_one _ hc.symm, mul_one]
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add, mul_left_comm,
      ZMod.coe_mul_inv_eq_one _ hc, mul_one]

include hr hpm hψ in

theorem phi_formula_exists {ι : Type*} [Fintype ι] (a : ι → ℕ) (e : ι → ℚ) :
    ∃ β γ : ι → ℕ, ∑ j, (e j : ℂ) * bracket (chi ψ η) (a j) =
      η.primitiveCharacter ((p ^ r : ℕ) : ZMod η.conductor) *
        ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * Phi p r m η a β γ e u := by
  choose β γ h using fun j => exists_beta_gamma (r := r) hpm (a j)
  exact ⟨β, γ, phi_formula hr hpm hψ η a β γ e (fun j _ => h j)⟩

end Comp

theorem witness_14 : ∃ ψ : DirichletCharacter ℂ (7 ^ 1), ψ.IsPrimitive ∧
    ∃ β γ : Fin 3 → ℕ, ∑ j, (((![1, 1, 0] : Fin 3 → ℚ) j : ℚ) : ℂ) *
        bracket (chi ψ (1 : DirichletCharacter ℂ 2)) (![2, 5, 7] j) =
      (1 : DirichletCharacter ℂ 2).primitiveCharacter ((7 ^ 1 : ℕ) : ZMod (1 : DirichletCharacter ℂ 2).conductor) *
        ∑ u : (ZMod (7 ^ 1))ˣ, ψ (u : ZMod (7 ^ 1)) *
          Phi 7 1 2 (1 : DirichletCharacter ℂ 2) ![2, 5, 7] β γ ![1, 1, 0] u := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨ψ, hψ⟩ := Erdos634.LemmaSGpp.exists_primitive_pp (q := 7) (v := 1) le_rfl (by norm_num)
  exact ⟨ψ, hψ, phi_formula_exists le_rfl (by norm_num) hψ _ _ _⟩

end Erdos634.LemmaSPhi
end PackMod_14_02

section PackMod_14_03
namespace Erdos634.TilePlacement

open Erdos634.Geometry Finset

def HasVertex {N : ℕ} (D : Dissection N) (i : Fin N) (v : Plane) : Prop :=
  ∃ j : Fin 3, (D.tile i).pts j = v

def PresentsAt {N : ℕ} (D : Dissection N) (i : Fin N) (v : Plane) (θ : ℝ) : Prop :=
  (D.tile i).localAngle v = θ

def LaysOn {N : ℕ} (D : Dissection N) (i : Fin N) (k : Fin 3) (S : Set Plane) : Prop :=
  (D.tile i).edge k ⊆ S

theorem laysOn_endpoints {N : ℕ} (D : Dissection N) (i : Fin N) (k : Fin 3) (S : Set Plane)
    (h : LaysOn D i k S) :
    (D.tile i).pts k ∈ S ∧ (D.tile i).pts (k + 1) ∈ S := by
  constructor
  · exact h (by rw [Tri.edge]; exact left_mem_segment ℝ _ _)
  · exact h (by rw [Tri.edge]; exact right_mem_segment ℝ _ _)

theorem corner_multiplicities {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0) (k : Fin 3)
    (hvals : ∀ i, (D.tile i).localAngle (D.target.pts k)
      ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ)) :
    (({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card : ℝ) * α
      + (({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card : ℝ) * β
      + (({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card : ℝ) * γ
      + (({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card : ℝ)
        * Real.pi
      = cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) := by
  classical
  have hsum := Erdos634.VertexFigureReal.corner_angle_sum D k
  rw [Erdos634.VertexFigureReal.sum_by_value ({α, β, γ, Real.pi, 0} : Finset ℝ) _ hvals] at hsum
  rw [Finset.sum_insert (by simp [hαβ, hαγ, hαπ, hα0]),
      Finset.sum_insert (by simp [hβγ, hβπ, hβ0]),
      Finset.sum_insert (by simp [hγπ, hγ0]),
      Finset.sum_insert (by simp [hπ0]), Finset.sum_singleton] at hsum
  push_cast at hsum ⊢
  linarith [hsum]

theorem base_corner_single_tile {α β γ : ℝ} (hγ : γ = 2 * α + β)
    (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (p q r s : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi = β) :
    p = 0 ∧ q = 1 ∧ r = 0 ∧ s = 0 := by
  rw [hγ, ← hrel] at hsum
  have h' : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * α + β)
      = ((-3 * (s : ℤ) : ℤ) : ℝ) * α + ((1 - 2 * (s : ℤ) : ℤ) : ℝ) * β := by
    push_cast
    linarith [hsum]
  obtain ⟨h1, h2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r _ _ h'
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem base_corner_counts {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (k : Fin 3)
    (hvals : ∀ i, (D.tile i).localAngle (D.target.pts k)
      ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ))
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = β) :
    ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card = 0 := by
  classical
  have h := corner_multiplicities D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 k hvals
  rw [hcorner] at h
  exact base_corner_single_tile hγdef hrel hirr _ _ _ _ h

theorem apex_counts {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r s : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi = 3 * α) :
    p = 3 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  rw [hγ, ← hrel] at hsum
  have h' : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * α + β)
      = ((3 - 3 * (s : ℤ) : ℤ) : ℝ) * α + ((-2 * (s : ℤ) : ℤ) : ℝ) * β := by
    push_cast; linarith [hsum]
  obtain ⟨h1, h2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r _ _ h'
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem incident_sides (x y a b c : ℝ) (hb : b ≠ 0)
    (hmul : ({x, y, b} : Multiset ℝ) = {a, b, c}) :
    (x = a ∧ y = c) ∨ (x = c ∧ y = a) := by
  classical
  have hsum : x + y + b = a + b + c := by
    have := congrArg Multiset.sum hmul
    simpa [Multiset.insert_eq_cons, add_assoc] using this
  have hprod : x * y * b = a * b * c := by
    have := congrArg Multiset.prod hmul
    simpa [Multiset.insert_eq_cons, mul_assoc] using this
  have hs : x + y = a + c := by linarith
  have hp : x * y = a * c := by
    have h : (x * y) * b = (a * c) * b := by
      rw [hprod]; ring
    exact mul_right_cancel₀ hb h
  have hroot : (x - a) * (x - c) = 0 := by linear_combination x * hs - hp
  rcases mul_eq_zero.mp hroot with h | h
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem range_pts_eq (T : Tri) (j : Fin 3) :
    Set.range T.pts = {T.pts (j + 1), T.pts j, T.pts (j + 2)} := by
  have hfin : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ a = b + 2 := by decide
  have hfin' : ∀ i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := fun i => hfin i j
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rcases hfin' i with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨j + 1, rfl⟩
    · exact ⟨j, rfl⟩
    · exact ⟨j + 2, rfl⟩

theorem strict_triangle (T : Tri) (j : Fin 3) :
    dist (T.pts (j + 1)) (T.pts (j + 2))
      < dist (T.pts (j + 1)) (T.pts j) + dist (T.pts j) (T.pts (j + 2)) := by
  rcases lt_or_eq_of_le (dist_triangle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) with h | h
  · exact h
  · exfalso
    have hw : Wbtw ℝ (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) :=
      dist_add_dist_eq_iff.mp h.symm
    have hcol : Collinear ℝ (Set.range T.pts) := by
      rw [range_pts_eq T j]; exact hw.collinear
    exact (affineIndependent_iff_not_collinear.mp T.indep) hcol

theorem angle_lt_of_side_lt (T : Tri) (j : Fin 3)
    (hlt : dist (T.pts (j + 1)) (T.pts (j + 2)) < dist (T.pts (j + 2)) (T.pts j)) :
    cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
      < cornerAngle (T.pts (j + 2)) (T.pts (j + 1)) (T.pts j) := by
  have hne : ∀ i k : Fin 3, i ≠ k → T.pts i ≠ T.pts k := by
    intro i k hik h
    exact hik (T.indep.injective h)
  have h01 : (j : Fin 3) ≠ j + 1 := by
    have : ∀ x : Fin 3, x ≠ x + 1 := by decide
    exact this j
  have h12 : (j + 1 : Fin 3) ≠ j + 2 := by
    have : ∀ x : Fin 3, x + 1 ≠ x + 2 := by decide
    exact this j
  have h02 : (j : Fin 3) ≠ j + 2 := by
    have : ∀ x : Fin 3, x ≠ x + 2 := by decide
    exact this j
  have hA : cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have hB : cornerAngle (T.pts (j + 2)) (T.pts (j + 1)) (T.pts j) ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have hsh1 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have hsh2 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
  have htri := strict_triangle T (j + 2)
  rw [hsh1 j, hsh2 j] at htri
  have lawA := EuclideanGeometry.law_cos (V := Plane) (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
  have lawB := EuclideanGeometry.law_cos (V := Plane) (T.pts (j + 2)) (T.pts (j + 1)) (T.pts j)
  refine Erdos634.OrientBridge.smallest_angle_opposite_shortest_side
    (dist (T.pts (j + 1)) (T.pts (j + 2))) (dist (T.pts (j + 2)) (T.pts j))
    (dist (T.pts j) (T.pts (j + 1))) _ _
    (dist_pos.mpr (hne _ _ h12)) (dist_pos.mpr (hne _ _ (Ne.symm h02)))
    (dist_pos.mpr (hne _ _ h01)) ?_ hlt hA hB ?_ ?_
  · have e1 : dist (T.pts (j + 1)) (T.pts (j + 2)) = dist (T.pts (j + 2)) (T.pts (j + 1)) :=
      dist_comm _ _
    have e2 : dist (T.pts (j + 2)) (T.pts j) = dist (T.pts j) (T.pts (j + 2)) := dist_comm _ _
    rw [e1, e2]
    linarith [htri]
  · rw [cornerAngle]
    rw [dist_comm (T.pts (j + 1)) (T.pts j)] at lawA
    linarith [lawA]
  · rw [cornerAngle]
    rw [dist_comm (T.pts (j + 2)) (T.pts (j + 1))] at lawB
    linarith [lawB]

noncomputable def sideOpp (T : Tri) (j : Fin 3) : ℝ := dist (T.pts (j + 1)) (T.pts (j + 2))

noncomputable def angleAt (T : Tri) (j : Fin 3) : ℝ :=
  cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))

theorem angleAt_lt (T : Tri) (j : Fin 3) (h : sideOpp T j < sideOpp T (j + 1)) :
    angleAt T j < angleAt T (j + 1) := by
  have hsh : ∀ x : Fin 3, x + 1 + 1 = x + 2 := by decide
  have hsh2 : ∀ x : Fin 3, x + 1 + 2 = x := by decide
  unfold sideOpp at h
  rw [hsh j, hsh2 j] at h
  have := angle_lt_of_side_lt T j h
  unfold angleAt
  rw [hsh j, hsh2 j]
  exact this

theorem angle_lt_of_side_lt_pts (p q r : Plane) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (htri : dist p q < dist q r + dist p r) (h : dist q r < dist p r) :
    cornerAngle q p r < cornerAngle p q r := by
  have lawA := EuclideanGeometry.law_cos (V := Plane) q p r
  have lawB := EuclideanGeometry.law_cos (V := Plane) p q r
  rw [dist_comm q p, dist_comm r p] at lawA
  rw [dist_comm r q] at lawB
  refine Erdos634.OrientBridge.smallest_angle_opposite_shortest_side
    (dist q r) (dist p r) (dist p q) _ _ (dist_pos.mpr hqr) (dist_pos.mpr hpr)
    (dist_pos.mpr hpq) htri h
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ ?_ ?_
  · rw [cornerAngle]; linarith [lawA]
  · rw [cornerAngle]; linarith [lawB]

theorem strict_triangle_pts (T : Tri) (j : Fin 3) :
    dist (T.pts j) (T.pts (j + 1))
      < dist (T.pts (j + 1)) (T.pts (j + 2)) + dist (T.pts j) (T.pts (j + 2)) := by
  have hsh1 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have hsh2 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
  have h := strict_triangle T (j + 2)
  rw [hsh1 j, hsh2 j] at h
  have e1 : dist (T.pts j) (T.pts (j + 2)) = dist (T.pts (j + 2)) (T.pts j) := dist_comm _ _
  have e2 : dist (T.pts (j + 1)) (T.pts (j + 2)) = dist (T.pts (j + 2)) (T.pts (j + 1)) :=
    dist_comm _ _
  rw [e1, e2]
  have e3 : dist (T.pts (j + 2)) (T.pts (j + 1)) = dist (T.pts (j + 1)) (T.pts (j + 2)) :=
    dist_comm _ _
  linarith [h]

theorem pts_ne (T : Tri) {i k : Fin 3} (h : i ≠ k) : T.pts i ≠ T.pts k := by
  intro hh; exact h (T.indep.injective hh)

theorem angle_lt_of_sideOpp_lt (T : Tri) (j : Fin 3)
    (h : dist (T.pts (j + 1)) (T.pts (j + 2)) < dist (T.pts j) (T.pts (j + 2))) :
    cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
      < cornerAngle (T.pts j) (T.pts (j + 1)) (T.pts (j + 2)) := by
  have h01 : ∀ x : Fin 3, x ≠ x + 1 := by decide
  have h12 : ∀ x : Fin 3, x + 1 ≠ x + 2 := by decide
  have h02 : ∀ x : Fin 3, x ≠ x + 2 := by decide
  exact angle_lt_of_side_lt_pts (T.pts j) (T.pts (j + 1)) (T.pts (j + 2))
    (pts_ne T (h01 j)) (pts_ne T (h12 j)) (pts_ne T (h02 j)) (strict_triangle_pts T j) h

theorem side_lt_of_angle_lt (p q r : Plane) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (htri : dist p q < dist q r + dist p r) (htri' : dist q p < dist p r + dist q r)
    (hne : dist q r ≠ dist p r) (h : cornerAngle q p r < cornerAngle p q r) :
    dist q r < dist p r := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exfalso
    have := angle_lt_of_side_lt_pts q p r (Ne.symm hpq) hpr hqr htri' hgt
    linarith

theorem middle_side_of_middle_angle (p q r : Plane) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (t1 : dist p q < dist q r + dist p r) (t2 : dist q p < dist p r + dist q r)
    (t3 : dist p r < dist q r + dist p q) (t4 : dist r p < dist p q + dist q r)
    (hne1 : dist q r ≠ dist p r) (hne2 : dist p q ≠ dist q r)
    (hlo : cornerAngle q r p < cornerAngle q p r)
    (hhi : cornerAngle q p r < cornerAngle p q r) :
    dist q r < dist p r ∧ dist p q < dist q r := by
  refine ⟨side_lt_of_angle_lt p q r hpq hqr hpr t1 t2 hne1 hhi, ?_⟩
  
  
  have hmain := side_lt_of_angle_lt r p q (Ne.symm hpr) hpq (Ne.symm hqr) ?_ ?_ ?_ ?_
  · rw [dist_comm r q] at hmain; exact hmain
  · rw [dist_comm r p, dist_comm r q]; linarith [t4]
  · rw [dist_comm p r, dist_comm r q]; linarith [t3]
  · rw [dist_comm r q]; exact hne2
  · show EuclideanGeometry.angle (V := Plane) p r q < cornerAngle r p q
    rw [EuclideanGeometry.angle_comm (V := Plane) p r q]
    show EuclideanGeometry.angle (V := Plane) q r p < EuclideanGeometry.angle (V := Plane) r p q
    rw [EuclideanGeometry.angle_comm (V := Plane) r p q]
    exact hlo

theorem middle_is_b (x y z a b c : ℝ) (hmul : ({x, y, z} : Multiset ℝ) = {a, b, c})
    (hab : a < b) (hbc : b < c) (h1 : x < y) (h2 : y < z) : y = b := by
  classical
  have hy : y ∈ ({a, b, c} : Multiset ℝ) := by rw [← hmul]; simp
  have hx : x ∈ ({a, b, c} : Multiset ℝ) := by rw [← hmul]; simp
  have hz : z ∈ ({a, b, c} : Multiset ℝ) := by rw [← hmul]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy hz
  rcases hy with rfl | rfl | rfl
  · rcases hx with h | h | h <;> linarith [h ▸ h1]
  · rfl
  · rcases hz with h | h | h <;> linarith [h ▸ h2]

theorem corner_tile_edges (T : Tri) (j : Fin 3) (a b c : ℝ) (hb : b ≠ 0)
    (hopp : dist (T.pts (j + 1)) (T.pts (j + 2)) = b)
    (hmul : ({dist (T.pts j) (T.pts (j + 1)), dist (T.pts (j + 2)) (T.pts j),
      dist (T.pts (j + 1)) (T.pts (j + 2))} : Multiset ℝ) = {a, b, c}) :
    (dist (T.pts j) (T.pts (j + 1)) = a ∧ dist (T.pts (j + 2)) (T.pts j) = c) ∨
      (dist (T.pts j) (T.pts (j + 1)) = c ∧ dist (T.pts (j + 2)) (T.pts j) = a) := by
  rw [hopp] at hmul
  exact incident_sides _ _ a b c hb hmul

theorem c_corner_side_a (T : Tri) (j : Fin 3) (a b c : ℝ) (hb : b ≠ 0) (hac : a ≠ c)
    (hopp : dist (T.pts (j + 1)) (T.pts (j + 2)) = b)
    (hmul : ({dist (T.pts j) (T.pts (j + 1)), dist (T.pts (j + 2)) (T.pts j),
      dist (T.pts (j + 1)) (T.pts (j + 2))} : Multiset ℝ) = {a, b, c})
    (hbase : dist (T.pts j) (T.pts (j + 1)) = c) :
    dist (T.pts (j + 2)) (T.pts j) = a := by
  rcases corner_tile_edges T j a b c hb hopp hmul with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact absurd (h1.symm.trans hbase) hac
  · exact h2

theorem a_corner_side_c (T : Tri) (j : Fin 3) (a b c : ℝ) (hb : b ≠ 0) (hac : a ≠ c)
    (hopp : dist (T.pts (j + 1)) (T.pts (j + 2)) = b)
    (hmul : ({dist (T.pts j) (T.pts (j + 1)), dist (T.pts (j + 2)) (T.pts j),
      dist (T.pts (j + 1)) (T.pts (j + 2))} : Multiset ℝ) = {a, b, c})
    (hbase : dist (T.pts j) (T.pts (j + 1)) = a) :
    dist (T.pts (j + 2)) (T.pts j) = c := by
  rcases corner_tile_edges T j a b c hb hopp hmul with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact absurd (hbase.symm.trans h1) hac

theorem p_bounds (p e f R : ℕ) (h : p * e + R = f) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    1 ≤ p ∧ p * e + 1 ≤ f := by
  exact ⟨hp, by omega⟩

theorem p_le_of_bounds (p e f : ℕ) (he : 1 ≤ e) (h : p * e + 1 ≤ f) : p ≤ (f - 1) / e := by
  have h1 : p * e ≤ f - 1 := by omega
  exact Nat.le_div_iff_mul_le (by omega) |>.mpr h1

end Erdos634.TilePlacement
end PackMod_14_03

section PackMod_14_04
open scoped Classical

namespace Erdos634.Draft.G3CCert

open Erdos634.Geometry Erdos634.CertCoord

abbrev LP := ℤ × ℤ
abbrev LT := LP × LP × LP

def cross (o a b : LP) : ℤ := (a.1 - o.1) * (b.2 - o.2) - (b.1 - o.1) * (a.2 - o.2)
def d2 (p q : LP) : ℤ := (p.1 - q.1) ^ 2 + 3 * (p.2 - q.2) ^ 2
def vtx (t : LT) (i : Fin 3) : LP := ![t.1, t.2.1, t.2.2] i

inductive Bsp
  | leaf (t : LT)
  | split (P Q : LP) (l r : Bsp)

def Bsp.leaves : Bsp → List LT
  | .leaf t => [t]
  | .split _ _ l r => l.leaves ++ r.leaves

def geT (P Q : LP) (t : LT) : Bool :=
  decide (0 ≤ cross P Q t.1) && decide (0 ≤ cross P Q t.2.1) && decide (0 ≤ cross P Q t.2.2)
def leT (P Q : LP) (t : LT) : Bool :=
  decide (cross P Q t.1 ≤ 0) && decide (cross P Q t.2.1 ≤ 0) && decide (cross P Q t.2.2 ≤ 0)

def Bsp.ok : Bsp → Bool
  | .leaf _ => true
  | .split P Q l r =>
    decide (P ≠ Q) && l.ok && r.ok && l.leaves.all (geT P Q) && r.leaves.all (leT P Q)

def SepT (A B : LT) : Prop :=
  ∃ P Q : LP, P ≠ Q ∧
    (((0 ≤ cross P Q A.1 ∧ 0 ≤ cross P Q A.2.1 ∧ 0 ≤ cross P Q A.2.2) ∧
      (cross P Q B.1 ≤ 0 ∧ cross P Q B.2.1 ≤ 0 ∧ cross P Q B.2.2 ≤ 0)) ∨
     ((cross P Q A.1 ≤ 0 ∧ cross P Q A.2.1 ≤ 0 ∧ cross P Q A.2.2 ≤ 0) ∧
      (0 ≤ cross P Q B.1 ∧ 0 ≤ cross P Q B.2.1 ∧ 0 ≤ cross P Q B.2.2)))

theorem geT_iff {P Q : LP} {t : LT} :
    geT P Q t = true ↔ (0 ≤ cross P Q t.1 ∧ 0 ≤ cross P Q t.2.1 ∧ 0 ≤ cross P Q t.2.2) := by
  simp [geT, and_assoc]
theorem leT_iff {P Q : LP} {t : LT} :
    leT P Q t = true ↔ (cross P Q t.1 ≤ 0 ∧ cross P Q t.2.1 ≤ 0 ∧ cross P Q t.2.2 ≤ 0) := by
  simp [leT, and_assoc]

theorem Bsp.ok_pairwise : ∀ (t : Bsp), t.ok = true → t.leaves.Pairwise SepT
  | .leaf _, _ => by simp [Bsp.leaves]
  | .split P Q l r, h => by
    simp only [Bsp.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hne, hl⟩, hr⟩, hgl⟩, hlr⟩ := h
    simp only [Bsp.leaves, List.pairwise_append]
    refine ⟨Bsp.ok_pairwise l hl, Bsp.ok_pairwise r hr, ?_⟩
    intro a ha b hb
    exact ⟨P, Q, hne, Or.inl ⟨geT_iff.mp (hgl a ha), leT_iff.mp (hlr b hb)⟩⟩

def clSep (P Q : LP) (A B : Bsp) : Bool :=
  decide (P ≠ Q) && A.leaves.all (geT P Q) && B.leaves.all (leT P Q)

def rowOK (c : Bsp) : List Bsp → List (LP × LP) → Option (List (LP × LP))
  | [], s => some s
  | d :: ds, (PQ :: s) => if clSep PQ.1 PQ.2 c d then rowOK c ds s else none
  | _ :: _, [] => none

def pairsOK : List Bsp → List (LP × LP) → Option (List (LP × LP))
  | [], s => some s
  | c :: cs, s => match rowOK c cs s with
    | none => none
    | some s' => pairsOK cs s'

theorem rowOK_sound (c : Bsp) : ∀ (ds : List Bsp) (s s' : List (LP × LP)),
    rowOK c ds s = some s' → ∀ d ∈ ds, ∀ a ∈ c.leaves, ∀ b ∈ d.leaves, SepT a b
  | [], s, s', _ => by simp
  | d :: ds, [], s', h => by simp [rowOK] at h
  | d :: ds, (PQ :: s), s', h => by
    simp only [rowOK] at h
    split at h
    · rename_i hc
      intro e he a ha b hb
      rcases List.mem_cons.mp he with rfl | he'
      · simp only [clSep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        exact ⟨PQ.1, PQ.2, hc.1.1, Or.inl ⟨geT_iff.mp (hc.1.2 a ha), leT_iff.mp (hc.2 b hb)⟩⟩
      · exact rowOK_sound c ds s s' h e he' a ha b hb
    · simp at h

theorem pairsOK_sound : ∀ (cs : List Bsp) (s s' : List (LP × LP)), pairsOK cs s = some s' →
    cs.Pairwise (fun A B => ∀ a ∈ A.leaves, ∀ b ∈ B.leaves, SepT a b)
  | [], s, s', _ => by simp
  | c :: cs, s, s', h => by
    simp only [pairsOK] at h
    split at h
    · simp at h
    · rename_i s1 hrow
      rw [List.pairwise_cons]
      refine ⟨fun d hd a ha b hb => rowOK_sound c cs s s1 hrow d hd a ha b hb, ?_⟩
      exact pairsOK_sound cs s1 s' h

structure Cert where
  target : LT
  model : LT
  clusters : List Bsp
  seps : List (LP × LP)

def Cert.leaves (c : Cert) : List LT := (c.clusters.map Bsp.leaves).flatten

def posT (t : LT) : Bool := decide (0 < cross t.1 t.2.1 t.2.2)

def insideT (T t : LT) : Bool :=
  [t.1, t.2.1, t.2.2].all (fun v =>
    decide (0 ≤ cross T.1 T.2.1 v) && decide (0 ≤ cross T.2.1 T.2.2 v) && decide (0 ≤ cross T.2.2 T.1 v))

def sig6 : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2,
   Equiv.swap 1 2 * Equiv.swap 0 1]

def congT (M t : LT) : Bool :=
  sig6.any (fun σ => (List.finRange 3).all (fun i => (List.finRange 3).all (fun j =>
    decide (d2 (vtx t i) (vtx t j) = d2 (vtx M (σ i)) (vtx M (σ j))))))

def Cert.ok (c : Cert) : Bool :=
  posT c.target && posT c.model &&
  c.clusters.all Bsp.ok &&
  decide (pairsOK c.clusters c.seps = some []) &&
  c.leaves.all posT && c.leaves.all (insideT c.target) && c.leaves.all (congT c.model) &&
  decide ((c.leaves.map (fun t => cross t.1 t.2.1 t.2.2)).sum = cross c.target.1 c.target.2.1 c.target.2.2)

noncomputable def rx (p : LP) : ℝ := (p.1 : ℝ)
noncomputable def ry (p : LP) : ℝ := (p.2 : ℝ) * Real.sqrt 3
noncomputable def toPt (p : LP) : Plane := mkPt (rx p) (ry p)

theorem s3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
theorem s3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem det3_lat (o a b : LP) :
    det3 (rx o) (ry o) (rx a) (ry a) (rx b) (ry b) = Real.sqrt 3 * (cross o a b : ℝ) := by
  simp only [det3, rx, ry, cross]; push_cast; ring

theorem det3_pos {t : LT} (h : 0 < cross t.1 t.2.1 t.2.2) :
    0 < det3 (rx t.1) (ry t.1) (rx t.2.1) (ry t.2.1) (rx t.2.2) (ry t.2.2) := by
  rw [det3_lat]; exact mul_pos s3pos (by exact_mod_cast h)

noncomputable def triOf (t : LT) (h : 0 < cross t.1 t.2.1 t.2.2) : Tri :=
  mkTri (rx t.1) (ry t.1) (rx t.2.1) (ry t.2.1) (rx t.2.2) (ry t.2.2) (det3_pos h).ne'

theorem triOf_pts (t : LT) (h : 0 < cross t.1 t.2.1 t.2.2) (k : Fin 3) :
    (triOf t h).pts k = toPt (vtx t k) := by
  fin_cases k <;> rfl

theorem dist_sq_toPt (p q : LP) : dist (toPt p) (toPt q) ^ 2 = (d2 p q : ℝ) := by
  unfold toPt
  rw [dist_sq_mkPt]
  simp only [rx, ry, d2]; push_cast
  have := s3sq
  nlinarith [this]

theorem cong_of_congT {M t : LT} (hM : 0 < cross M.1 M.2.1 M.2.2) (ht : 0 < cross t.1 t.2.1 t.2.2)
    (h : congT M t = true) : (triOf t ht).Congruent (triOf M hM) := by
  simp only [congT, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨σ, -, hσ⟩ := h
  refine Erdos634.SssCongruent.congruent_of_sq_dist_perm σ (fun i j => ?_)
  rw [triOf_pts, triOf_pts, triOf_pts, triOf_pts, dist_sq_toPt, dist_sq_toPt]
  exact_mod_cast hσ i (List.mem_finRange i) j (List.mem_finRange j)

theorem line_val (P Q v : LP) :
    Erdos634.CertGeom.lineFun (rx P) (ry P) (rx Q) (ry Q) (toPt v) = Real.sqrt 3 * (cross P Q v : ℝ) := by
  rw [Erdos634.CertGeom.lineFun_apply]
  unfold toPt
  rw [mkPt_zero, mkPt_one]
  simp only [rx, ry, cross]; push_cast; ring

theorem line_ne {P Q : LP} (h : P ≠ Q) :
    (Erdos634.CertGeom.lineFun (rx P) (ry P) (rx Q) (ry Q)).linear ≠ 0 := by
  apply Erdos634.CertGeom.lineFun_linear_ne_zero
  by_contra hc
  push Not at hc
  apply h
  have h1 : (P.1 : ℝ) = Q.1 := hc.1
  have h2 : (P.2 : ℝ) * Real.sqrt 3 = Q.2 * Real.sqrt 3 := hc.2
  have h2' : (P.2 : ℝ) = Q.2 := mul_right_cancel₀ s3pos.ne' h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2')

theorem aff_neg (g : Plane →ᵃ[ℝ] ℝ) (p : Plane) : (-g) p = -(g p) := by
  have := congrFun (AffineMap.coe_neg g) p
  simpa using this

theorem sep_disj {A B : LT} (hA : 0 < cross A.1 A.2.1 A.2.2) (hB : 0 < cross B.1 B.2.1 B.2.2)
    (h : SepT A B) : Disjoint (interior (triOf A hA).carrier) (interior (triOf B hB).carrier) := by
  obtain ⟨P, Q, hne, h⟩ := h
  have hl := line_ne hne
  set f := Erdos634.CertGeom.lineFun (rx P) (ry P) (rx Q) (ry Q) with hf
  have hv : ∀ (t : LT) (ht : 0 < cross t.1 t.2.1 t.2.2) (k : Fin 3),
      f ((triOf t ht).pts k) = Real.sqrt 3 * (cross P Q (vtx t k) : ℝ) := by
    intro t ht k; rw [triOf_pts, hf, line_val]
  have vk : ∀ (t : LT) (k : Fin 3), cross P Q (vtx t k) = cross P Q (vtx t k) := fun _ _ => rfl
  have s := s3pos
  rcases h with ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ | ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
  · refine Erdos634.CertGeom.interiors_disjoint_of_separating (-f) (by
      intro h0
      apply hl
      have : (-f).linear = -f.linear := rfl
      rw [this] at h0
      simpa using h0) 0 ?_ ?_
    · refine Erdos634.CertGeom.le_of_forall_pts_le (-f) (fun k => ?_)
      rw [aff_neg, hv _ hA k]
      have : (0 : ℝ) ≤ (cross P Q (vtx A k) : ℝ) := by
        fin_cases k <;> simp [vtx] <;> first | exact_mod_cast a1 | exact_mod_cast a2 | exact_mod_cast a3
      nlinarith
    · intro x hx
      have hb := Erdos634.CertGeom.le_of_forall_pts_le f (t := triOf B hB) (c := 0) (fun k => by
        rw [hv _ hB k]
        have : (cross P Q (vtx B k) : ℝ) ≤ 0 := by
          fin_cases k <;> simp [vtx] <;> first | exact_mod_cast b1 | exact_mod_cast b2 | exact_mod_cast b3
        nlinarith) x hx
      rw [aff_neg]; linarith
  · refine Erdos634.CertGeom.interiors_disjoint_of_separating f hl 0 ?_ ?_
    · refine Erdos634.CertGeom.le_of_forall_pts_le f (fun k => ?_)
      rw [hv _ hA k]
      have : (cross P Q (vtx A k) : ℝ) ≤ 0 := by
        fin_cases k <;> simp [vtx] <;> first | exact_mod_cast a1 | exact_mod_cast a2 | exact_mod_cast a3
      nlinarith
    · intro x hx
      have hb := Erdos634.CertGeom.le_of_forall_pts_le (-f) (t := triOf B hB) (c := 0) (fun k => by
        rw [aff_neg, hv _ hB k]
        have : (0 : ℝ) ≤ (cross P Q (vtx B k) : ℝ) := by
          fin_cases k <;> simp [vtx] <;> first | exact_mod_cast b1 | exact_mod_cast b2 | exact_mod_cast b3
        nlinarith) x hx
      rw [aff_neg] at hb; linarith

theorem inside_mem {T t : LT} (hT : 0 < cross T.1 T.2.1 T.2.2) (ht : 0 < cross t.1 t.2.1 t.2.2)
    (h : insideT T t = true) (k : Fin 3) : (triOf t ht).pts k ∈ (triOf T hT).carrier := by
  rw [triOf_pts]
  simp only [insideT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have key : 0 ≤ cross T.1 T.2.1 (vtx t k) ∧ 0 ≤ cross T.2.1 T.2.2 (vtx t k) ∧
      0 ≤ cross T.2.2 T.1 (vtx t k) := by
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, ⟨⟨b1, b2⟩, b3⟩, ⟨⟨c1, c2⟩, c3⟩⟩ := h
    fin_cases k
    · exact ⟨a1, a2, a3⟩
    · exact ⟨b1, b2, b3⟩
    · exact ⟨c1, c2, c3⟩
  obtain ⟨c1, c2, c3⟩ := key
  have s := s3pos
  unfold toPt triOf
  refine mem_carrier_of_dets (det3_pos hT) ?_ ?_ ?_
  · rw [det3_lat]
    have : cross (vtx t k) T.2.1 T.2.2 = cross T.2.1 T.2.2 (vtx t k) := by simp only [cross]; ring
    rw [this]; exact mul_nonneg s.le (by exact_mod_cast c2)
  · rw [det3_lat]
    have : cross T.1 (vtx t k) T.2.2 = cross T.2.2 T.1 (vtx t k) := by simp only [cross]; ring
    rw [this]; exact mul_nonneg s.le (by exact_mod_cast c3)
  · rw [det3_lat]; exact mul_nonneg s.le (by exact_mod_cast c1)

theorem sum_get (L : List LT) (f : LT → ℝ) : ∑ i : Fin L.length, f L[i.1] = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [Fin.sum_univ_succ, ih]

theorem sum_cross_cast (L : List LT) :
    (((L.map (fun t => cross t.1 t.2.1 t.2.2)).sum : ℤ) : ℝ) = (L.map (fun t => (cross t.1 t.2.1 t.2.2 : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

theorem ok_parts {c : Cert} (h : c.ok = true) :
    posT c.target = true ∧ posT c.model = true ∧ c.clusters.all Bsp.ok = true ∧
    pairsOK c.clusters c.seps = some [] ∧ c.leaves.all posT = true ∧
    c.leaves.all (insideT c.target) = true ∧ c.leaves.all (congT c.model) = true ∧
    (c.leaves.map (fun t => cross t.1 t.2.1 t.2.2)).sum = cross c.target.1 c.target.2.1 c.target.2.2 := by
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c1⟩, d⟩, e⟩, f⟩, g⟩, i⟩ := h
  exact ⟨a, b, c1, d, e, f, g, i⟩

theorem leaves_pairwise {c : Cert} (h : c.ok = true) : c.leaves.Pairwise SepT := by
  obtain ⟨-, -, hok, hp, -, -, -, -⟩ := ok_parts h
  unfold Cert.leaves
  rw [List.pairwise_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
    exact Bsp.ok_pairwise b (List.all_eq_true.mp hok b hb)
  · rw [List.pairwise_map]
    exact pairsOK_sound c.clusters c.seps [] hp

theorem pos_of_mem {c : Cert} (h : c.ok = true) {t : LT} (ht : t ∈ c.leaves) : 0 < cross t.1 t.2.1 t.2.2 := by
  obtain ⟨-, -, -, -, hp, -, -, -⟩ := ok_parts h
  have := List.all_eq_true.mp hp t ht
  simpa [posT] using this

noncomputable def cd (c : Cert) (h : c.ok = true) : CongruentDissection c.leaves.length :=
  have hT : 0 < cross c.target.1 c.target.2.1 c.target.2.2 := by
    simpa [posT] using (ok_parts h).1
  have hM : 0 < cross c.model.1 c.model.2.1 c.model.2.2 := by
    simpa [posT] using (ok_parts h).2.1
  let tile : Fin c.leaves.length → Tri := fun i =>
    triOf c.leaves[i.1] (pos_of_mem h (List.getElem_mem i.isLt))
  { toDissection := Erdos634.AreaDet.ofDetCertificate (triOf c.target hT) tile
      (fun i => Erdos634.CertGeom.carrier_subset_of_pts_mem (fun k =>
        inside_mem hT _ (List.all_eq_true.mp (ok_parts h).2.2.2.2.2.1 _ (List.getElem_mem i.isLt)) k))
      (by
        intro i j hij
        have hp := leaves_pairwise h
        rw [List.pairwise_iff_getElem] at hp
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact sep_disj _ _ (hp i.1 j.1 i.isLt j.isLt hlt)
        · exact (sep_disj _ _ (hp j.1 i.1 j.isLt i.isLt hgt)).symm)
      (by
        have e1 : ∀ i : Fin c.leaves.length, |Erdos634.AreaDet.detTri (tile i)|
            = Real.sqrt 3 * (cross c.leaves[i.1].1 c.leaves[i.1].2.1 c.leaves[i.1].2.2 : ℝ) := by
          intro i
          have hpos := pos_of_mem h (List.getElem_mem i.isLt)
          show |Erdos634.AreaDet.detTri (triOf _ _)| = _
          unfold triOf
          rw [detTri_mkTri, det3_lat]
          exact abs_of_pos (mul_pos s3pos (by exact_mod_cast hpos))
        have e2 : Erdos634.AreaDet.detTri (triOf c.target hT)
            = Real.sqrt 3 * (cross c.target.1 c.target.2.1 c.target.2.2 : ℝ) := by
          unfold triOf; rw [detTri_mkTri, det3_lat]
        rw [Finset.sum_congr rfl (fun i _ => e1 i), e2,
          abs_of_pos (mul_pos s3pos (by exact_mod_cast hT)), ← Finset.mul_sum]
        congr 1
        have := sum_get c.leaves (fun t => (cross t.1 t.2.1 t.2.2 : ℝ))
        rw [this, ← sum_cross_cast, (ok_parts h).2.2.2.2.2.2.2]) 
    model := triOf c.model hM
    tiles_congruent := fun i => cong_of_congT hM (pos_of_mem h (List.getElem_mem i.isLt))
      (List.all_eq_true.mp (ok_parts h).2.2.2.2.2.2.1 _ (List.getElem_mem i.isLt)) }

theorem cd_target (c : Cert) (h : c.ok = true) : (cd c h).target = triOf c.target (by
    simpa [posT] using (ok_parts h).1) := by unfold cd; rfl
theorem cd_model (c : Cert) (h : c.ok = true) : (cd c h).model = triOf c.model (by
    simpa [posT] using (ok_parts h).2.1) := by unfold cd; rfl

end Erdos634.Draft.G3CCert
end PackMod_14_04

section PackMod_14_05
namespace Erdos634.Z15Real

abbrev Z15 := ℤ × ℤ

noncomputable def toR (z : Z15) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * Real.sqrt 15

theorem sqrt15_nonneg : (0:ℝ) ≤ Real.sqrt 15 := Real.sqrt_nonneg 15

theorem sqrt15_sq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)

theorem sqrt15_pos : (0:ℝ) < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)

theorem toR_ne_zero_of_sq_ne {z : Z15} (h : z.1 ^ 2 ≠ 15 * z.2 ^ 2) : toR z ≠ 0 := by
  intro heq
  have h0 : (z.1 : ℝ) = -(z.2 : ℝ) * Real.sqrt 15 := by
    simp only [toR] at heq; linarith
  have hsq : (z.1 : ℝ) ^ 2 = 15 * (z.2 : ℝ) ^ 2 := by
    have h1 : (z.1 : ℝ) ^ 2 = (z.2 : ℝ) ^ 2 * Real.sqrt 15 ^ 2 := by rw [h0]; ring
    rw [sqrt15_sq] at h1; linarith
  have : (z.1 ^ 2 : ℤ) = 15 * z.2 ^ 2 := by exact_mod_cast hsq
  exact h this

def zadd (u v : Z15) : Z15 := (u.1 + v.1, u.2 + v.2)

def zsub (u v : Z15) : Z15 := (u.1 - v.1, u.2 - v.2)

def zmul (u v : Z15) : Z15 := (u.1 * v.1 + 15 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

@[simp] theorem toR_add (u v : Z15) : toR (zadd u v) = toR u + toR v := by
  simp only [toR, zadd, Int.cast_add]; ring

@[simp] theorem toR_sub (u v : Z15) : toR (zsub u v) = toR u - toR v := by
  simp only [toR, zsub, Int.cast_sub]; ring

@[simp] theorem toR_mul (u v : Z15) : toR (zmul u v) = toR u * toR v := by
  simp only [toR, zmul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have h : Real.sqrt 15 * Real.sqrt 15 = 15 := by
    have := sqrt15_sq; nlinarith [this]
  push_cast
  linear_combination (-(u.2:ℝ) * (v.2:ℝ)) * h

@[simp] theorem toR_zero : toR (0, 0) = 0 := by simp [toR]

def znonneg (z : Z15) : Bool :=
  if 0 ≤ z.1 then (if 0 ≤ z.2 then true else 15 * z.2 * z.2 ≤ z.1 * z.1)
  else (if z.2 < 0 then false else z.1 * z.1 ≤ 15 * z.2 * z.2)

theorem toR_nonneg {z : Z15} (h : znonneg z = true) : 0 ≤ toR z := by
  obtain ⟨a, b⟩ := z
  simp only [znonneg] at h
  have hs := sqrt15_nonneg
  have hsq : Real.sqrt 15 * Real.sqrt 15 = 15 := by nlinarith [sqrt15_sq]
  simp only [toR]
  by_cases ha : 0 ≤ a
  · simp only [ha, if_true] at h
    by_cases hb : 0 ≤ b
    · have ha' : (0:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
      have hb' : (0:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
      positivity
    · simp only [hb, if_false, decide_eq_true_eq] at h
      have ha' : (0:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
      have hb' : (b:ℝ) < 0 := by exact_mod_cast (not_le.mp hb)
      have h' : (15:ℝ) * b * b ≤ a * a := by exact_mod_cast h
      nlinarith [hsq, hs, mul_nonneg ha' hs, sq_nonneg ((a:ℝ) - b * Real.sqrt 15)]
  · simp only [ha, if_false] at h
    by_cases hb : b < 0
    · simp only [hb, if_true] at h
      exact absurd h (by simp)
    · simp only [hb, if_false, decide_eq_true_eq] at h
      have ha' : (a:ℝ) < 0 := by exact_mod_cast (not_le.mp ha)
      have hb' : (0:ℝ) ≤ (b:ℝ) := by exact_mod_cast (not_lt.mp hb)
      have h' : ((a:ℝ)) * a ≤ 15 * b * b := by exact_mod_cast h
      nlinarith [hsq, hs, mul_nonneg hb' hs, sq_nonneg ((a:ℝ) + b * Real.sqrt 15)]

theorem toR_neg (z : Z15) : toR (-z.1, -z.2) = -toR z := by simp only [toR]; push_cast; ring

theorem toR_nonpos {z : Z15} (h : znonneg (-z.1, -z.2) = true) : toR z ≤ 0 := by
  have := toR_nonneg h
  rw [toR_neg] at this; linarith

theorem toR_nonneg_iff {z : Z15} : znonneg z = true ↔ 0 ≤ toR z := by
  refine ⟨toR_nonneg, ?_⟩
  obtain ⟨a, b⟩ := z
  intro h
  have hs := sqrt15_nonneg
  have hsq : Real.sqrt 15 * Real.sqrt 15 = 15 := by nlinarith [sqrt15_sq]
  simp only [toR] at h
  simp only [znonneg]
  by_cases ha : 0 ≤ a
  · simp only [ha, if_true]
    by_cases hb : 0 ≤ b
    · simp [hb]
    · simp only [hb, if_false, decide_eq_true_eq]
      have hb' : (b:ℝ) < 0 := by exact_mod_cast (not_le.mp hb)
      have ha' : (0:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
      have hpos : (0:ℝ) ≤ (a:ℝ) - b * Real.sqrt 15 := by nlinarith [sqrt15_pos, hb', ha']
      have hprod := mul_nonneg h hpos
      have key : (15:ℝ) * b * b ≤ (a:ℝ) * a := by nlinarith [hprod, hsq]
      exact_mod_cast key
  · simp only [ha, if_false]
    have ha' : (a:ℝ) < 0 := by exact_mod_cast (not_le.mp ha)
    by_cases hb : b < 0
    · exfalso
      have hb' : (b:ℝ) < 0 := by exact_mod_cast hb
      nlinarith [h, hs, mul_nonneg (le_of_lt (neg_pos.mpr hb')) hs]
    · simp only [hb, if_false, decide_eq_true_eq]
      have hb' : (0:ℝ) ≤ (b:ℝ) := by exact_mod_cast (not_lt.mp hb)
      have hpos : (0:ℝ) ≤ (b:ℝ) * Real.sqrt 15 - a := by nlinarith [ha', mul_nonneg hb' hs]
      have hprod := mul_nonneg h hpos
      have key : (a:ℝ) * a ≤ 15 * b * b := by nlinarith [hprod, hsq]
      exact_mod_cast key

def zpos (z : Z15) : Bool := !(znonneg (-z.1, -z.2))

theorem toR_pos {z : Z15} (h : zpos z = true) : 0 < toR z := by
  simp only [zpos, Bool.not_eq_true'] at h
  have hne : ¬ (0 ≤ toR (-z.1, -z.2)) := by
    intro hcon
    rw [← toR_nonneg_iff] at hcon
    exact absurd hcon (by simp [h])
  have hneg : toR (-z.1, -z.2) = -toR z := by simp only [toR]; push_cast; ring
  rw [hneg] at hne
  linarith [not_le.mp hne]

abbrev ZPt := ℤ × ℤ × ℤ × ℤ

def zx (p : ZPt) : Z15 := (p.1, p.2.1)

def zy (p : ZPt) : Z15 := (p.2.2.1, p.2.2.2)

noncomputable def toPlanePt (p : ZPt) : Erdos634.Geometry.Plane :=
  Erdos634.CertCoord.mkPt (toR (zx p)) (toR (zy p))

def zcross (o a b : ZPt) : Z15 :=
  zsub (zmul (zsub (zx a) (zx o)) (zsub (zy b) (zy o)))
       (zmul (zsub (zy a) (zy o)) (zsub (zx b) (zx o)))

theorem toR_zcross (o a b : ZPt) :
    Erdos634.CertCoord.det3 (toR (zx o)) (toR (zy o)) (toR (zx a)) (toR (zy a))
      (toR (zx b)) (toR (zy b)) = toR (zcross o a b) := by
  simp only [zcross, Erdos634.CertCoord.det3, toR_sub, toR_mul]; ring

def zdist2 (p q : ZPt) : Z15 :=
  zadd (zmul (zsub (zx q) (zx p)) (zsub (zx q) (zx p)))
       (zmul (zsub (zy q) (zy p)) (zsub (zy q) (zy p)))

theorem toR_zdist2 (p q : ZPt) :
    (toR (zx p) - toR (zx q)) ^ 2 + (toR (zy p) - toR (zy q)) ^ 2 = toR (zdist2 p q) := by
  simp only [zdist2, toR_add, toR_mul, toR_sub]; ring

end Erdos634.Z15Real
end PackMod_14_05

