import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart002
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart008
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart009
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart010
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart013
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart018
import Mathlib.NumberTheory.Bertrand

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.BlockComparison -/
section HarperUnit94
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} {μ : Measure Ω}

theorem blockNum_le_of_le {θ Kb : ℝ} {m : ℕ} {V T : ℝ} (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ)
    (hθ0 : (0 : ℝ) ≤ θ) (hV : 1 / 16 ≤ V) (hT0 : 0 ≤ T)
    (hKb0 : 0 ≤ Kb) (hKb : Kb ≤ Real.exp 100)
    (hT : T ≤ Kb / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m))) :
    (450 + 4 / Real.sqrt (2 * Real.pi * V)) * T ^ (1 / 4 : ℝ)
      ≤ blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * (1 / ((m : ℝ) + 1) ^ 2 * blockScale θ (m + 1) ^ (-(9 : ℝ) / 1600)) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  set E := Real.exp ((m : ℝ) + θ) with hEdef
  have hE0 : (0 : ℝ) < E := Real.exp_pos _
  have hE1 : (1 : ℝ) ≤ E := Real.one_le_exp (by linarith)
  
  have hXm : blockScale θ m = Real.exp E := by rw [blockScale]
  have hLm : Real.log (blockScale θ m) = E := log_blockScale θ m
  have hXm1 : blockScale θ (m + 1) = Real.exp (Real.exp 1 * E) := by
    have h : Real.exp 1 * E = Real.exp (((m + 1 : ℕ) : ℝ) + θ) := by
      rw [hEdef, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h, blockScale]
  have hsq : Real.sqrt (blockScale θ m) = Real.exp (E / 2) := by
    rw [hXm, ← Real.exp_half]
  
  have hT2 : T ≤ Kb * Real.exp (-(E / 2)) := by
    refine le_trans hT ?_
    rw [hsq, hLm, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (Real.exp_pos (E / 2))]
    nlinarith [mul_nonneg (mul_nonneg hKb0 (Real.exp_pos (E / 2)).le)
      (sub_nonneg.2 hE1)]
  
  have hquarter : T ^ (1 / 4 : ℝ) ≤ Real.exp 25 * Real.exp (-(E / 8)) := by
    have h1 : T ^ (1 / 4 : ℝ) ≤ (Kb * Real.exp (-(E / 2))) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hT0 hT2 (by norm_num)
    have h2 : (Kb * Real.exp (-(E / 2))) ^ (1 / 4 : ℝ)
        = Kb ^ (1 / 4 : ℝ) * Real.exp (-(E / 8)) := by
      rw [Real.mul_rpow hKb0 (Real.exp_pos _).le]
      congr 1
      rw [← Real.exp_mul]
      congr 1
      ring
    have h3 : Kb ^ (1 / 4 : ℝ) ≤ Real.exp 25 := by
      have h := Real.rpow_le_rpow hKb0 hKb (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [show Real.exp 100 ^ (1 / 4 : ℝ) = Real.exp 25 by
        rw [← Real.exp_mul]; congr 1; ring] at h
    calc T ^ (1 / 4 : ℝ) ≤ Kb ^ (1 / 4 : ℝ) * Real.exp (-(E / 8)) := by rw [← h2]; exact h1
      _ ≤ Real.exp 25 * Real.exp (-(E / 8)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  
  have hcoef : 450 + 4 / Real.sqrt (2 * Real.pi * V) ≤ 457 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2pv : (3 / 8 : ℝ) ≤ 2 * Real.pi * V := by nlinarith [hV, hpi]
    have hs : (4 / 7 : ℝ) ≤ Real.sqrt (2 * Real.pi * V) := by
      have h := Real.sqrt_le_sqrt (show ((4 / 7 : ℝ)) ^ 2 ≤ 2 * Real.pi * V by nlinarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 7)] at h
    have hs0 : (0 : ℝ) < Real.sqrt (2 * Real.pi * V) := by linarith
    have h7 : 4 / Real.sqrt (2 * Real.pi * V) ≤ 7 := by
      rw [div_le_iff₀ hs0]
      linarith
    linarith
  
  have hprod : blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * blockScale θ (m + 1) ^ (-(9 : ℝ) / 1600)
      = Real.exp (-(Real.exp 1 * E / 64)) := by
    rw [← Real.rpow_add (blockScale_pos θ (m + 1)), hXm1, ← Real.exp_mul]
    congr 1
    ring
  rw [show blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * (1 / ((m : ℝ) + 1) ^ 2 * blockScale θ (m + 1) ^ (-(9 : ℝ) / 1600))
      = blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * blockScale θ (m + 1) ^ (-(9 : ℝ) / 1600) * (1 / ((m : ℝ) + 1) ^ 2) from by ring,
    hprod]
  
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexpcmp : Real.exp (5 / 64 * E) ≤ Real.exp (E / 8 - Real.exp 1 * E / 64) :=
    Real.exp_le_exp.2 (by nlinarith [he3, hE0])
  have hkey : 457 * Real.exp 25 * ((m : ℝ) + 1) ^ 2 * Real.exp (-(E / 8))
      ≤ Real.exp (-(Real.exp 1 * E / 64)) := by
    have hmul : Real.exp (E / 8 - Real.exp 1 * E / 64) * Real.exp (-(E / 8))
        = Real.exp (-(Real.exp 1 * E / 64)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 457 * Real.exp 25 * ((m : ℝ) + 1) ^ 2 * Real.exp (-(E / 8))
        ≤ Real.exp (E / 8 - Real.exp 1 * E / 64) * Real.exp (-(E / 8)) :=
          mul_le_mul_of_nonneg_right (le_trans (blockNum_margin hmθ hθ0) hexpcmp)
            (Real.exp_pos _).le
      _ = Real.exp (-(Real.exp 1 * E / 64)) := hmul
  have hL : (450 + 4 / Real.sqrt (2 * Real.pi * V)) * T ^ (1 / 4 : ℝ)
      ≤ 457 * (Real.exp 25 * Real.exp (-(E / 8))) := by
    have hT4 : (0 : ℝ) ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT0 _
    calc (450 + 4 / Real.sqrt (2 * Real.pi * V)) * T ^ (1 / 4 : ℝ)
        ≤ 457 * T ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hcoef hT4
      _ ≤ 457 * (Real.exp 25 * Real.exp (-(E / 8))) :=
          mul_le_mul_of_nonneg_left hquarter (by norm_num)
  refine le_trans hL ?_
  rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 2)]
  nlinarith [hkey]

theorem exists_blockNum_le_of_scale (E₀ G : ℝ) (hE₀ : 0 ≤ E₀) (hG : 0 ≤ G) :
    ∃ θ₀ : ℝ, ∀ (θ η V T Kb : ℝ) (m : ℕ), θ₀ ≤ θ → 0 ≤ η → η ≤ E₀ →
      Real.exp (-(2 * η)) / 4 ≤ V → 0 ≤ T → 0 ≤ Kb → Kb ≤ Real.exp (4 * G) →
      T ≤ Kb / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m)) →
        (450 + 4 / Real.sqrt (2 * Real.pi * V)) * T ^ (1 / 4 : ℝ)
          ≤ blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
            * (1 / ((m : ℝ) + 1) ^ 2 * blockScale θ (m + 1) ^ (-(3 : ℝ) / 100)) := by
  have he1u : Real.exp 1 ≤ 2.7183 := by linarith [Real.exp_one_lt_d9]
  have hpos : (0 : ℝ) < 200 * (10 + E₀ + G) := by linarith
  refine ⟨Real.log (200 * (10 + E₀ + G)), ?_⟩
  intro θ η V T Kb m hθ hη0 hηE hV hT0 hKb0 hKb hT
  have hexpθ : 200 * (10 + E₀ + G) ≤ Real.exp θ := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 hθ
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hθ0 : (0 : ℝ) ≤ θ := by
    by_contra hcon
    push Not at hcon
    have h1 : Real.exp θ < Real.exp 0 := Real.exp_lt_exp.2 hcon
    rw [Real.exp_zero] at h1
    linarith
  set Eb := Real.exp ((m : ℝ) + θ) with hEdef
  have hE0 : (0 : ℝ) < Eb := Real.exp_pos _
  
  have hEsplit : Eb = Real.exp (m : ℝ) * Real.exp θ := by rw [hEdef, ← Real.exp_add]
  have hm1 : (1 : ℝ) + (m : ℝ) ≤ Real.exp (m : ℝ) := by
    linarith [Real.add_one_le_exp ((m : ℝ))]
  have hEge : (1 + (m : ℝ)) * Real.exp θ ≤ Eb := by
    rw [hEsplit]
    exact mul_le_mul_of_nonneg_right hm1 (Real.exp_pos _).le
  have hE1 : (1 : ℝ) ≤ Eb := Real.one_le_exp (by linarith)
  
  have hXm : blockScale θ m = Real.exp Eb := by rw [blockScale]
  have hLm : Real.log (blockScale θ m) = Eb := log_blockScale θ m
  have hXm1 : blockScale θ (m + 1) = Real.exp (Real.exp 1 * Eb) := by
    have h : Real.exp 1 * Eb = Real.exp (((m + 1 : ℕ) : ℝ) + θ) := by
      rw [hEdef, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h, blockScale]
  have hsq : Real.sqrt (blockScale θ m) = Real.exp (Eb / 2) := by
    rw [hXm, ← Real.exp_half]
  clear_value Eb
  
  have hT2 : T ≤ Kb * Real.exp (-(Eb / 2)) := by
    refine le_trans hT ?_
    rw [hsq, hLm, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (Real.exp_pos (Eb / 2))]
    nlinarith [mul_nonneg (mul_nonneg hKb0 (Real.exp_pos (Eb / 2)).le)
      (sub_nonneg.2 hE1)]
  
  have hquarter : T ^ (1 / 4 : ℝ) ≤ Real.exp G * Real.exp (-(Eb / 8)) := by
    have h1 : T ^ (1 / 4 : ℝ) ≤ (Kb * Real.exp (-(Eb / 2))) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hT0 hT2 (by norm_num)
    have h2 : (Kb * Real.exp (-(Eb / 2))) ^ (1 / 4 : ℝ)
        = Kb ^ (1 / 4 : ℝ) * Real.exp (-(Eb / 8)) := by
      rw [Real.mul_rpow hKb0 (Real.exp_pos _).le]
      congr 1
      rw [← Real.exp_mul]
      congr 1
      ring
    have h3 : Kb ^ (1 / 4 : ℝ) ≤ Real.exp G := by
      have h := Real.rpow_le_rpow hKb0 hKb (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [show Real.exp (4 * G) ^ (1 / 4 : ℝ) = Real.exp G by
        rw [← Real.exp_mul]; congr 1; ring] at h
    calc T ^ (1 / 4 : ℝ) ≤ Kb ^ (1 / 4 : ℝ) * Real.exp (-(Eb / 8)) := by rw [← h2]; exact h1
      _ ≤ Real.exp G * Real.exp (-(Eb / 8)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  
  have hη1 : (1 : ℝ) ≤ Real.exp η := Real.one_le_exp hη0
  have hen : Real.exp (-η) * Real.exp η = 1 := by
    rw [← Real.exp_add, show -η + η = 0 by ring, Real.exp_zero]
  have hcoef : 450 + 4 / Real.sqrt (2 * Real.pi * V) ≤ 454 * Real.exp η := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hrw : Real.exp (-(2 * η)) = Real.exp (-η) * Real.exp (-η) := by
      rw [← Real.exp_add]; ring_nf
    have hen0 : (0 : ℝ) < Real.exp (-η) := Real.exp_pos _
    have hsq2 : ((6 / 5 : ℝ) * Real.exp (-η)) ^ 2 = 36 / 25 * Real.exp (-(2 * η)) := by
      rw [mul_pow, pow_two (Real.exp (-η)), ← hrw]
      norm_num
    have h2pv : ((6 / 5 : ℝ) * Real.exp (-η)) ^ 2 ≤ 2 * Real.pi * V := by
      rw [hsq2]
      nlinarith [hV, hpi, Real.exp_pos (-(2 * η))]
    have hs : (6 / 5 : ℝ) * Real.exp (-η) ≤ Real.sqrt (2 * Real.pi * V) := by
      have h := Real.sqrt_le_sqrt h2pv
      rwa [Real.sqrt_sq (by positivity)] at h
    have hs0 : (0 : ℝ) < Real.sqrt (2 * Real.pi * V) := by linarith [hs, hen0]
    have h4 : 4 / Real.sqrt (2 * Real.pi * V) ≤ 4 * Real.exp η := by
      rw [div_le_iff₀ hs0]
      nlinarith [hs, hen, Real.exp_pos η]
    linarith
  
  have hprod : blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * blockScale θ (m + 1) ^ (-(3 : ℝ) / 100)
      = Real.exp (-(Real.exp 1 * Eb / 25)) := by
    rw [← Real.rpow_add (blockScale_pos θ (m + 1)), hXm1, ← Real.exp_mul]
    congr 1
    ring
  rw [show blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * (1 / ((m : ℝ) + 1) ^ 2 * blockScale θ (m + 1) ^ (-(3 : ℝ) / 100))
      = blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * blockScale θ (m + 1) ^ (-(3 : ℝ) / 100) * (1 / ((m : ℝ) + 1) ^ 2) from by ring,
    hprod]
  
  have hc : (0.0162 : ℝ) ≤ 1 / 8 - Real.exp 1 / 25 := by linarith
  have hcE : (0.0162 : ℝ) * Eb ≤ Eb / 8 - Real.exp 1 * Eb / 25 := by
    have h := mul_le_mul_of_nonneg_right hc hE0.le
    linarith
  have hhalf : (454 : ℝ) * Real.exp η * Real.exp G ≤ Real.exp (0.0081 * Eb) := by
    have hlog : Real.log 454 ≤ 7 := by
      have h7 : (1090 : ℝ) ≤ Real.exp 7 := by
        have he : (2.7182 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        simpa using le_exp_natCast_of_le_pow (c := 2.7182) (k := 7)
          (by norm_num) he.le (by norm_num)
      have hle : (454 : ℝ) ≤ Real.exp 7 := by linarith
      exact (Real.log_le_iff_le_exp (by norm_num)).2 hle
    have hrw : (454 : ℝ) * Real.exp η * Real.exp G
        = Real.exp (Real.log 454 + η + G) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 454)]
    rw [hrw]
    refine Real.exp_le_exp.2 ?_
    have hE : 200 * (10 + E₀ + G) ≤ Eb := by
      have hmul : (0 : ℝ) ≤ (m : ℝ) * Real.exp θ := mul_nonneg hm0 (Real.exp_pos θ).le
      linarith [hEge, hexpθ, hmul]
    linarith
  have hsqm : ((m : ℝ) + 1) ^ 2 ≤ Real.exp (0.0081 * Eb) := by
    have h1 : ((m : ℝ) + 1) ^ 2 ≤ Real.exp (2 * (m : ℝ)) := by
      have h2 : ((m : ℝ) + 1) ^ 2 ≤ Real.exp (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      rwa [show Real.exp (m : ℝ) ^ 2 = Real.exp (2 * (m : ℝ)) by
        rw [pow_two, ← Real.exp_add]; congr 1; ring] at h2
    refine le_trans h1 (Real.exp_le_exp.2 ?_)
    have h3 : (2000 : ℝ) ≤ Real.exp θ := by linarith
    have hbig : (2000 : ℝ) * (1 + (m : ℝ)) ≤ Eb := by
      have hmul : (1 + (m : ℝ)) * 2000 ≤ (1 + (m : ℝ)) * Real.exp θ :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      linarith [hEge, hmul]
    linarith
  have hmargin : (454 : ℝ) * Real.exp η * Real.exp G * ((m : ℝ) + 1) ^ 2
      ≤ Real.exp (Eb / 8 - Real.exp 1 * Eb / 25) := by
    have hmul : Real.exp (0.0081 * Eb) * Real.exp (0.0081 * Eb)
        = Real.exp (0.0162 * Eb) := by rw [← Real.exp_add]; ring_nf
    calc (454 : ℝ) * Real.exp η * Real.exp G * ((m : ℝ) + 1) ^ 2
        ≤ Real.exp (0.0081 * Eb) * Real.exp (0.0081 * Eb) :=
          mul_le_mul hhalf hsqm (by positivity) (Real.exp_pos _).le
      _ = Real.exp (0.0162 * Eb) := hmul
      _ ≤ Real.exp (Eb / 8 - Real.exp 1 * Eb / 25) := Real.exp_le_exp.2 hcE
  have hkey : 454 * Real.exp η * Real.exp G * ((m : ℝ) + 1) ^ 2 * Real.exp (-(Eb / 8))
      ≤ Real.exp (-(Real.exp 1 * Eb / 25)) := by
    have hmul : Real.exp (Eb / 8 - Real.exp 1 * Eb / 25) * Real.exp (-(Eb / 8))
        = Real.exp (-(Real.exp 1 * Eb / 25)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 454 * Real.exp η * Real.exp G * ((m : ℝ) + 1) ^ 2 * Real.exp (-(Eb / 8))
        ≤ Real.exp (Eb / 8 - Real.exp 1 * Eb / 25) * Real.exp (-(Eb / 8)) :=
          mul_le_mul_of_nonneg_right hmargin (Real.exp_pos _).le
      _ = Real.exp (-(Real.exp 1 * Eb / 25)) := hmul
  have hL : (450 + 4 / Real.sqrt (2 * Real.pi * V)) * T ^ (1 / 4 : ℝ)
      ≤ 454 * Real.exp η * (Real.exp G * Real.exp (-(Eb / 8))) := by
    have hT4 : (0 : ℝ) ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT0 _
    calc (450 + 4 / Real.sqrt (2 * Real.pi * V)) * T ^ (1 / 4 : ℝ)
        ≤ 454 * Real.exp η * T ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hcoef hT4
      _ ≤ 454 * Real.exp η * (Real.exp G * Real.exp (-(Eb / 8))) :=
          mul_le_mul_of_nonneg_left hquarter (by positivity)
  refine le_trans hL ?_
  rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 2)]
  linarith [hkey]

lemma blockThirdConst₂_le : blockThirdConst₂ ≤ 12050 := by
  have h := absMomentConst_three_le
  have h0 := absMomentConst_nonneg 3
  rw [blockThirdConst₂]
  nlinarith [h, h0]

lemma blockThirdConst₂_pos : 0 < blockThirdConst₂ := by
  rw [blockThirdConst₂]
  nlinarith [absMomentConst_nonneg 3]

lemma harperBlock_exp_fifteen_ge : (3100000 : ℝ) ≤ Real.exp 15 := by
  have h14 := harperBlock_exp_fourteen_ge
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hmul : Real.exp 14 * Real.exp 1 = Real.exp 15 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [h14, he, hmul, Real.exp_pos (14 : ℝ)]

lemma blockThirdConst_le : blockThirdConst ≤ 96 := by
  have h := absMomentConst_three_le
  have h0 := absMomentConst_nonneg 3
  rw [blockThirdConst]
  nlinarith [h, h0]

lemma blockNum₂_margin {θ : ℝ} {m : ℕ} (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ) (hθ0 : (0 : ℝ) ≤ θ) :
    28912 * Real.exp 25 * ((m : ℝ) + 1) ^ 4
      ≤ Real.exp (3 / 64 * Real.exp ((m : ℝ) + θ)) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hEbig : (1200000 : ℝ) ≤ Real.exp ((m : ℝ) + θ) :=
    le_trans harperBlock_exp_fourteen_ge (Real.exp_le_exp.2 hmθ)
  have hEm : Real.exp (m : ℝ) ≤ Real.exp ((m : ℝ) + θ) :=
    Real.exp_le_exp.2 (by linarith)
  have hhalf : 1 + (m : ℝ) / 2 ≤ Real.exp ((m : ℝ) / 2) := by
    linarith [Real.add_one_le_exp ((m : ℝ) / 2)]
  have hsq : (1 + (m : ℝ) / 2) ^ 2 ≤ Real.exp (m : ℝ) := by
    have hmul : Real.exp ((m : ℝ) / 2) * Real.exp ((m : ℝ) / 2) = Real.exp (m : ℝ) := by
      rw [← Real.exp_add]
      ring_nf
    nlinarith [hhalf, (Real.exp_pos ((m : ℝ) / 2)).le, hm0]
  
  have hm1 : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
  have h4m : Real.exp (m : ℝ) ^ (4 : ℕ) = Real.exp (4 * (m : ℝ)) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h36 : Real.exp 11 * Real.exp 25 = Real.exp 36 := by
    rw [← Real.exp_add]
    norm_num
  have hlhs : 28912 * Real.exp 25 * ((m : ℝ) + 1) ^ 4 ≤ Real.exp (36 + 4 * (m : ℝ)) := by
    have hq : ((m : ℝ) + 1) ^ (4 : ℕ) ≤ Real.exp (4 * (m : ℝ)) := by
      rw [← h4m]
      exact pow_le_pow_left₀ (by linarith) hm1 4
    have h1 : (28912 : ℝ) ≤ Real.exp 11 := le_trans (by norm_num) harperBlock_exp_eleven_ge
    have hstep : 28912 * Real.exp 25 ≤ Real.exp 11 * Real.exp 25 :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos 25).le
    calc 28912 * Real.exp 25 * ((m : ℝ) + 1) ^ 4
        ≤ 28912 * Real.exp 25 * Real.exp (4 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ Real.exp 11 * Real.exp 25 * Real.exp (4 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
      _ = Real.exp (36 + 4 * (m : ℝ)) := by rw [h36, ← Real.exp_add]
  refine le_trans hlhs (Real.exp_le_exp.2 ?_)
  nlinarith [hEbig, hEm, hsq, hm0, sq_nonneg ((m : ℝ) - 1000)]

theorem blockNum₂_le_of_le {θ Kb : ℝ} {m : ℕ} {V₁ V₂ T : ℝ} (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ)
    (hθ0 : (0 : ℝ) ≤ θ) (hV₁ : 1 / 16 ≤ V₁) (hV₂ : 1 / 16 ≤ V₂) (hT0 : 0 ≤ T)
    (hKb0 : 0 ≤ Kb) (hKb : Kb ≤ Real.exp 100)
    (hT : T ≤ Kb / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m))) :
    (3600 + 4 / Real.sqrt (2 * Real.pi * V₁) + 4 / Real.sqrt (2 * Real.pi * V₂))
        * T ^ (1 / 4 : ℝ)
      ≤ blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * ((1 / ((m : ℝ) + 1) ^ 2) ^ 2 / 8
          * blockScale θ (m + 1) ^ (-(1 : ℝ) / 64)) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  set E := Real.exp ((m : ℝ) + θ) with hEdef
  have hE0 : (0 : ℝ) < E := Real.exp_pos _
  have hE1 : (1 : ℝ) ≤ E := Real.one_le_exp (by linarith)
  
  have hXm : blockScale θ m = Real.exp E := by rw [blockScale]
  have hLm : Real.log (blockScale θ m) = E := log_blockScale θ m
  have hXm1 : blockScale θ (m + 1) = Real.exp (Real.exp 1 * E) := by
    have h : Real.exp 1 * E = Real.exp (((m + 1 : ℕ) : ℝ) + θ) := by
      rw [hEdef, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h, blockScale]
  have hsq : Real.sqrt (blockScale θ m) = Real.exp (E / 2) := by
    rw [hXm, ← Real.exp_half]
  
  have hT2 : T ≤ Kb * Real.exp (-(E / 2)) := by
    refine le_trans hT ?_
    rw [hsq, hLm, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (Real.exp_pos (E / 2))]
    nlinarith [mul_nonneg (mul_nonneg hKb0 (Real.exp_pos (E / 2)).le)
      (sub_nonneg.2 hE1)]
  
  have hquarter : T ^ (1 / 4 : ℝ) ≤ Real.exp 25 * Real.exp (-(E / 8)) := by
    have h1 : T ^ (1 / 4 : ℝ) ≤ (Kb * Real.exp (-(E / 2))) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hT0 hT2 (by norm_num)
    have h2 : (Kb * Real.exp (-(E / 2))) ^ (1 / 4 : ℝ)
        = Kb ^ (1 / 4 : ℝ) * Real.exp (-(E / 8)) := by
      rw [Real.mul_rpow hKb0 (Real.exp_pos _).le]
      congr 1
      rw [← Real.exp_mul]
      congr 1
      ring
    have h3 : Kb ^ (1 / 4 : ℝ) ≤ Real.exp 25 := by
      have h := Real.rpow_le_rpow hKb0 hKb (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [show Real.exp 100 ^ (1 / 4 : ℝ) = Real.exp 25 by
        rw [← Real.exp_mul]; congr 1; ring] at h
    calc T ^ (1 / 4 : ℝ) ≤ Kb ^ (1 / 4 : ℝ) * Real.exp (-(E / 8)) := by rw [← h2]; exact h1
      _ ≤ Real.exp 25 * Real.exp (-(E / 8)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  
  have hcollar : ∀ V : ℝ, 1 / 16 ≤ V → 4 / Real.sqrt (2 * Real.pi * V) ≤ 7 := by
    intro V hV
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2pv : (3 / 8 : ℝ) ≤ 2 * Real.pi * V := by nlinarith [hV, hpi]
    have hs : (4 / 7 : ℝ) ≤ Real.sqrt (2 * Real.pi * V) := by
      have h := Real.sqrt_le_sqrt (show ((4 / 7 : ℝ)) ^ 2 ≤ 2 * Real.pi * V by nlinarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 7)] at h
    have hs0 : (0 : ℝ) < Real.sqrt (2 * Real.pi * V) := by linarith
    rw [div_le_iff₀ hs0]
    linarith
  have hcoef : 3600 + 4 / Real.sqrt (2 * Real.pi * V₁) + 4 / Real.sqrt (2 * Real.pi * V₂)
      ≤ 3614 := by
    linarith [hcollar V₁ hV₁, hcollar V₂ hV₂]
  
  have hprod : blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * blockScale θ (m + 1) ^ (-(1 : ℝ) / 64)
      = Real.exp (-(41 / 1600 * (Real.exp 1 * E))) := by
    rw [← Real.rpow_add (blockScale_pos θ (m + 1)), hXm1, ← Real.exp_mul]
    congr 1
    ring
  have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hwin : ((1 : ℝ) / ((m : ℝ) + 1) ^ 2) ^ 2 / 8 = 1 / (8 * ((m : ℝ) + 1) ^ 4) := by
    field_simp
  rw [show blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * ((1 / ((m : ℝ) + 1) ^ 2) ^ 2 / 8
          * blockScale θ (m + 1) ^ (-(1 : ℝ) / 64))
      = blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * blockScale θ (m + 1) ^ (-(1 : ℝ) / 64)
        * ((1 / ((m : ℝ) + 1) ^ 2) ^ 2 / 8) from by ring, hprod, hwin]
  
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexpcmp : Real.exp (3 / 64 * E)
      ≤ Real.exp (E / 8 - 41 / 1600 * (Real.exp 1 * E)) :=
    Real.exp_le_exp.2 (by nlinarith [he3, hE0])
  have hkey : 28912 * Real.exp 25 * ((m : ℝ) + 1) ^ 4 * Real.exp (-(E / 8))
      ≤ Real.exp (-(41 / 1600 * (Real.exp 1 * E))) := by
    have hmul : Real.exp (E / 8 - 41 / 1600 * (Real.exp 1 * E)) * Real.exp (-(E / 8))
        = Real.exp (-(41 / 1600 * (Real.exp 1 * E))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 28912 * Real.exp 25 * ((m : ℝ) + 1) ^ 4 * Real.exp (-(E / 8))
        ≤ Real.exp (E / 8 - 41 / 1600 * (Real.exp 1 * E)) * Real.exp (-(E / 8)) :=
          mul_le_mul_of_nonneg_right (le_trans (blockNum₂_margin hmθ hθ0) hexpcmp)
            (Real.exp_pos _).le
      _ = Real.exp (-(41 / 1600 * (Real.exp 1 * E))) := hmul
  have hL : (3600 + 4 / Real.sqrt (2 * Real.pi * V₁) + 4 / Real.sqrt (2 * Real.pi * V₂))
        * T ^ (1 / 4 : ℝ)
      ≤ 3614 * (Real.exp 25 * Real.exp (-(E / 8))) := by
    have hT4 : (0 : ℝ) ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT0 _
    calc (3600 + 4 / Real.sqrt (2 * Real.pi * V₁) + 4 / Real.sqrt (2 * Real.pi * V₂))
          * T ^ (1 / 4 : ℝ)
        ≤ 3614 * T ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hcoef hT4
      _ ≤ 3614 * (Real.exp 25 * Real.exp (-(E / 8))) :=
          mul_le_mul_of_nonneg_left hquarter (by norm_num)
  refine le_trans hL ?_
  rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((m : ℝ) + 1) ^ 4)]
  nlinarith [hkey]

theorem blockNum₂_le {θ : ℝ} {m : ℕ} {V₁ V₂ T : ℝ} (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ)
    (hθ0 : (0 : ℝ) ≤ θ) (hV₁ : 1 / 16 ≤ V₁) (hV₂ : 1 / 16 ≤ V₂) (hT0 : 0 ≤ T)
    (hT : T ≤ blockThirdConst₂ * (Real.exp 3 * (8 * Real.log 4
            / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m))))) :
    (3600 + 4 / Real.sqrt (2 * Real.pi * V₁) + 4 / Real.sqrt (2 * Real.pi * V₂))
        * T ^ (1 / 4 : ℝ)
      ≤ blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)
        * ((1 / ((m : ℝ) + 1) ^ 2) ^ 2 / 8
          * blockScale θ (m + 1) ^ (-(1 : ℝ) / 64)) := by
  have hbt0 : (0 : ℝ) ≤ blockThirdConst₂ := blockThirdConst₂_pos.le
  have hexp3 : Real.exp 3 ≤ 21 := by
    have he : Real.exp 1 < 2.7182818286 := by linarith [Real.exp_one_lt_d9]
    have h3 : Real.exp 3 = Real.exp 1 ^ (3 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    calc Real.exp 1 ^ (3 : ℕ) ≤ (2.7182818286 : ℝ) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
      _ ≤ 21 := by norm_num
  have hexp30 : (0 : ℝ) < Real.exp 3 := Real.exp_pos _
  have hlog4 : 8 * Real.log 4 ≤ 12 := by
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      ring
    rw [h4]
    linarith
  have hlog40 : (0 : ℝ) ≤ 8 * Real.log 4 := by
    have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  refine blockNum₂_le_of_le (Kb := blockThirdConst₂ * (Real.exp 3 * (8 * Real.log 4)))
    hmθ hθ0 hV₁ hV₂ hT0 (by positivity) ?_ ?_
  · 
    have hA : Real.exp 3 * (8 * Real.log 4) ≤ 21 * 12 :=
      mul_le_mul hexp3 hlog4 hlog40 (by norm_num)
    have hA0 : (0 : ℝ) ≤ Real.exp 3 * (8 * Real.log 4) :=
      mul_nonneg hexp30.le hlog40
    have h1 : blockThirdConst₂ * (Real.exp 3 * (8 * Real.log 4)) ≤ 3036600 := by
      calc blockThirdConst₂ * (Real.exp 3 * (8 * Real.log 4))
          ≤ 12050 * (Real.exp 3 * (8 * Real.log 4)) :=
            mul_le_mul_of_nonneg_right blockThirdConst₂_le hA0
        _ ≤ 12050 * (21 * 12) := mul_le_mul_of_nonneg_left hA (by norm_num)
        _ = 3036600 := by norm_num
    have h2 : (3036600 : ℝ) ≤ Real.exp 15 := by linarith [harperBlock_exp_fifteen_ge]
    have h3 : Real.exp 15 ≤ Real.exp 100 := Real.exp_le_exp.2 (by norm_num)
    linarith
  · refine le_trans hT (le_of_eq ?_)
    ring

lemma harperBlock_exp_two_le : Real.exp 2 ≤ 7.39 := by
  have he : Real.exp 1 < 2.7182818286 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [he, (Real.exp_pos 1).le, h2]

lemma summable_blockDrift : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3))) := by
  refine ((Real.summable_one_div_nat_add_rpow 1 ((4 : ℝ) / 3)).2 (by norm_num)).congr fun m => ?_
  have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  rw [abs_of_nonneg hm, Real.rpow_neg hm, one_div]

noncomputable def blockDriftConst : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3))

lemma blockDriftConst_nonneg : 0 ≤ blockDriftConst :=
  tsum_nonneg fun _ => by positivity

lemma sum_blockDrift_le (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3)) ≤ blockDriftConst :=
  summable_blockDrift.sum_le_tsum _ (fun _ _ => by positivity)

lemma abs_cos_sub_one_le (u : ℝ) : |Real.cos u - 1| ≤ u ^ 2 / 2 := by
  have h1 : Real.cos u ≤ 1 := Real.cos_le_one u
  have h2 : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma abs_sum_cos_sub_one_block_le {θ t : ℝ} {m : ℕ} {w : Nat.Primes → ℝ}
    (hw : ∀ p ∈ primeBlockSub θ m, 0 ≤ w p) :
    |∑ p ∈ primeBlockSub θ m, (Real.cos (t * Real.log ((p : ℕ) : ℝ)) - 1) * w p|
      ≤ (t * Real.log (blockScale θ (m + 1))) ^ 2 / 2
          * ∑ p ∈ primeBlockSub θ m, w p := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq0 : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.pos
  have hqle : ((q : ℕ) : ℝ) ≤ blockScale θ (m + 1) := (mem_primeBlockSub.1 hq).2
  have hlog : Real.log ((q : ℕ) : ℝ) ≤ Real.log (blockScale θ (m + 1)) :=
    Real.log_le_log hq0 hqle
  have hlog0 : 0 ≤ Real.log ((q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have habs : |t * Real.log ((q : ℕ) : ℝ)| ≤ |t * Real.log (blockScale θ (m + 1))| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hlog0, abs_of_nonneg (le_trans hlog0 hlog)]
    exact mul_le_mul_of_nonneg_left hlog (abs_nonneg t)
  have hsq : (t * Real.log ((q : ℕ) : ℝ)) ^ 2
      ≤ (t * Real.log (blockScale θ (m + 1))) ^ 2 := by
    rw [← sq_abs (t * Real.log ((q : ℕ) : ℝ)),
      ← sq_abs (t * Real.log (blockScale θ (m + 1)))]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [abs_mul, abs_of_nonneg (hw q hq)]
  refine mul_le_mul_of_nonneg_right (le_trans (abs_cos_sub_one_le _) ?_) (hw q hq)
  linarith

theorem abs_sum_cos_sub_one_primeBlockSub_le {θ σ t : ℝ} {m : ℕ}
    (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1)
    (ht : |t| * Real.log (blockScale θ (m + 1)) ≤ ((m : ℝ) + 1) ^ (-((2 : ℝ) / 3))) :
    |∑ p ∈ primeBlockSub θ m,
        (Real.cos (t * Real.log ((p : ℕ) : ℝ)) - 1) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
      ≤ 4 * ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3)) := by
  set L := Real.log (blockScale θ (m + 1)) with hLdef
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  
  have hL : (1200000 : ℝ) ≤ L := by
    rw [hLdef, log_blockScale]
    refine le_trans harperBlock_exp_fourteen_ge (Real.exp_le_exp.2 ?_)
    push_cast
    linarith
  have hL0 : (0 : ℝ) < L := by linarith
  
  have hmass0 : ∀ q ∈ primeBlockSub θ m, (0 : ℝ) ≤ ((q : ℕ) : ℝ) ^ (-1 - 2 * σ) :=
    fun q _ => Real.rpow_nonneg (by positivity) _
  have hmass := abs_sum_rpow_primeBlockSub_sub_one_le θ σ 1 m hm3 (by norm_num) (by linarith)
  have hdiv : (60 : ℝ) / L ≤ 1 / 20000 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]
    linarith
  have hmassle : (∑ q ∈ primeBlockSub θ m, ((q : ℕ) : ℝ) ^ (-1 - 2 * σ)) ≤ 7.4 := by
    have h1 := (abs_le.1 hmass).2
    have he2 : Real.exp (2 * (1 : ℝ)) ≤ 7.39 := by
      have : (2 : ℝ) * 1 = 2 := by ring
      rw [this]
      exact harperBlock_exp_two_le
    have hd0 : (0 : ℝ) ≤ 60 / L := by positivity
    have hprod : Real.exp (2 * (1 : ℝ)) * (60 / L) ≤ 7.39 * (1 / 20000) :=
      mul_le_mul he2 hdiv hd0 (by norm_num)
    linarith
  
  have hpow : (((m : ℝ) + 1) ^ (-((2 : ℝ) / 3))) ^ 2 = ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3)) := by
    rw [← Real.rpow_natCast (((m : ℝ) + 1) ^ (-((2 : ℝ) / 3))) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have htL : |t * L| ≤ ((m : ℝ) + 1) ^ (-((2 : ℝ) / 3)) := by
    rw [abs_mul, abs_of_pos hL0]
    exact ht
  have hsq : (t * L) ^ 2 ≤ ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3)) := by
    rw [← hpow, ← sq_abs (t * L)]
    exact pow_le_pow_left₀ (abs_nonneg _) htL 2
  have hsq0 : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ (-((4 : ℝ) / 3)) := Real.rpow_nonneg (by positivity) _
  
  refine le_trans (abs_sum_cos_sub_one_block_le hmass0) ?_
  have hmassnn : (0 : ℝ) ≤ ∑ q ∈ primeBlockSub θ m, ((q : ℕ) : ℝ) ^ (-1 - 2 * σ) :=
    Finset.sum_nonneg hmass0
  nlinarith [hsq, hsq0, hmassle, hmassnn, sq_nonneg (t * L)]

lemma sum_inv_sq_range_le_two (j : ℕ) :
    ∑ m ∈ Finset.range j, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
  have h := sum_inv_sq_Icc_le_two j
  have hIcc : Finset.Icc 1 j = Finset.Ico 1 (j + 1) := by
    ext k
    simp
  rw [hIcc, Finset.sum_Ico_eq_sum_range] at h
  simp only [Nat.add_sub_cancel] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) h
  push_cast
  ring

noncomputable def blockEps (θ : ℝ) (m : ℕ) : ℝ :=
  blockScale θ (m + 1) ^ (-(1 : ℝ) / 100)

lemma blockEps_nonneg (θ : ℝ) (m : ℕ) : 0 ≤ blockEps θ m :=
  Real.rpow_nonneg (blockScale_pos θ (m + 1)).le _

lemma blockEps_eq (θ : ℝ) (m : ℕ) :
    blockEps θ m = Real.exp (-(1 / 100) * Real.exp ((m : ℝ) + 1 + θ)) := by
  rw [blockEps, blockScale, ← Real.exp_mul]
  congr 1
  push_cast
  ring

lemma blockEps_le {θ : ℝ} (hθ : (16 : ℝ) ≤ θ) (m : ℕ) :
    blockEps θ m ≤ 1 / 8 * (1 / 2) ^ m := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  
  have hEm : Real.exp 14 * (1 + (m : ℝ)) ≤ Real.exp ((m : ℝ) + 1 + θ) := by
    have h1 : (1 : ℝ) + m ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    calc Real.exp 14 * (1 + (m : ℝ)) ≤ Real.exp 14 * Real.exp (m : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos 14).le
      _ = Real.exp (14 + (m : ℝ)) := by rw [← Real.exp_add]
      _ ≤ Real.exp ((m : ℝ) + 1 + θ) := Real.exp_le_exp.2 (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hkey : Real.log 8 + (m : ℝ) ≤ 1 / 100 * Real.exp ((m : ℝ) + 1 + θ) := by
    nlinarith [hEm, harperBlock_exp_fourteen_ge, hm0, hlog2, hlog8]
  
  have hhalf : Real.exp (-(m : ℝ)) ≤ ((1 : ℝ) / 2) ^ m := by
    have he : Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ m
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [blockEps_eq]
  calc Real.exp (-(1 / 100) * Real.exp ((m : ℝ) + 1 + θ))
      ≤ Real.exp (-(Real.log 8 + (m : ℝ))) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / 8 * Real.exp (-(m : ℝ)) := by
        rw [show -(Real.log 8 + (m : ℝ)) = -Real.log 8 + -(m : ℝ) from by ring, Real.exp_add,
          Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
        norm_num
    _ ≤ 1 / 8 * ((1 : ℝ) / 2) ^ m := mul_le_mul_of_nonneg_left hhalf (by norm_num)

lemma sum_blockEps_le {θ : ℝ} (hθ : (16 : ℝ) ≤ θ) (n : ℕ) :
    ∑ m ∈ Finset.range n, blockEps θ m ≤ 1 / 4 := by
  have hgeom : ∑ m ∈ Finset.range n, ((1 : ℝ) / 2) ^ m ≤ 2 := by
    rw [geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
    have hp : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by positivity
    rw [div_le_iff_of_neg (by norm_num : ((1 : ℝ) / 2 - 1) < 0)]
    linarith
  calc ∑ m ∈ Finset.range n, blockEps θ m
      ≤ ∑ m ∈ Finset.range n, (1 / 8 : ℝ) * (1 / 2) ^ m :=
        Finset.sum_le_sum fun m _ => blockEps_le hθ m
    _ = 1 / 8 * ∑ m ∈ Finset.range n, ((1 : ℝ) / 2) ^ m := by rw [Finset.mul_sum]
    _ ≤ 1 / 8 * 2 := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ = 1 / 4 := by norm_num

lemma blockThirdConst_pos : 0 < blockThirdConst := by
  rw [blockThirdConst]
  nlinarith [absMomentConst_nonneg 3]

noncomputable def blockWindow (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1) ^ 2

lemma blockWindow_pos (m : ℕ) : 0 < blockWindow m := by
  rw [blockWindow]
  positivity

noncomputable def blockT (θ : ℝ) (m : ℕ) : ℝ :=
  blockThirdConst * (Real.exp 3 * (8 * Real.log 4
    / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m))))

noncomputable def blockQ (θ : ℝ) (m : ℕ) : ℝ :=
  blockWindow m * blockScale θ (m + 1) ^ (-(9 : ℝ) / 1600)

lemma blockQ_pos (θ : ℝ) (m : ℕ) : 0 < blockQ θ m := by
  rw [blockQ]
  have h1 := blockWindow_pos m
  have h2 : (0 : ℝ) < blockScale θ (m + 1) ^ (-(9 : ℝ) / 1600) :=
    Real.rpow_pos_of_pos (blockScale_pos θ (m + 1)) _
  positivity

noncomputable def blockT₂ (θ : ℝ) (m : ℕ) : ℝ :=
  blockThirdConst₂ * (Real.exp 3 * (8 * Real.log 4
    / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m))))

noncomputable def blockQ₂ (θ : ℝ) (m : ℕ) : ℝ :=
  blockWindow m ^ 2 / 8 * blockScale θ (m + 1) ^ (-(1 : ℝ) / 64)

lemma blockQ₂_pos (θ : ℝ) (m : ℕ) : 0 < blockQ₂ θ m := by
  rw [blockQ₂]
  have h1 := blockWindow_pos m
  have h2 : (0 : ℝ) < blockScale θ (m + 1) ^ (-(1 : ℝ) / 64) :=
    Real.rpow_pos_of_pos (blockScale_pos θ (m + 1)) _
  positivity

lemma blockT_pos (θ : ℝ) (m : ℕ) : 0 < blockT θ m := by
  have hL : (0 : ℝ) < Real.log (blockScale θ m) := by
    rw [log_blockScale]
    exact Real.exp_pos _
  have hs : (0 : ℝ) < Real.sqrt (blockScale θ m) := Real.sqrt_pos.2 (blockScale_pos θ m)
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  rw [blockT]
  have h3 : (0 : ℝ) < Real.exp 3 := Real.exp_pos _
  have hbt := blockThirdConst_pos
  positivity

lemma blockT₂_pos (θ : ℝ) (m : ℕ) : 0 < blockT₂ θ m := by
  have hL : (0 : ℝ) < Real.log (blockScale θ m) := by
    rw [log_blockScale]
    exact Real.exp_pos _
  have hs : (0 : ℝ) < Real.sqrt (blockScale θ m) := Real.sqrt_pos.2 (blockScale_pos θ m)
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  rw [blockT₂]
  have h3 : (0 : ℝ) < Real.exp 3 := Real.exp_pos _
  have hbt := blockThirdConst₂_pos
  positivity

lemma blockNum₂_le' {θ : ℝ} {m : ℕ} {V₁ V₂ : ℝ} (hmθ : (14 : ℝ) ≤ (m : ℝ) + θ)
    (hθ0 : (0 : ℝ) ≤ θ) (hV₁ : 1 / 16 ≤ V₁) (hV₂ : 1 / 16 ≤ V₂) :
    (3600 + 4 / Real.sqrt (2 * Real.pi * V₁) + 4 / Real.sqrt (2 * Real.pi * V₂))
        * blockT₂ θ m ^ (1 / 4 : ℝ)
      ≤ blockEps θ m * blockQ₂ θ m := by
  rw [blockEps, blockQ₂, blockWindow]
  exact blockNum₂_le hmθ hθ0 hV₁ hV₂ (blockT₂_pos θ m).le (le_of_eq (by rw [blockT₂]))

lemma norm_le_fifth_of_sq_eq {θ σ : ℝ} {m : ℕ} (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1)
    {p : Nat.Primes} (hp : p ∈ primeBlockSub θ m) {u : ℂ}
    (hu : ‖u‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) : ‖u‖ ≤ 1 / 5 := by
  have h : ‖u‖ ≤ blockWeightSize θ m := norm_le_of_mem_primeBlockSub hσ hp hu
  have hk := blockWeightSize_le hmθ
  linarith

lemma norm_prime_cpow_le_fifth {θ σ : ℝ} {m : ℕ} {s : ℂ} (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ)
    (hres : s.re = 1 / 2 + σ) (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1)
    {p : Nat.Primes} (hp : p ∈ primeBlockSub θ m) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5 :=
  norm_le_fifth_of_sq_eq hmθ hσ hp (norm_sq_prime_cpow_neg p hres)

lemma norm_prime_cpow_le_fifth_of_le {θ σ η : ℝ} {m : ℕ} {s : ℂ}
    (hres : s.re = 1 / 2 + σ) (hsc : 14 + 2 * η ≤ Real.exp ((m : ℝ) + θ))
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η)
    {p : Nat.Primes} (hp : p ∈ primeBlockSub θ m) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 5 := by
  have h := norm_le_of_mem_primeBlockSub_of_le hσ hp (norm_sq_prime_cpow_neg p hres)
  have hκ := blockWeightSize_le_of_le hsc
  linarith

lemma blockThirdConst_mul_sum_le_of_le {θ σ η : ℝ} {m : ℕ} {w : Nat.Primes → ℂ}
    (hmθ : (3 : ℝ) ≤ (m : ℝ) + θ)
    (hσ : |σ| * Real.log (blockScale θ (m + 1)) ≤ η)
    (hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) :
    blockThirdConst * ∑ p ∈ primeBlockSub θ m, ‖w p‖ ^ 3
      ≤ Real.exp (3 * η - 3) * blockT θ m := by
  have he : Real.exp (3 * η - 3) * Real.exp 3 = Real.exp (3 * η) := by
    rw [← Real.exp_add]; ring_nf
  have hrw : Real.exp (3 * η - 3) * blockT θ m
      = blockThirdConst * (Real.exp (3 * η) * (8 * Real.log 4
          / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m)))) := by
    rw [blockT, ← he]; ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_left (sum_norm_cube_primeBlockSub_le_of_le hmθ hσ hwn)
    blockThirdConst_pos.le

noncomputable def blockQThr (θ τ : ℝ) (m : ℕ) : ℝ :=
  blockWindow m * blockScale θ (m + 1) ^ (-τ)

lemma blockQThr_pos (θ τ : ℝ) (m : ℕ) : 0 < blockQThr θ τ m :=
  mul_pos (blockWindow_pos m) (Real.rpow_pos_of_pos (blockScale_pos _ _) _)

theorem exists_blockQThr_le_measure (E₀ a Bs : ℝ)
    (hE₀ : 0 ≤ E₀) (ha : 0 ≤ a) (hBs : 0 < Bs) :
    ∃ θ₀ : ℝ,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsSteinhausPrimeValues X μ →
      ∀ (θ σ η : ℝ) (m n : ℕ) (s : ℂ) (w : Nat.Primes → ℂ) (M : ℝ),
      θ₀ ≤ θ → m ≤ n → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ η →
      (∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) →
      0 ≤ M → M ≤ a + Bs * m →
      ∀ c, |c| ≤ M → blockQThr θ (3 / 100) m ≤ (gaussianReal
          (blockMean X μ (blockCutoff θ n) s w (primeBlockSub θ m))
          (blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ m))
          (Set.Ioc c (c + blockWindow m))).toReal := by
  have hA1 : (1 : ℝ) ≤ 2 * Real.exp (2 * E₀) := by
    have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * E₀)
    linarith
  obtain ⟨θ₁, hθ₁⟩ := exists_thr_direct (2 * Real.exp (2 * E₀)) a Bs 1 (3 / 100)
    hA1 ha hBs (by norm_num) (by norm_num)
  refine ⟨max (max θ₁ 9) (Real.log (14 + 2 * E₀)), ?_⟩
  intro Ω _ X μ hX θ σ η m n s w M hθ hmn hres hσ0 hη0 hηE hσ hwn hM0 hM
  have hAη : (1 : ℝ) ≤ 2 * Real.exp (2 * η) := by
    have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * η)
    linarith
  have hθ₁' : θ₁ ≤ θ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hθ
  have hθ9 : (9 : ℝ) ≤ θ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hθ
  have hθlog : Real.log (14 + 2 * E₀) ≤ θ := le_trans (le_max_right _ _) hθ
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm5 : (5 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hm8 : (8 : ℝ) ≤ (m : ℝ) + θ := by linarith
  
  have hsc : (14 : ℝ) + 2 * η ≤ Real.exp ((m : ℝ) + θ) := by
    have hpos : (0 : ℝ) < 14 + 2 * E₀ := by linarith
    have h1 : (14 : ℝ) + 2 * E₀ ≤ Real.exp θ := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 hθlog
    have hmt : Real.exp θ ≤ Real.exp ((m : ℝ) + θ) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hsre : 0 < s.re := re_pos_of_block_of_le hres hsc hσ
  have hb0 : (0 : ℝ) < blockScale θ m := blockScale_pos θ m
  have he2 : (7 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [h2]; nlinarith
  
  have habs := abs_blockMean_le_of_le hX hm5 hmn hres hσ0 hsc hσ hwn
  rw [blockMean_blockCutoff_eq hX hsre hmn w, blockCutoff] at habs
  have hL : (7000 : ℝ) ≤ Real.log (blockScale θ (m + 1)) := by
    rw [log_blockScale]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (7000 : ℝ) ≤ (2.7 : ℝ) ^ (9 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 9
      _ = Real.exp ((9 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (((m + 1 : ℕ) : ℝ) + θ) := Real.exp_le_exp.2 (by push_cast; linarith)
  have hmert : (60 : ℝ) / Real.log (blockScale θ (m + 1)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hbs : 2 * Real.exp (2 * η) ≤ blockScale θ m := by
    have hkey : Real.log 2 + 2 * η ≤ Real.exp ((m : ℝ) + θ) := by
      linarith [Real.log_two_lt_d9]
    have hrw : 2 * Real.exp (2 * η) = Real.exp (Real.log 2 + 2 * η) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hrw, blockScale]
    exact Real.exp_le_exp.2 hkey
  have hterm : 2 * Real.exp (2 * η) / blockScale θ m ≤ 1 := by
    rw [div_le_one hb0]; exact hbs
  have hdrift : |blockMean X μ (⌊blockScale θ (m + 1)⌋₊ + 1) s w (primeBlockSub θ m)|
      ≤ Real.exp 2 := by linarith
  have hwin : blockWindow m ≤ 1 := by
    rw [blockWindow, div_le_one (by positivity)]
    nlinarith
  have hwin0 : (0 : ℝ) < blockWindow m := blockWindow_pos m
  
  obtain ⟨hV₁, hV₂⟩ := blockMatchedVar_concrete_of_le hX θ σ η m s w hm8 hres hσ0 hsc hσ hwn
  have hV₁' : 1 / (2 * Real.exp (2 * η))
      ≤ 2 * ((blockMatchedVar X μ (⌊blockScale θ (m + 1)⌋₊ + 1) s w
        (primeBlockSub θ m) : ℝ≥0) : ℝ) := by
    have hrw : Real.exp (-(2 * η)) / 2 = 1 / (2 * Real.exp (2 * η)) := by
      rw [Real.exp_neg]
      field_simp
    rw [← hrw]; exact hV₁
  
  have hthr1 := hθ₁ θ m hθ₁'
  have hEη : 2 * Real.exp (2 * η) ≤ 2 * Real.exp (2 * E₀) := by
    have := Real.exp_le_exp.2 (by linarith : 2 * η ≤ 2 * E₀)
    linarith
  have hthr0 : 2 * Real.exp (2 * η) * (a + Bs * m + Real.exp 2 + 1) ^ 2
      + Real.log (Real.pi * 9) / 2
      ≤ 3 / 100 * Real.log (blockScale θ (m + 1)) := by
    have hsq : (0 : ℝ) ≤ (a + Bs * m + Real.exp 2 + 1) ^ 2 := sq_nonneg _
    nlinarith [hthr1, hEη, hsq]
  have henv : M + |blockMean X μ (⌊blockScale θ (m + 1)⌋₊ + 1) s w (primeBlockSub θ m)|
      + blockWindow m ≤ a + Bs * m + Real.exp 2 + 1 := by linarith
  have henv0 : (0 : ℝ) ≤ M
      + |blockMean X μ (⌊blockScale θ (m + 1)⌋₊ + 1) s w (primeBlockSub θ m)|
      + blockWindow m := by positivity
  have hthr : 2 * Real.exp (2 * η) * (M
        + |blockMean X μ (⌊blockScale θ (m + 1)⌋₊ + 1) s w (primeBlockSub θ m)|
        + blockWindow m) ^ 2 + Real.log (Real.pi * 9) / 2
      ≤ 3 / 100 * Real.log (blockScale θ (m + 1)) := by
    have hmono := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ henv0 henv 2)
      (by linarith : (0 : ℝ) ≤ 2 * Real.exp (2 * η))
    linarith
  have hmain := le_toReal_measure_Ioc_blockGaussian_of_thr hX hm5 hres hsc hσ hwn
    hwin0.le (by linarith : (0 : ℝ) < 2 * Real.exp (2 * η)) (by norm_num : (0 : ℝ) < 9)
    hV₁' hV₂ hthr
  intro c hc
  rw [blockQThr, blockMean_blockCutoff_eq hX hsre hmn w,
    blockMatchedVar_blockCutoff_eq hX hsre hmn w]
  simp only [blockCutoff]
  exact hmain c hc

lemma hsigma_of_top {ϑ σ : ℝ} {n : ℕ} (h : |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1) :
    ∀ m, m ≤ n → |σ| * Real.log (blockScale ϑ (m + 1)) ≤ 1 := by
  intro m hm
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg σ)) h
  have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hm
  rw [log_blockScale, log_blockScale]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith

lemma hsigma_of_top_of_le {ϑ σ η : ℝ} {n : ℕ}
    (h : |σ| * Real.log (blockScale ϑ (n + 1)) ≤ η) :
    ∀ m, m ≤ n → |σ| * Real.log (blockScale ϑ (m + 1)) ≤ η := by
  intro m hm
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg σ)) h
  exact Real.log_le_log (blockScale_pos ϑ (m + 1)) (blockScale_mono ϑ (by omega))

theorem exists_isWindowComparison_steinhaus_of_le
    (E₀ a Bs : ℝ) (hE₀ : 0 ≤ E₀) (ha : 0 ≤ a) (hBs : 0 < Bs) :
    ∃ θ₀ : ℝ,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsSteinhausPrimeValues X μ →
      ∀ (θ σ η : ℝ) (n : ℕ) (s : ℂ) (M : ℕ → ℝ),
      θ₀ ≤ θ → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
      |σ| * Real.log (blockScale θ (n + 1)) ≤ η →
      (∀ m, 0 ≤ M m) → (∀ m, M m ≤ a + Bs * m) →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ℕ → Ω' → ℝ),
        IsProbabilityMeasure Q ∧ (∀ m, Measurable (N m)) ∧ iIndepFun N Q ∧
        (∀ m, Q.map (N m)
          = gaussianReal (blockGaussMean X μ θ n s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m)
              (blockGaussVar X μ θ n s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m)) ∧
        (∀ k, k ≤ n → IsWindowComparison
          (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff θ n) s μ) Q
          (fun m ω => ∑ p ∈ primeBlockSub θ (m + k),
            localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω))
          (fun m => N (m + k)) (fun m => blockWindow (m + k)) (fun m => M (m + k)) (n - k)
          (1 / 2)) := by
  obtain ⟨θq, hθq⟩ := exists_blockQThr_le_measure E₀ a Bs hE₀ ha hBs
  obtain ⟨θn, hθn⟩ := exists_blockNum_le_of_scale E₀ ((3 * E₀ + 8) / 4) hE₀ (by linarith)
  refine ⟨max (max θq θn) (max 125 (Real.log (14 + 2 * E₀))), ?_⟩
  intro Ω _ X μ hX θ σ η n s M hθ hres hσ0 hη0 hηE hσtop hM0 hM
  have hθq' : θq ≤ θ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hθ
  have hθn' : θn ≤ θ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hθ
  have hθ125 : (125 : ℝ) ≤ θ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθ
  have hθlog : Real.log (14 + 2 * E₀) ≤ θ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hθ
  have hsc : ∀ m : ℕ, (14 : ℝ) + 2 * η ≤ Real.exp ((m : ℝ) + θ) := by
    intro m
    have hpos : (0 : ℝ) < 14 + 2 * E₀ := by linarith
    have h1 : (14 : ℝ) + 2 * E₀ ≤ Real.exp θ := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 hθlog
    have hmt : Real.exp θ ≤ Real.exp ((m : ℝ) + θ) :=
      Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  set w : Nat.Primes → ℂ := fun p => ((p : ℕ) : ℂ) ^ (-s) with hwdef
  have hσm := hsigma_of_top_of_le hσtop
  have hmθ : ∀ m : ℕ, (14 : ℝ) ≤ (m : ℝ) + θ := by
    intro m
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hm3 : ∀ m : ℕ, (3 : ℝ) ≤ (m : ℝ) + θ := fun m => by linarith [hmθ m]
  have hm5 : ∀ m : ℕ, (5 : ℝ) ≤ (m : ℝ) + θ := fun m => by linarith [hmθ m]
  have hm8 : ∀ m : ℕ, (8 : ℝ) ≤ (m : ℝ) + θ := fun m => by linarith [hmθ m]
  have hwn : ∀ m : ℕ, ∀ p ∈ primeBlockSub θ m,
      ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := fun m p _ => norm_sq_prime_cpow_neg p hres
  have hs : 0 < s.re := re_pos_of_block_of_le hres (hsc 0) (hσm 0 (Nat.zero_le n))
  have hV : ∀ m, m ≤ n →
      Real.exp (-(2 * η)) / 2
          ≤ 2 * ((blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ m) : ℝ≥0) : ℝ)
            ≤ 9 := by
    intro m hm
    rw [blockMatchedVar_blockCutoff_eq hX hs hm w, blockCutoff]
    exact blockMatchedVar_concrete_of_le hX θ σ η m s w (hm8 m) hres hσ0 (hsc m)
      (hσm m hm) (hwn m)
  
  have hlog40 : (0 : ℝ) ≤ 8 * Real.log 4 := by
    have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hbt0 : (0 : ℝ) < blockThirdConst := blockThirdConst_pos
  have hKb0 : (0 : ℝ) ≤ Real.exp (3 * η) * (blockThirdConst * (8 * Real.log 4)) := by
    have := Real.exp_pos (3 * η)
    positivity
  have hKb : Real.exp (3 * η) * (blockThirdConst * (8 * Real.log 4))
      ≤ Real.exp (4 * ((3 * E₀ + 8) / 4)) := by
    have h1152 : blockThirdConst * (8 * Real.log 4) ≤ 1152 := by
      have hb := blockThirdConst_le
      have hl : 8 * Real.log 4 ≤ 12 := by
        have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
          push_cast
          ring
        rw [h4]
        linarith
      nlinarith [hbt0, hlog40]
    have he8 : (1152 : ℝ) ≤ Real.exp 8 := by
      have he : (2.7182 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      simpa using le_exp_natCast_of_le_pow (c := 2.7182) (k := 8)
        (by norm_num) he.le (by norm_num)
    have hsplit : Real.exp (4 * ((3 * E₀ + 8) / 4)) = Real.exp (3 * E₀) * Real.exp 8 := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3η : Real.exp (3 * η) ≤ Real.exp (3 * E₀) := Real.exp_le_exp.2 (by linarith)
    rw [hsplit]
    have hc0 : (0 : ℝ) ≤ blockThirdConst * (8 * Real.log 4) := by positivity
    exact mul_le_mul h3η (le_trans h1152 he8) hc0 (Real.exp_pos _).le
  have hnum : ∀ m, m < n → (450 + 4 / Real.sqrt (2 * Real.pi *
        ((blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ m) : ℝ≥0) : ℝ)))
      * (Real.exp (3 * η - 3) * blockT θ m) ^ (1 / 4 : ℝ)
        ≤ blockEps θ m * blockQThr θ (3 / 100) m := by
    intro m hm
    have hVm := (hV m (le_of_lt hm)).1
    have hVge : Real.exp (-(2 * η)) / 4
        ≤ ((blockMatchedVar X μ (blockCutoff θ n) s w (primeBlockSub θ m) : ℝ≥0) : ℝ) := by
      linarith
    have hT0 : (0 : ℝ) ≤ Real.exp (3 * η - 3) * blockT θ m := by
      have h1 : (0 : ℝ) < blockT θ m := blockT_pos θ m
      have h2 : (0 : ℝ) < Real.exp (3 * η - 3) := Real.exp_pos _
      positivity
    have he3 : Real.exp (3 * η - 3) * Real.exp 3 = Real.exp (3 * η) := by
      rw [← Real.exp_add]; ring_nf
    have hden : (0 : ℝ) < Real.sqrt (blockScale θ m) * Real.log (blockScale θ m) := by
      have h1 : (0 : ℝ) < Real.sqrt (blockScale θ m) := Real.sqrt_pos.2 (blockScale_pos θ m)
      have h2 : (0 : ℝ) < Real.log (blockScale θ m) := by
        rw [log_blockScale]; exact Real.exp_pos _
      positivity
    have hTle : Real.exp (3 * η - 3) * blockT θ m
        ≤ Real.exp (3 * η) * (blockThirdConst * (8 * Real.log 4))
          / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m)) :=
      le_of_eq (by rw [blockT, ← he3]; field_simp [hden.ne'])
    have h := hθn θ η _ _ _ m hθn' hη0 hηE hVge hT0 hKb0 hKb hTle
    rw [blockEps, blockQThr, blockWindow]
    refine le_trans h (le_of_eq ?_)
    norm_num
  obtain ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw, hcmp⟩ :=
    exists_isWindowComparison_primeBlockSub (X := X) (μ := μ) (W := blockWindow) (M := M)
      (T := fun m => Real.exp (3 * η - 3) * blockT θ m) (q := blockQThr θ (3 / 100))
      (ε := blockEps θ) (E := 1 / 4) hX hs
      (fun m _ p hp => norm_prime_cpow_le_fifth_of_le hres (hsc m) (hσm m (by omega)) hp)
      (fun m _ p hp => norm_prime_cpow_le_fifth_of_le hres (hsc m) (hσm m (by omega)) hp)
      (fun m _ => by
        have h1 : (0 : ℝ) < blockT θ m := blockT_pos θ m
        have h2 : (0 : ℝ) < Real.exp (3 * η - 3) := Real.exp_pos _
        positivity)
      (fun m _ => blockQThr_pos θ (3 / 100) m)
      (fun m hm => by
        have h := (hV m (le_of_lt hm)).1
        have hpos : (0 : ℝ) < Real.exp (-(2 * η)) := Real.exp_pos _
        intro hzero
        rw [hzero] at h
        norm_num at h
        linarith)
      (fun m hm => blockThirdConst_mul_sum_le_of_le (hm3 m) (hσm m (le_of_lt hm)) (hwn m))
      (fun m hm => hθq Ω X μ hX θ σ η m n s w (M m) hθq' (le_of_lt hm) hres hσ0 hη0 hηE
        (hσm m (le_of_lt hm)) (hwn m) (hM0 m) (hM m))
      hnum
      (fun m _ => blockEps_nonneg θ m) (sum_blockEps_le (by linarith) n) (by norm_num)
  refine ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw, fun k hk => ?_⟩
  have h := hcmp k hk
  rwa [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h

theorem exists_isWindowComparison_steinhaus_of_range
    (E₀ a Bs : ℝ) (hE₀ : 0 ≤ E₀) (ha : 0 ≤ a) (hBs : 0 < Bs) :
    ∃ θ₀ : ℝ,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsSteinhausPrimeValues X μ →
      ∀ (θ σ η : ℝ) (nT nR : ℕ) (s : ℂ) (M : ℕ → ℝ),
      θ₀ ≤ θ → nR ≤ nT → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
      |σ| * Real.log (blockScale θ (nR + 1)) ≤ η →
      (∀ m, 0 ≤ M m) → (∀ m, M m ≤ a + Bs * m) →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ℕ → Ω' → ℝ),
        IsProbabilityMeasure Q ∧ (∀ m, Measurable (N m)) ∧ iIndepFun N Q ∧
        (∀ m, Q.map (N m)
          = gaussianReal (blockGaussMean X μ θ nR s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m)
              (blockGaussVar X μ θ nR s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m)) ∧
        (∀ k, k ≤ nR → IsWindowComparison
          (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff θ nT) s μ) Q
          (fun m ω => ∑ p ∈ primeBlockSub θ (m + k),
            localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω))
          (fun m => N (m + k)) (fun m => blockWindow (m + k)) (fun m => M (m + k)) (nR - k)
          (1 / 2)) := by
  obtain ⟨θq, hθq⟩ := exists_blockQThr_le_measure E₀ a Bs hE₀ ha hBs
  obtain ⟨θn, hθn⟩ := exists_blockNum_le_of_scale E₀ ((3 * E₀ + 8) / 4) hE₀ (by linarith)
  refine ⟨max (max θq θn) (max 125 (Real.log (14 + 2 * E₀))), ?_⟩
  intro Ω _ X μ hX θ σ η nT nR s M hθ hnRT hres hσ0 hη0 hηE hσtop hM0 hM
  have hy : blockCutoff θ nR ≤ blockCutoff θ nT := blockCutoff_mono θ hnRT
  have hθq' : θq ≤ θ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hθ
  have hθn' : θn ≤ θ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hθ
  have hθ125 : (125 : ℝ) ≤ θ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθ
  have hθlog : Real.log (14 + 2 * E₀) ≤ θ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hθ
  have hsc : ∀ m : ℕ, (14 : ℝ) + 2 * η ≤ Real.exp ((m : ℝ) + θ) := by
    intro m
    have hpos : (0 : ℝ) < 14 + 2 * E₀ := by linarith
    have h1 : (14 : ℝ) + 2 * E₀ ≤ Real.exp θ := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 hθlog
    have hmt : Real.exp θ ≤ Real.exp ((m : ℝ) + θ) :=
      Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  set w : Nat.Primes → ℂ := fun p => ((p : ℕ) : ℂ) ^ (-s) with hwdef
  have hσm := hsigma_of_top_of_le hσtop
  have hmθ : ∀ m : ℕ, (14 : ℝ) ≤ (m : ℝ) + θ := by
    intro m
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hm3 : ∀ m : ℕ, (3 : ℝ) ≤ (m : ℝ) + θ := fun m => by linarith [hmθ m]
  have hm5 : ∀ m : ℕ, (5 : ℝ) ≤ (m : ℝ) + θ := fun m => by linarith [hmθ m]
  have hm8 : ∀ m : ℕ, (8 : ℝ) ≤ (m : ℝ) + θ := fun m => by linarith [hmθ m]
  have hwn : ∀ m : ℕ, ∀ p ∈ primeBlockSub θ m,
      ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := fun m p _ => norm_sq_prime_cpow_neg p hres
  have hs : 0 < s.re := re_pos_of_block_of_le hres (hsc 0) (hσm 0 (Nat.zero_le nR))
  have hV : ∀ m, m ≤ nR →
      Real.exp (-(2 * η)) / 2
          ≤ 2 * ((blockMatchedVar X μ (blockCutoff θ nT) s w (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVar X μ (blockCutoff θ nT) s w (primeBlockSub θ m) : ℝ≥0) : ℝ)
            ≤ 9 := by
    intro m hm
    rw [blockMatchedVar_blockCutoff_eq hX hs (by omega : m ≤ nT) w, blockCutoff]
    exact blockMatchedVar_concrete_of_le hX θ σ η m s w (hm8 m) hres hσ0 (hsc m)
      (hσm m hm) (hwn m)
  
  have hlog40 : (0 : ℝ) ≤ 8 * Real.log 4 := by
    have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hbt0 : (0 : ℝ) < blockThirdConst := blockThirdConst_pos
  have hKb0 : (0 : ℝ) ≤ Real.exp (3 * η) * (blockThirdConst * (8 * Real.log 4)) := by
    have := Real.exp_pos (3 * η)
    positivity
  have hKb : Real.exp (3 * η) * (blockThirdConst * (8 * Real.log 4))
      ≤ Real.exp (4 * ((3 * E₀ + 8) / 4)) := by
    have h1152 : blockThirdConst * (8 * Real.log 4) ≤ 1152 := by
      have hb := blockThirdConst_le
      have hl : 8 * Real.log 4 ≤ 12 := by
        have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
          push_cast
          ring
        rw [h4]
        linarith
      nlinarith [hbt0, hlog40]
    have he8 : (1152 : ℝ) ≤ Real.exp 8 := by
      have he : (2.7182 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      simpa using le_exp_natCast_of_le_pow (c := 2.7182) (k := 8)
        (by norm_num) he.le (by norm_num)
    have hsplit : Real.exp (4 * ((3 * E₀ + 8) / 4)) = Real.exp (3 * E₀) * Real.exp 8 := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3η : Real.exp (3 * η) ≤ Real.exp (3 * E₀) := Real.exp_le_exp.2 (by linarith)
    rw [hsplit]
    have hc0 : (0 : ℝ) ≤ blockThirdConst * (8 * Real.log 4) := by positivity
    exact mul_le_mul h3η (le_trans h1152 he8) hc0 (Real.exp_pos _).le
  have hnum : ∀ m, m < nR → (450 + 4 / Real.sqrt (2 * Real.pi *
        ((blockMatchedVar X μ (blockCutoff θ nT) s w (primeBlockSub θ m) : ℝ≥0) : ℝ)))
      * (Real.exp (3 * η - 3) * blockT θ m) ^ (1 / 4 : ℝ)
        ≤ blockEps θ m * blockQThr θ (3 / 100) m := by
    intro m hm
    have hVm := (hV m (le_of_lt hm)).1
    have hVge : Real.exp (-(2 * η)) / 4
        ≤ ((blockMatchedVar X μ (blockCutoff θ nT) s w (primeBlockSub θ m) : ℝ≥0) : ℝ) := by
      linarith
    have hT0 : (0 : ℝ) ≤ Real.exp (3 * η - 3) * blockT θ m := by
      have h1 : (0 : ℝ) < blockT θ m := blockT_pos θ m
      have h2 : (0 : ℝ) < Real.exp (3 * η - 3) := Real.exp_pos _
      positivity
    have he3 : Real.exp (3 * η - 3) * Real.exp 3 = Real.exp (3 * η) := by
      rw [← Real.exp_add]; ring_nf
    have hden : (0 : ℝ) < Real.sqrt (blockScale θ m) * Real.log (blockScale θ m) := by
      have h1 : (0 : ℝ) < Real.sqrt (blockScale θ m) := Real.sqrt_pos.2 (blockScale_pos θ m)
      have h2 : (0 : ℝ) < Real.log (blockScale θ m) := by
        rw [log_blockScale]; exact Real.exp_pos _
      positivity
    have hTle : Real.exp (3 * η - 3) * blockT θ m
        ≤ Real.exp (3 * η) * (blockThirdConst * (8 * Real.log 4))
          / (Real.sqrt (blockScale θ m) * Real.log (blockScale θ m)) :=
      le_of_eq (by rw [blockT, ← he3]; field_simp [hden.ne'])
    have h := hθn θ η _ _ _ m hθn' hη0 hηE hVge hT0 hKb0 hKb hTle
    rw [blockEps, blockQThr, blockWindow]
    refine le_trans h (le_of_eq ?_)
    norm_num
  obtain ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw, hcmp⟩ :=
    exists_isWindowComparison_primeBlockSub_of_cutoff (X := X) (μ := μ) (n := nR)
      (W := blockWindow) (M := M)
      (T := fun m => Real.exp (3 * η - 3) * blockT θ m) (q := blockQThr θ (3 / 100))
      (ε := blockEps θ) (E := 1 / 4) hX hs hy
      (fun m _ p hp => norm_prime_cpow_le_fifth_of_le hres (hsc m) (hσm m (by omega)) hp)
      (fun m _ p hp => norm_prime_cpow_le_fifth_of_le hres (hsc m) (hσm m (by omega)) hp)
      (fun m _ => by
        have h1 : (0 : ℝ) < blockT θ m := blockT_pos θ m
        have h2 : (0 : ℝ) < Real.exp (3 * η - 3) := Real.exp_pos _
        positivity)
      (fun m _ => blockQThr_pos θ (3 / 100) m)
      (fun m hm => by
        have h := (hV m (le_of_lt hm)).1
        have hpos : (0 : ℝ) < Real.exp (-(2 * η)) := Real.exp_pos _
        intro hzero
        rw [hzero] at h
        norm_num at h
        linarith)
      (fun m hm => blockThirdConst_mul_sum_le_of_le (hm3 m) (hσm m (le_of_lt hm)) (hwn m))
      (fun m hm => hθq Ω X μ hX θ σ η m nT s w (M m) hθq' (by omega) hres hσ0 hη0 hηE
        (hσm m (le_of_lt hm)) (hwn m) (hM0 m) (hM m))
      hnum
      (fun m _ => blockEps_nonneg θ m) (sum_blockEps_le (by linarith) nR) (by norm_num)
  have hNlaw' : ∀ m, Q.map (N m)
      = gaussianReal (blockGaussMean X μ θ nR s w m) (blockGaussVar X μ θ nR s w m) := by
    intro m
    rw [hNlaw m, congrFun (blockGaussMeanAt_eq hX hs hy w) m,
      congrFun (blockGaussVarAt_eq hX hs hy w) m]
  refine ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw', fun k hk => ?_⟩
  have h := hcmp k hk
  rwa [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h

lemma sum_blockGaussMean_eq (X : ℕ → Ω → ℂ) (μ : Measure Ω) (θ : ℝ) (n : ℕ) (s : ℂ)
    (w : Nat.Primes → ℂ) {j : ℕ} (hj : j ≤ n + 1) :
    ∑ m ∈ Finset.range j, blockGaussMean X μ θ n s w m
      = ∑ m ∈ Finset.range j, blockMean X μ (blockCutoff θ n) s w (primeBlockSub θ m) :=
  Finset.sum_congr rfl fun m hm => by
    have : m < j := Finset.mem_range.1 hm
    exact blockGaussMean_of_le (by omega)

noncomputable def driftConst (θ : ℝ) : ℝ :=
  4 * Real.exp 2 + 120 * Real.exp 2 * Real.exp (-(1 + θ))
    + 4 * Real.exp 2 * (Real.exp 2 * Real.exp (-θ))
    + 4 * blockDriftConst

lemma driftConst_nonneg (θ : ℝ) : 0 ≤ driftConst θ := by
  rw [driftConst]
  have h1 : (0 : ℝ) ≤ 4 * Real.exp 2 + 120 * Real.exp 2 * Real.exp (-(1 + θ))
      + 4 * Real.exp 2 * (Real.exp 2 * Real.exp (-θ)) := by positivity
  linarith [blockDriftConst_nonneg]

lemma driftConst_antitone {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) : driftConst θ₂ ≤ driftConst θ₁ := by
  rw [driftConst, driftConst]
  have he : (0 : ℝ) < Real.exp 2 := Real.exp_pos _
  have h1 : Real.exp (-(1 + θ₂)) ≤ Real.exp (-(1 + θ₁)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-θ₂) ≤ Real.exp (-θ₁) := Real.exp_le_exp.2 (by linarith)
  have hA : 120 * Real.exp 2 * Real.exp (-(1 + θ₂))
      ≤ 120 * Real.exp 2 * Real.exp (-(1 + θ₁)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hB : 4 * Real.exp 2 * (Real.exp 2 * Real.exp (-θ₂))
      ≤ 4 * Real.exp 2 * (Real.exp 2 * Real.exp (-θ₁)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 he.le) (by positivity)
  linarith

noncomputable def blockSlope (θ : ℝ) : ℝ :=
  result2Slope (1 / 16) (9 / 2) + 2 + driftConst θ

lemma sigma_le_one_of_drop {θ σ K : ℝ} {n r : ℕ} (hK : K ≤ Real.exp r) (hrn : r ≤ n)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ K) :
    |σ| * Real.log (blockScale θ (n - r + 1)) ≤ 1 := by
  refine le_trans (sigma_le_mul_exp_sub θ σ K hσ) ?_
  have hcast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
  rw [hcast, show (n : ℝ) - (r : ℝ) - (n : ℝ) = -(r : ℝ) by ring, Real.exp_neg,
    inv_eq_one_div, mul_one_div, div_le_one (Real.exp_pos _)]
  exact hK

noncomputable def dropOf (E₀ : ℝ) : ℕ := ⌈Real.log (max E₀ 1)⌉₊

lemma le_exp_dropOf (E₀ : ℝ) : max E₀ 1 ≤ Real.exp (dropOf E₀) := by
  rw [dropOf]
  have hmax1 : (1 : ℝ) ≤ max E₀ 1 := le_max_right _ _
  have h1 : Real.log (max E₀ 1) ≤ ((⌈Real.log (max E₀ 1)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h2 := Real.exp_le_exp.2 h1
  rwa [Real.exp_log (by linarith : (0 : ℝ) < max E₀ 1)] at h2

lemma exists_drop (E₀ : ℝ) : ∃ d : ℕ, max E₀ 1 ≤ Real.exp d :=
  ⟨dropOf E₀, le_exp_dropOf E₀⟩

theorem exists_isWindowComparison_steinhaus_of_top (a Bs : ℝ) (ha : 0 ≤ a) (hBs : 0 < Bs) :
    ∃ θ₀ : ℝ,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsSteinhausPrimeValues X μ →
      ∀ (θ σ η : ℝ) (d n : ℕ) (s : ℂ) (M : ℕ → ℝ),
      θ₀ ≤ θ → 2 * d ≤ n → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ Real.exp d →
      |σ| * Real.log (blockScale θ (n + 1)) ≤ η →
      (∀ m, 0 ≤ M m) → (∀ m, M m ≤ a + Bs * m) →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (N : ℕ → Ω' → ℝ),
        IsProbabilityMeasure Q ∧ (∀ m, Measurable (N m)) ∧ iIndepFun N Q ∧
        (∀ m, Q.map (N m)
          = gaussianReal (blockGaussMean X μ θ (n - d) s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m)
              (blockGaussVar X μ θ (n - d) s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m)) ∧
        (∀ k, k ≤ n - d → IsWindowComparison
          (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff θ n) s μ) Q
          (fun m ω => ∑ p ∈ primeBlockSub θ (m + k),
            localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω))
          (fun m => N (m + k)) (fun m => blockWindow (m + k)) (fun m => M (m + k))
          (n - d - k) (1 / 2)) := by
  obtain ⟨θ₀, H⟩ := exists_isWindowComparison_steinhaus_of_range 1 a Bs zero_le_one ha hBs
  refine ⟨θ₀, ?_⟩
  intro Ω _ X μ hX θ σ η d n s M hθ hrn hres hσ0 hη0 hηE hσtop hM0 hM
  exact H Ω X μ hX θ σ 1 n (n - d) s M hθ (by omega) hres hσ0 zero_le_one le_rfl
    (sigma_le_one_of_drop le_rfl (by omega) (le_trans hσtop hηE)) hM0 hM

theorem abs_sum_blockGaussMean_sub_le (hX : IsSteinhausPrimeValues X μ) {s : ℂ} {θ σ : ℝ}
    {n j : ℕ} (hθ3 : (5 : ℝ) ≤ θ) (hj : j ≤ n + 1) (hres : s.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ 1) :
    |(∑ m ∈ Finset.range j,
        blockGaussMean X μ θ n s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m) - (j : ℝ)|
      ≤ driftConst θ := by
  rw [sum_blockGaussMean_eq X μ θ n s _ hj, driftConst]
  linarith [abs_sum_blockMean_sub_le hX hθ3 hj hres hσ, blockDriftConst_nonneg]

noncomputable def driftConstOf (K θ : ℝ) : ℝ :=
  45 * Real.sqrt K + 120 * Real.exp 2 * Real.exp (-(1 + θ))
    + 4 * Real.exp (4 * K) * (Real.exp 2 * Real.exp (-θ))
    + 4 * blockDriftConst

lemma driftConstOf_nonneg (K θ : ℝ) : 0 ≤ driftConstOf K θ := by
  rw [driftConstOf]
  have h1 : (0 : ℝ) ≤ 45 * Real.sqrt K + 120 * Real.exp 2 * Real.exp (-(1 + θ))
      + 4 * Real.exp (4 * K) * (Real.exp 2 * Real.exp (-θ)) := by positivity
  linarith [blockDriftConst_nonneg]

theorem abs_sum_blockGaussMean_sub_le_of_le (hX : IsSteinhausPrimeValues X μ) {s : ℂ}
    {θ σ K : ℝ} {n j : ℕ} (hθ3 : (5 : ℝ) ≤ θ) (hj : j ≤ n + 1) (hres : s.re = 1 / 2 + σ)
    (hσ0 : 0 ≤ σ) (hK0 : 0 ≤ K) (hsc : 14 + 2 * K ≤ Real.exp θ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ K) :
    |(∑ m ∈ Finset.range j,
        blockGaussMean X μ θ n s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m) - (j : ℝ)|
      ≤ driftConstOf K θ := by
  rw [sum_blockGaussMean_eq X μ θ n s _ hj, driftConstOf]
  linarith [abs_sum_blockMean_sub_le_of_le hX hθ3 hj hres hσ0 hK0 hsc hσ,
    blockDriftConst_nonneg]

lemma measurable_blockLocalLog (hX : IsSteinhausPrimeValues X μ) (θ : ℝ) (w : Nat.Primes → ℂ)
    (m : ℕ) :
    Measurable (fun ω => ∑ p ∈ primeBlockSub θ m, localLog (w p) (X (p : ℕ) ω)) :=
  Finset.measurable_sum _ fun p _ =>
    (measurable_localLog (w p)).comp (hX.measurable (p : ℕ) p.2)

theorem exists_isGaussianWalk_steinhaus_of_le
    (E₀ a Bs : ℝ) (hE₀ : 0 ≤ E₀) (ha : 0 ≤ a) (hBs : 0 < Bs) :
    ∃ θ₀ : ℝ,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsSteinhausPrimeValues X μ →
      ∀ (θ σ η : ℝ) (n : ℕ) (s : ℂ) (M : ℕ → ℝ),
      θ₀ ≤ θ → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
      |σ| * Real.log (blockScale θ (n + 1)) ≤ η →
      (∀ m, 0 ≤ M m) → (∀ m, M m ≤ a + Bs * m) →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (G N : ℕ → Ω' → ℝ) (v : ℕ → ℝ≥0),
        IsProbabilityMeasure Q ∧ IsGaussianWalk G v Q ∧ (∀ m, Measurable (N m)) ∧
        (∀ m ω, N m ω
          = G m ω + blockGaussMean X μ θ n s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m) ∧
        (∀ i, Real.exp (-(2 * η)) / 4 ≤ (v i : ℝ)) ∧ (∀ i, (v i : ℝ) ≤ 9 / 2) ∧
        (∀ k, k ≤ n → IsWindowComparison
          (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff θ n) s μ) Q
          (fun m ω => ∑ p ∈ primeBlockSub θ (m + k),
            localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω))
          (fun m => N (m + k)) (fun m => blockWindow (m + k)) (fun m => M (m + k)) (n - k)
          (1 / 2)) := by
  obtain ⟨θw, hθw⟩ := exists_isWindowComparison_steinhaus_of_le E₀ a Bs hE₀ ha hBs
  refine ⟨max θw (max 125 (Real.log (14 + 2 * E₀))), ?_⟩
  intro Ω _ X μ hX θ σ η n s M hθ hres hσ0 hη0 hηE hσtop hM0 hM
  have hθw' : θw ≤ θ := le_trans (le_max_left _ _) hθ
  have hθ125 : (125 : ℝ) ≤ θ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθ
  have hθlog : Real.log (14 + 2 * E₀) ≤ θ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hθ
  have hθE : (14 : ℝ) + 2 * E₀ ≤ Real.exp θ := by
    have hpos : (0 : ℝ) < 14 + 2 * E₀ := by linarith
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 hθlog
  obtain ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw, hcmp⟩ :=
    hθw Ω X μ hX θ σ η n s M hθw' hres hσ0 hη0 hηE hσtop hM0 hM
  have hσm := hsigma_of_top_of_le hσtop
  have hs : 0 < s.re :=
    re_pos_of_block_of_le hres (scale_cond_of_le hηE hθE) (hσm 0 (Nat.zero_le n))
  have hwn : ∀ j : ℕ, j ≤ n → ∀ p ∈ primeBlockSub θ j,
      ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) :=
    fun _ _ p _ => norm_sq_prime_cpow_neg p hres
  have hvb := blockGaussVar_bounds_of_le hX (by linarith : (8 : ℝ) ≤ θ) hs hres hσ0
    (fun j => scale_cond_of_le hηE hθE) hσm hwn
  exact ⟨Ω', mΩ', Q, fun m ω => N m ω
      - blockGaussMean X μ θ n s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m, N,
    blockGaussVar X μ θ n s (fun p => ((p : ℕ) : ℂ) ^ (-s)), hQ,
    isGaussianWalk_sub_const hNm hNi hNlaw, hNm, fun m ω => by ring,
    fun i => (hvb i).1, fun i => (hvb i).2, hcmp⟩

theorem exists_isGaussianWalk_steinhaus_of_top (a Bs : ℝ) (ha : 0 ≤ a) (hBs : 0 < Bs) :
    ∃ θ₀ : ℝ,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsSteinhausPrimeValues X μ →
      ∀ (θ σ η : ℝ) (d n : ℕ) (s : ℂ) (M : ℕ → ℝ),
      θ₀ ≤ θ → 2 * d ≤ n → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ Real.exp d →
      |σ| * Real.log (blockScale θ (n + 1)) ≤ η →
      (∀ m, 0 ≤ M m) → (∀ m, M m ≤ a + Bs * m) →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (G N : ℕ → Ω' → ℝ)
          (v : ℕ → ℝ≥0),
        IsProbabilityMeasure Q ∧ IsGaussianWalk G v Q ∧ (∀ m, Measurable (N m)) ∧
        (∀ m ω, N m ω
          = G m ω + blockGaussMean X μ θ (n - d) s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m) ∧
        (∀ i, (1 : ℝ) / 16 ≤ (v i : ℝ)) ∧ (∀ i, (v i : ℝ) ≤ 9 / 2) ∧
        (∀ k, k ≤ n - d → IsWindowComparison
          (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff θ n) s μ) Q
          (fun m ω => ∑ p ∈ primeBlockSub θ (m + k),
            localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω))
          (fun m => N (m + k)) (fun m => blockWindow (m + k)) (fun m => M (m + k))
          (n - d - k) (1 / 2)) := by
  obtain ⟨θ₁, H⟩ := exists_isWindowComparison_steinhaus_of_top a Bs ha hBs
  refine ⟨max θ₁ 125, ?_⟩
  intro Ω _ X μ hX θ σ η d n s M hθ hrn hres hσ0 hη0 hηE hσtop hM0 hM
  have hθ₁ : θ₁ ≤ θ := le_trans (le_max_left _ _) hθ
  have hθ125 : (125 : ℝ) ≤ θ := le_trans (le_max_right _ _) hθ
  obtain ⟨Ω', mΩ', Q, N, hQ, hNm, hNi, hNlaw, hcmp⟩ :=
    H Ω X μ hX θ σ η d n s M hθ₁ hrn hres hσ0 hη0 hηE hσtop hM0 hM
  set w : Nat.Primes → ℂ := fun p => ((p : ℕ) : ℂ) ^ (-s) with hwdef
  
  have hσ1 : |σ| * Real.log (blockScale θ (n - d + 1)) ≤ 1 :=
    sigma_le_one_of_drop le_rfl (by omega) (le_trans hσtop hηE)
  have hσ := hsigma_of_top hσ1
  have hm3 : (3 : ℝ) ≤ ((0 : ℕ) : ℝ) + θ := by push_cast; linarith
  have hs : 0 < s.re := re_pos_of_block hm3 hres (hσ 0 (Nat.zero_le _))
  have hwn : ∀ j : ℕ, j ≤ n - d → ∀ p ∈ primeBlockSub θ j,
      ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) :=
    fun _ _ p _ => norm_sq_prime_cpow_neg p hres
  have hvb := blockGaussVar_bounds hX (by linarith : (8 : ℝ) ≤ θ) hs hres hσ hwn
  exact ⟨Ω', mΩ', Q, fun m ω => N m ω - blockGaussMean X μ θ (n - d) s w m, N,
    blockGaussVar X μ θ (n - d) s w, hQ,
    isGaussianWalk_sub_const hNm hNi hNlaw, hNm, fun m ω => by ring,
    fun i => (hvb i).1, fun i => (hvb i).2, hcmp⟩

lemma driftConstOf_mono {K E θ : ℝ} (h : K ≤ E) :
    driftConstOf K θ ≤ driftConstOf E θ := by
  rw [driftConstOf, driftConstOf]
  have h1 : Real.sqrt K ≤ Real.sqrt E := Real.sqrt_le_sqrt h
  have h2 : Real.exp (4 * K) ≤ Real.exp (4 * E) := Real.exp_le_exp.2 (by linarith)
  have hpos : (0 : ℝ) ≤ Real.exp 2 * Real.exp (-θ) := by positivity
  have hB : 4 * Real.exp (4 * K) * (Real.exp 2 * Real.exp (-θ))
      ≤ 4 * Real.exp (4 * E) * (Real.exp 2 * Real.exp (-θ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos
  linarith

lemma driftConstOf_antitone {K θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) :
    driftConstOf K θ₂ ≤ driftConstOf K θ₁ := by
  rw [driftConstOf, driftConstOf]
  have h1 : Real.exp (-(1 + θ₂)) ≤ Real.exp (-(1 + θ₁)) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-θ₂) ≤ Real.exp (-θ₁) := Real.exp_le_exp.2 (by linarith)
  have hA : 120 * Real.exp 2 * Real.exp (-(1 + θ₂))
      ≤ 120 * Real.exp 2 * Real.exp (-(1 + θ₁)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hB : 4 * Real.exp (4 * K) * (Real.exp 2 * Real.exp (-θ₂))
      ≤ 4 * Real.exp (4 * K) * (Real.exp 2 * Real.exp (-θ₁)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 2).le)
      (by positivity)
  linarith

noncomputable def blockSlopeOf (E θ : ℝ) : ℝ :=
  result2Slope (Real.exp (-(2 * E)) / 4) (9 / 2) + 2 + driftConstOf E θ

lemma blockSlopeOf_pos (E θ : ℝ) : 0 < blockSlopeOf E θ := by
  rw [blockSlopeOf]
  linarith [le_result2Slope (Real.exp (-(2 * E)) / 4) (9 / 2 : ℝ), driftConstOf_nonneg E θ]

lemma twenty_le_blockSlopeOf (E θ : ℝ) : (20 : ℝ) ≤ blockSlopeOf E θ := by
  rw [blockSlopeOf]
  linarith [le_result2Slope (Real.exp (-(2 * E)) / 4) (9 / 2 : ℝ), driftConstOf_nonneg E θ]

lemma blockSlope_pos (ϑ : ℝ) : 0 < blockSlope ϑ := by
  rw [blockSlope]
  have h20 := le_result2Slope (1 / 16 : ℝ) (9 / 2 : ℝ)
  have hd := driftConst_nonneg ϑ
  linarith

theorem exists_proposition5_steinhaus_of_le
    (E₀ a₀ Bs : ℝ) (hE₀ : 0 ≤ E₀) (ha₀ : 0 ≤ a₀) (hBs : 0 < Bs) :
    ∃ ϑ₀ : ℝ,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsSteinhausPrimeValues X μ →
      ∀ (ϑ σ η a : ℝ) (n : ℕ) (s : ℂ) (M M' hf : ℕ → ℝ),
      ϑ₀ ≤ ϑ → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
      |σ| * Real.log (blockScale ϑ (n + 1)) ≤ η →
      (∀ m, 0 ≤ M' m) → (∀ m, M' m ≤ a₀ + Bs * m) →
      (∀ j, 0 ≤ M j) →
      (∀ j, 1 ≤ j → j ≤ n → blockSlopeOf E₀ 125 * j ≤ M j ∧
        blockSlopeOf E₀ 125 * j + j + hf j ≤ M j) →
      (∀ j : ℕ, a < (j : ℝ) → j ≤ n →
        (3 + blockSlopeOf E₀ 125) * a + blockSlopeOf E₀ 125 * j + j
          + 20 * Real.log j ≤ M j) →
      (∀ m, m < n → M m + M (m + 1) + blockWindow m ≤ M' m) →
      max (max (max 1 (result2Threshold (Real.exp (-(2 * E₀)) / 4) (9 / 2)
            + 2 + driftConstOf E₀ 125)) (4 + 2 * driftConstOf E₀ 125))
        (max 1 (result1Threshold (Real.exp (-(2 * E₀)) / 4) (9 / 2))) ≤ a →
      4 ≤ n → 4 * Real.log n ^ 20 ≤ (n : ℝ) →
      4 * Real.log n ^ 8 ≤ (n : ℝ) * (Real.exp (-(2 * E₀)) / 4) →
      (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
      result1LowerConst (Real.exp (-(2 * E₀)) / 4) (9 / 2) / 2 / 4 * min 1 (a / Real.sqrt n)
          ≤ ((tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff ϑ n) s μ)
              (barrierEvent
                (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                  localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω)) n
                (fun j => -a - blockSlopeOf E₀ 125 * j)
                (fun j => a + j + hf j))).toReal
        ∧ ((tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff ϑ n) s μ)
              (barrierEvent
                (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                  localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω)) n
                (fun j => -a - blockSlopeOf E₀ 125 * j)
                (fun j => a + j + hf j))).toReal
            ≤ 2 * result1Const (Real.exp (-(2 * E₀)) / 4) (9 / 2)
                * (Real.sqrt 2 * (15 + blockSlopeOf E₀ 125
                    + 2 * driftConstOf E₀ 125 + 10 * Real.log 2))
              * min 1 (a / Real.sqrt n) := by
  obtain ⟨ϑ₁, hwalk⟩ := exists_isGaussianWalk_steinhaus_of_le E₀ a₀ Bs hE₀ ha₀ hBs
  refine ⟨max ϑ₁ (max 125 (Real.log (14 + 2 * E₀))), ?_⟩
  intro Ω _ X μ hX ϑ σ η a n s M M' hf hϑ hres hσ0 hη0 hηE hσtop hM'0 hM' hM0 hMcap hMup
    hMM ha hn4 hbig hbig2 hhf
  have hϑ₁' : ϑ₁ ≤ ϑ := le_trans (le_max_left _ _) hϑ
  have hϑ125 : (125 : ℝ) ≤ ϑ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hϑ
  have hϑlog : Real.log (14 + 2 * E₀) ≤ ϑ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hϑ
  have hϑE : (14 : ℝ) + 2 * E₀ ≤ Real.exp ϑ := by
    have hpos : (0 : ℝ) < 14 + 2 * E₀ := by linarith
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 hϑlog
  obtain ⟨Ω', mΩ', Q, G, N, v, hQ, hGw, hNm, hNG, hvlo, hvhi, hcmp⟩ :=
    hwalk Ω X μ hX ϑ σ η n s M' hϑ₁' hres hσ0 hη0 hηE hσtop hM'0 hM'
  have hσm := hsigma_of_top_of_le hσtop
  have hs : 0 < s.re :=
    re_pos_of_block_of_le hres (scale_cond_of_le hηE hϑE) (hσm 0 (Nat.zero_le n))
  have hP : IsProbabilityMeasure
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff ϑ n) s μ) :=
    hX.isProbabilityMeasure_tiltedMeasure (blockCutoff ϑ n) hs
  have hvlo' : ∀ i, Real.exp (-(2 * E₀)) / 4 ≤ (v i : ℝ) := by
    intro i
    have hE : Real.exp (-(2 * E₀)) ≤ Real.exp (-(2 * η)) := Real.exp_le_exp.2 (by linarith)
    linarith [hvlo i]
  have hC : ∀ j, j ≤ n → |(∑ m ∈ Finset.range j,
      blockGaussMean X μ ϑ n s (fun p => ((p : ℕ) : ℂ) ^ (-s)) m) - (j : ℝ)|
        ≤ driftConstOf E₀ 125 := by
    intro j hj
    refine le_trans (abs_sum_blockGaussMean_sub_le_of_le hX (by linarith : (5 : ℝ) ≤ ϑ)
      (by omega) hres hσ0 hη0 (by linarith) hσtop) ?_
    exact le_trans (driftConstOf_mono hηE) (driftConstOf_antitone hϑ125)
  have hcmp' : IsWindowComparison
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff ϑ n) s μ) Q
      (fun m ω => ∑ p ∈ primeBlockSub ϑ (m + ⌊a⌋₊),
        localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω))
      (fun m => N (m + ⌊a⌋₊)) (fun m => blockWindow (m + ⌊a⌋₊))
      (fun m => M' (m + ⌊a⌋₊)) (n - ⌊a⌋₊) (1 / 2) := by
    by_cases hk : ⌊a⌋₊ ≤ n
    · exact hcmp ⌊a⌋₊ hk
    · rw [show n - ⌊a⌋₊ = 0 from by omega]
      exact isWindowComparison_zero _ _ _ _ (by norm_num)
  constructor
  · refine proposition5_lower (B := blockSlopeOf E₀ 125)
      hGw (by positivity) hvlo' hvhi
      (driftConstOf_nonneg _ _) (by rw [blockSlopeOf]) _ hP _ N
      blockWindow M M' n (1 / 2) a hf
      (fun m => measurable_blockLocalLog hX ϑ (fun p => ((p : ℕ) : ℂ) ^ (-s)) m) hNm hNG
      hC (fun m => blockWindow_pos m)
      (fun j _ => sum_inv_sq_range_le_two j) hM0 ?_ hMM (by norm_num) le_rfl
      (hcmp 0 (Nat.zero_le n)) (le_trans (le_max_left _ _) ha) (by omega) hbig hbig2 hhf
    intro j hj1 hjn
    have hb := hMcap j hj1 hjn
    rw [blockSlopeOf] at hb
    exact hb
  · exact proposition5_upper hGw (by positivity) hvlo' hvhi (driftConstOf_nonneg _ _)
      (blockSlopeOf_pos _ _)
      _ hP _ N blockWindow M M' n (1 / 2) a hf
      (fun m => measurable_blockLocalLog hX ϑ (fun p => ((p : ℕ) : ℂ) ^ (-s)) m) hNm hNG
      hC (fun m => blockWindow_pos m)
      (fun j _ => sum_inv_sq_range_le_two j) hM0 hMup hMM (by norm_num) le_rfl hcmp'
      (le_trans (le_max_right _ _) ha) hn4 hbig hbig2 hhf

noncomputable def blockOffsetThreshold : ℝ :=
  max 125 (2 * Real.log (80 * (4 * blockSlope 125 + 62)) - 1)

lemma le_blockOffsetThreshold : (125 : ℝ) ≤ blockOffsetThreshold := le_max_left _ _

lemma envelope_of_le {ϑ a : ℝ} {m : ℕ} (hϑ : blockOffsetThreshold ≤ ϑ) (ha : 1 ≤ a) :
    2 * (3 + blockSlope 125) * min a ((m : ℝ) + 1) + blockSlope 125 * (2 * (m : ℝ) + 1)
        + (2 * (m : ℝ) + 1) + 40 * Real.log ((m : ℝ) + 1) + 14
      ≤ 1 / 40 * Real.sqrt (Real.log (blockScale ϑ (m + 1))) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hB0 : (0 : ℝ) < blockSlope 125 := blockSlope_pos 125
  
  have hsq : Real.sqrt (Real.log (blockScale ϑ (m + 1)))
      = Real.exp ((((m : ℝ) + 1) + ϑ) / 2) := by
    rw [log_blockScale, ← Real.exp_half]
    congr 2
    push_cast
    ring
  
  have hkey : 80 * (4 * blockSlope 125 + 62) ≤ Real.exp ((1 + ϑ) / 2) := by
    have hpos : (0 : ℝ) < 80 * (4 * blockSlope 125 + 62) := by linarith
    have hlog : Real.log (80 * (4 * blockSlope 125 + 62)) ≤ (1 + ϑ) / 2 := by
      have := le_trans (le_max_right (125 : ℝ) _) hϑ
      linarith
    calc 80 * (4 * blockSlope 125 + 62)
        = Real.exp (Real.log (80 * (4 * blockSlope 125 + 62))) := (Real.exp_log hpos).symm
      _ ≤ Real.exp ((1 + ϑ) / 2) := Real.exp_le_exp.2 hlog
  
  have hexpm : ((m : ℝ) + 1) / 2 ≤ Real.exp ((m : ℝ) / 2) := by
    linarith [Real.add_one_le_exp ((m : ℝ) / 2)]
  have hsplit : Real.exp ((((m : ℝ) + 1) + ϑ) / 2)
      = Real.exp ((1 + ϑ) / 2) * Real.exp ((m : ℝ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  
  have hlogm : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by linarith)]
  have hmin : min a ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := min_le_right _ _
  have hmin0 : (0 : ℝ) ≤ min a ((m : ℝ) + 1) := le_min (by linarith) (by linarith)
  have hlhs : 2 * (3 + blockSlope 125) * min a ((m : ℝ) + 1) + blockSlope 125 * (2 * (m : ℝ) + 1)
      + (2 * (m : ℝ) + 1) + 40 * Real.log ((m : ℝ) + 1) + 14
        ≤ (4 * blockSlope 125 + 62) * ((m : ℝ) + 1) := by
    nlinarith [hmin, hmin0, hlogm, hm0, hB0]
  
  have hrhs : (4 * blockSlope 125 + 62) * ((m : ℝ) + 1)
      ≤ 1 / 40 * Real.exp ((((m : ℝ) + 1) + ϑ) / 2) := by
    rw [hsplit]
    have hstep : 80 * (4 * blockSlope 125 + 62) * (((m : ℝ) + 1) / 2)
        ≤ Real.exp ((1 + ϑ) / 2) * Real.exp ((m : ℝ) / 2) := by
      refine mul_le_mul hkey hexpm (by linarith) (le_trans (by linarith) hkey)
    linarith
  rw [hsq]
  linarith

lemma exists_blockSizeThreshold :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      4 ≤ n ∧ 4 * Real.log n ^ 20 ≤ (n : ℝ) ∧ 4 * Real.log n ^ 8 ≤ (n : ℝ) * (1 / 16) := by
  have h20 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x ^ 20‖ ≤ 1 / 4 * ‖id x‖ :=
    Real.isLittleO_pow_log_id_atTop.def (by norm_num)
  have h8 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x ^ 8‖ ≤ 1 / 64 * ‖id x‖ :=
    Real.isLittleO_pow_log_id_atTop.def (by norm_num)
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hbase : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ n := Filter.eventually_atTop.2 ⟨4, fun _ hn => hn⟩
  obtain ⟨n₀, hn₀⟩ :=
    Filter.eventually_atTop.1 ((hcast.eventually h20).and ((hcast.eventually h8).and hbase))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h4⟩ := hn₀ n hn
  have hx : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hlog : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (pow_nonneg hlog 20),
    abs_of_nonneg hx] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (pow_nonneg hlog 8),
    abs_of_nonneg hx] at h2
  exact ⟨h4, by linarith, by linarith⟩

theorem exists_proposition5_steinhaus_of_top (a₀ Bs : ℝ) (ha₀ : 0 ≤ a₀) (hBs : 0 < Bs) :
    ∃ ϑ₀ : ℝ,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsSteinhausPrimeValues X μ →
      ∀ (ϑ σ η a : ℝ) (d n : ℕ) (s : ℂ) (M M' hf : ℕ → ℝ),
      ϑ₀ ≤ ϑ → 2 * d ≤ n → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ Real.exp d →
      |σ| * Real.log (blockScale ϑ (n + 1)) ≤ η →
      (∀ m, 0 ≤ M' m) → (∀ m, M' m ≤ a₀ + Bs * m) →
      (∀ j, 0 ≤ M j) →
      (∀ j, 1 ≤ j → j ≤ n - d → blockSlope 125 * j ≤ M j ∧
        blockSlope 125 * j + j + hf j ≤ M j) →
      (∀ j : ℕ, a < (j : ℝ) → j ≤ n - d →
        (3 + blockSlope 125) * a + blockSlope 125 * j + j + 20 * Real.log j ≤ M j) →
      (∀ m, m < n - d → M m + M (m + 1) + blockWindow m ≤ M' m) →
      max (max (max 1 (result2Threshold (1 / 16) (9 / 2) + 2 + driftConst ϑ))
        (4 + 2 * driftConst ϑ)) (max 1 (result1Threshold (1 / 16) (9 / 2))) ≤ a →
      4 ≤ n - d → 4 * Real.log ((n - d : ℕ) : ℝ) ^ 20 ≤ ((n - d : ℕ) : ℝ) →
      4 * Real.log ((n - d : ℕ) : ℝ) ^ 8 ≤ ((n - d : ℕ) : ℝ) * (1 / 16) →
      (∀ j, 1 ≤ j → j ≤ n - d → |hf j| ≤ 10 * Real.log j) →
      result1LowerConst (1 / 16) (9 / 2) / 2 / 4 * min 1 (a / Real.sqrt ((n - d : ℕ) : ℝ))
          ≤ ((tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff ϑ n) s μ)
              (barrierEvent
                (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                  localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω)) (n - d)
                (fun j => -a - blockSlope 125 * j)
                (fun j => a + j + hf j))).toReal
        ∧ ((tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff ϑ n) s μ)
              (barrierEvent
                (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                  localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω)) (n - d)
                (fun j => -a - blockSlope 125 * j)
                (fun j => a + j + hf j))).toReal
            ≤ 2 * result1Const (1 / 16) (9 / 2)
                * (Real.sqrt 2 * (15 + blockSlope 125 + 2 * driftConst ϑ + 10 * Real.log 2))
              * min 1 (a / Real.sqrt ((n - d : ℕ) : ℝ)) := by
  obtain ⟨ϑ₁, H⟩ := exists_isGaussianWalk_steinhaus_of_top a₀ Bs ha₀ hBs
  refine ⟨max ϑ₁ 125, ?_⟩
  intro Ω _ X μ hΧ ϑ σ η a d n s M M' hf hϑ hrn hres hσ0 hη0 hηE hσtop hM'0 hM' hM0
    hMcap hMup hMM ha hn4 hbig hbig2 hhf
  have hϑ₁ : ϑ₁ ≤ ϑ := le_trans (le_max_left _ _) hϑ
  have hϑ125 : (125 : ℝ) ≤ ϑ := le_trans (le_max_right _ _) hϑ
  obtain ⟨Ω', mΩ', Q, G, N, v, hQ, hGw, hNm, hNG, hvlo, hvhi, hcmp⟩ :=
    H Ω X μ hΧ ϑ σ η d n s M' hϑ₁ hrn hres hσ0 hη0 hηE hσtop hM'0 hM'
  set w : Nat.Primes → ℂ := fun p => ((p : ℕ) : ℂ) ^ (-s) with hwdef
  
  have hσ1 : |σ| * Real.log (blockScale ϑ (n - d + 1)) ≤ 1 :=
    sigma_le_one_of_drop le_rfl (by omega) (le_trans hσtop hηE)
  have hσm := hsigma_of_top hσ1
  have hm3 : (3 : ℝ) ≤ ((0 : ℕ) : ℝ) + ϑ := by push_cast; linarith
  have hs : 0 < s.re := re_pos_of_block hm3 hres (hσm 0 (Nat.zero_le _))
  have hP : IsProbabilityMeasure
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff ϑ n) s μ) :=
    hΧ.isProbabilityMeasure_tiltedMeasure (blockCutoff ϑ n) hs
  have hC : ∀ j, j ≤ n - d → |(∑ m ∈ Finset.range j,
      blockGaussMean X μ ϑ (n - d) s w m) - (j : ℝ)| ≤ driftConst ϑ := fun j hj =>
    abs_sum_blockGaussMean_sub_le hΧ (by linarith : (5 : ℝ) ≤ ϑ) (by omega) hres hσ1
  have hcmp' : IsWindowComparison
      (tiltedMeasure (fun ω => compMultExtension fun p => X p ω) (blockCutoff ϑ n) s μ) Q
      (fun m ω => ∑ p ∈ primeBlockSub ϑ (m + ⌊a⌋₊),
        localLog (((p : ℕ) : ℂ) ^ (-s)) (X (p : ℕ) ω))
      (fun m => N (m + ⌊a⌋₊)) (fun m => blockWindow (m + ⌊a⌋₊))
      (fun m => M' (m + ⌊a⌋₊)) (n - d - ⌊a⌋₊) (1 / 2) := by
    by_cases hk : ⌊a⌋₊ ≤ n - d
    · exact hcmp ⌊a⌋₊ hk
    · rw [show n - d - ⌊a⌋₊ = 0 from by omega]
      exact isWindowComparison_zero _ _ _ _ (by norm_num)
  constructor
  · exact proposition5_lower (B := blockSlope 125) hGw (by norm_num) hvlo hvhi
      (driftConst_nonneg ϑ) (by rw [blockSlope]; linarith [driftConst_antitone hϑ125])
      _ hP _ N blockWindow M M' (n - d) (1 / 2) a hf
      (fun m => measurable_blockLocalLog hΧ ϑ w m) hNm hNG
      hC (fun m => blockWindow_pos m)
      (fun j _ => sum_inv_sq_range_le_two j) hM0
      (fun j hj1 hjn => by
        have hb := hMcap j hj1 hjn
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hsl : result2Slope (1 / 16 : ℝ) (9 / 2 : ℝ) + 2 + driftConst ϑ
            ≤ blockSlope 125 := by
          rw [blockSlope]; linarith [driftConst_antitone hϑ125]
        have hmul := mul_le_mul_of_nonneg_right hsl hj
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      hMM (by norm_num) le_rfl
      (hcmp 0 (Nat.zero_le _)) (le_trans (le_max_left _ _) ha) (by omega) hbig hbig2 hhf
  · exact proposition5_upper hGw (by norm_num) hvlo hvhi (driftConst_nonneg ϑ)
      (blockSlope_pos 125)
      _ hP _ N blockWindow M M' (n - d) (1 / 2) a hf
      (fun m => measurable_blockLocalLog hΧ ϑ w m) hNm hNG
      hC (fun m => blockWindow_pos m)
      (fun j _ => sum_inv_sq_range_le_two j) hM0 hMup hMM (by norm_num) le_rfl hcmp'
      (le_trans (le_max_right _ _) ha) hn4 hbig hbig2 hhf

lemma exists_blockSizeThreshold_of_pos {v : ℝ} (hv : 0 < v) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      4 ≤ n ∧ 4 * Real.log n ^ 20 ≤ (n : ℝ) ∧ 4 * Real.log n ^ 8 ≤ (n : ℝ) * v := by
  have h20 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x ^ 20‖ ≤ 1 / 4 * ‖id x‖ :=
    Real.isLittleO_pow_log_id_atTop.def (by norm_num)
  have h8 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x ^ 8‖ ≤ v / 4 * ‖id x‖ :=
    Real.isLittleO_pow_log_id_atTop.def (by positivity)
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hbase : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ n := Filter.eventually_atTop.2 ⟨4, fun _ hn => hn⟩
  obtain ⟨n₀, hn₀⟩ :=
    Filter.eventually_atTop.1 ((hcast.eventually h20).and ((hcast.eventually h8).and hbase))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h4⟩ := hn₀ n hn
  have hx : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hlog : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (pow_nonneg hlog 20),
    abs_of_nonneg hx] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (pow_nonneg hlog 8),
    abs_of_nonneg hx] at h2
  exact ⟨h4, by linarith, by linarith⟩

theorem exists_const_proposition5_steinhaus_of_le (E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ) (a₀ α A : ℝ), 0 < α ∧ 0 < A ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (ϑ σ η a : ℝ) (n : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ η →
          a₀ ≤ a → n₀ ≤ n →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt n)
                ≤ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω)
                      (blockCutoff ϑ n) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) n
                      (fun j => -a - blockSlopeOf E₀ 125 * j)
                      (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω)
                      (blockCutoff ϑ n) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) n
                      (fun j => -a - blockSlopeOf E₀ 125 * j)
                      (fun j => a + j + hf j))).toReal
                  ≤ A * min 1 (a / Real.sqrt n) := by
  have hB0 : (0 : ℝ) < blockSlopeOf E₀ 125 := blockSlopeOf_pos E₀ 125
  have hv0 : (0 : ℝ) < Real.exp (-(2 * E₀)) / 4 := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_blockSizeThreshold_of_pos hv0
  obtain ⟨ϑ₀, H⟩ := exists_proposition5_steinhaus_of_le E₀ (25 + 2 * blockSlopeOf E₀ 125)
    (48 + 4 * blockSlopeOf E₀ 125) hE₀ (by linarith) (by linarith)
  have hRC1 : (1 : ℝ) ≤ result1Const (Real.exp (-(2 * E₀)) / 4) (9 / 2) :=
    one_le_result1Const _ _
  have h2s : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hdc0 : (0 : ℝ) ≤ driftConstOf E₀ 125 := driftConstOf_nonneg E₀ 125
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨ϑ₀, n₀,
    max (max (max 1 (result2Threshold (Real.exp (-(2 * E₀)) / 4) (9 / 2)
        + 2 + driftConstOf E₀ 125)) (4 + 2 * driftConstOf E₀ 125))
      (max 1 (result1Threshold (Real.exp (-(2 * E₀)) / 4) (9 / 2))),
    result1LowerConst (Real.exp (-(2 * E₀)) / 4) (9 / 2) / 2 / 4,
    2 * result1Const (Real.exp (-(2 * E₀)) / 4) (9 / 2)
      * (Real.sqrt 2 * (15 + blockSlopeOf E₀ 125
          + 2 * driftConstOf E₀ 125 + 10 * Real.log 2)),
    ?_, ?_, ?_⟩
  · have hlc : (0 : ℝ) < result1LowerConst (Real.exp (-(2 * E₀)) / 4) (9 / 2) :=
      result1LowerConst_pos hv0 (by norm_num)
    linarith
  · have hp1 : (0 : ℝ) < 2 * result1Const (Real.exp (-(2 * E₀)) / 4) (9 / 2) := by linarith
    have hin : (0 : ℝ) < 15 + blockSlopeOf E₀ 125
        + 2 * driftConstOf E₀ 125 + 10 * Real.log 2 := by linarith
    exact mul_pos hp1 (by nlinarith [h2s, hin])
  intro Ω' _ Y ν hY ϑ σ η a n s hf hϑ hres hσ0 hη0 hηE hσtop ha hn hhf
  obtain ⟨hn4, hbig, hbig2⟩ := hn₀ n hn
  set B := blockSlopeOf E₀ 125 with hBdef
  set M : ℕ → ℝ := fun j =>
    (3 + B) * min a (j : ℝ) + B * (j : ℝ) + (j : ℝ) + 20 * Real.log (j : ℝ) with hMdef
  set M' : ℕ → ℝ := fun m => M m + M (m + 1) + blockWindow m with hM'def
  have ha1 : (1 : ℝ) ≤ a :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) ha
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hlogn : ∀ j : ℕ, (0 : ℝ) ≤ Real.log (j : ℝ) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hj)
  have hlogle : ∀ j : ℕ, Real.log (j : ℝ) ≤ (j : ℝ) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      linarith [Real.log_le_sub_one_of_pos hj0]
  have hM0 : ∀ j, 0 ≤ M j := by
    intro j
    have hmin : (0 : ℝ) ≤ min a (j : ℝ) := le_min ha0 (Nat.cast_nonneg j)
    simp only [hMdef]
    nlinarith [hlogn j, Nat.cast_nonneg (α := ℝ) j, hB0, ha0, hmin]
  
  have hMlin : ∀ j : ℕ, M j ≤ (24 + 2 * B) * (j : ℝ) := by
    intro j
    have hmin : min a (j : ℝ) ≤ (j : ℝ) := min_le_right _ _
    have hmul : (3 + B) * min a (j : ℝ) ≤ (3 + B) * (j : ℝ) :=
      mul_le_mul_of_nonneg_left hmin (by linarith)
    simp only [hMdef]
    linarith [hlogle j]
  have hM'0 : ∀ m, 0 ≤ M' m := by
    intro m
    simp only [hM'def]
    linarith [hM0 m, hM0 (m + 1), (blockWindow_pos m).le]
  have hM'lin : ∀ m : ℕ, M' m
      ≤ 25 + 2 * blockSlopeOf E₀ 125 + (48 + 4 * blockSlopeOf E₀ 125) * (m : ℝ) := by
    intro m
    have hW : blockWindow m ≤ 1 := by
      rw [blockWindow, div_le_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h1 := hMlin m
    have h2 := hMlin (m + 1)
    rw [hcast] at h2
    simp only [hM'def, hBdef] at *
    linarith
  have hMcap : ∀ j, 1 ≤ j → j ≤ n → B * j ≤ M j ∧ B * j + j + hf j ≤ M j := by
    intro j hj1 hjn
    have habs := abs_le.1 (hhf j hj1 hjn)
    have hmin : (0 : ℝ) ≤ min a (j : ℝ) := le_min ha0 (Nat.cast_nonneg j)
    simp only [hMdef]
    exact ⟨by nlinarith [hlogn j, ha0, hB0, hmin],
      by nlinarith [habs.2, hlogn j, ha0, hB0, hmin]⟩
  have hMup : ∀ j : ℕ, a < (j : ℝ) → j ≤ n →
      (3 + B) * a + B * j + j + 20 * Real.log j ≤ M j := by
    intro j hj _
    have hmin : min a (j : ℝ) = a := min_eq_left hj.le
    simp only [hMdef, hmin]
    exact le_rfl
  have hMM : ∀ m, m < n → M m + M (m + 1) + blockWindow m ≤ M' m := by
    intro m _
    simp only [hM'def]
    exact le_rfl
  exact H Ω' Y ν hY ϑ σ η a n s M M' hf hϑ hres hσ0 hη0 hηE hσtop hM'0 hM'lin hM0
    hMcap hMup hMM ha hn4 hbig hbig2 hhf

noncomputable def prop5TopLevel : ℝ :=
  max (max (max 1 (result2Threshold (1 / 16 : ℝ) (9 / 2 : ℝ) + 2 + driftConst 125))
    (4 + 2 * driftConst 125)) (max 1 (result1Threshold (1 / 16 : ℝ) (9 / 2 : ℝ)))

noncomputable def prop5TopLower : ℝ := result1LowerConst (1 / 16 : ℝ) (9 / 2 : ℝ) / 2 / 4

noncomputable def prop5TopUpper : ℝ :=
  2 * result1Const (1 / 16 : ℝ) (9 / 2 : ℝ)
    * (Real.sqrt 2 * (15 + blockSlope 125 + 2 * driftConst 125 + 10 * Real.log 2))

theorem exists_const_proposition5_steinhaus_of_level :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ), 0 < prop5TopLower ∧ 0 < prop5TopUpper ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (ϑ σ η a : ℝ) (d n : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ Real.exp d →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ η →
          prop5TopLevel ≤ a → 2 * d ≤ n → n₀ ≤ n - d →
          (∀ j, 1 ≤ j → j ≤ n - d → |hf j| ≤ 10 * Real.log j) →
            prop5TopLower * min 1 (a / Real.sqrt ((n - d : ℕ) : ℝ))
                ≤ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω)
                      (blockCutoff ϑ n) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) (n - d)
                      (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω)
                      (blockCutoff ϑ n) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) (n - d)
                      (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
                  ≤ prop5TopUpper * min 1 (a / Real.sqrt ((n - d : ℕ) : ℝ)) := by
  have hB0 : (0 : ℝ) < blockSlope 125 := blockSlope_pos 125
  obtain ⟨n₀, hn₀⟩ := exists_blockSizeThreshold
  obtain ⟨ϑ₀, H⟩ := exists_proposition5_steinhaus_of_top
    (25 + 2 * blockSlope 125) (48 + 4 * blockSlope 125) (by linarith) (by linarith)
  have hRC1 : (1 : ℝ) ≤ result1Const (1 / 16 : ℝ) (9 / 2 : ℝ) := one_le_result1Const _ _
  have h2s : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hdc0 : (0 : ℝ) ≤ driftConst 125 := driftConst_nonneg 125
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [prop5TopLevel, prop5TopLower, prop5TopUpper]
  refine ⟨max ϑ₀ 125, n₀, ?_, ?_, ?_⟩
  · have hlc : (0 : ℝ) < result1LowerConst (1 / 16 : ℝ) (9 / 2 : ℝ) :=
      result1LowerConst_pos (by norm_num) (by norm_num)
    linarith
  · have hp1 : (0 : ℝ) < 2 * result1Const (1 / 16 : ℝ) (9 / 2 : ℝ) := by linarith
    have hin : (0 : ℝ) < 15 + blockSlope 125 + 2 * driftConst 125 + 10 * Real.log 2 := by
      linarith
    exact mul_pos hp1 (by nlinarith [h2s, hin])
  intro Ω' _ Y ν hY ϑ σ η a d n s hf hϑ hres hσ0 hη0 hηE hσtop ha hdn hn hhf
  have hϑ₀ : ϑ₀ ≤ ϑ := le_trans (le_max_left _ _) hϑ
  have hϑ125 : (125 : ℝ) ≤ ϑ := le_trans (le_max_right _ _) hϑ
  have hd := driftConst_antitone hϑ125
  obtain ⟨hn4, hbig, hbig2⟩ := hn₀ (n - d) hn
  set B := blockSlope 125 with hBdef
  set M : ℕ → ℝ := fun j =>
    (3 + B) * min a (j : ℝ) + B * (j : ℝ) + (j : ℝ) + 20 * Real.log (j : ℝ) with hMdef
  set M' : ℕ → ℝ := fun m => M m + M (m + 1) + blockWindow m with hM'def
  have ha1 : (1 : ℝ) ≤ a :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) ha
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hlogn : ∀ j : ℕ, (0 : ℝ) ≤ Real.log (j : ℝ) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hj)
  have hlogle : ∀ j : ℕ, Real.log (j : ℝ) ≤ (j : ℝ) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      linarith [Real.log_le_sub_one_of_pos hj0]
  have hM0 : ∀ j, 0 ≤ M j := by
    intro j
    have hmin : (0 : ℝ) ≤ min a (j : ℝ) := le_min ha0 (Nat.cast_nonneg j)
    simp only [hMdef]
    nlinarith [hlogn j, Nat.cast_nonneg (α := ℝ) j, hB0, ha0, hmin]
  have hMlin : ∀ j : ℕ, M j ≤ (24 + 2 * B) * (j : ℝ) := by
    intro j
    have hmin : min a (j : ℝ) ≤ (j : ℝ) := min_le_right _ _
    have hmul : (3 + B) * min a (j : ℝ) ≤ (3 + B) * (j : ℝ) :=
      mul_le_mul_of_nonneg_left hmin (by linarith)
    simp only [hMdef]
    linarith [hlogle j]
  have hM'0 : ∀ m, 0 ≤ M' m := by
    intro m
    simp only [hM'def]
    linarith [hM0 m, hM0 (m + 1), (blockWindow_pos m).le]
  have hM'lin : ∀ m : ℕ, M' m
      ≤ 25 + 2 * blockSlope 125 + (48 + 4 * blockSlope 125) * (m : ℝ) := by
    intro m
    have hW : blockWindow m ≤ 1 := by
      rw [blockWindow, div_le_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h1 := hMlin m
    have h2 := hMlin (m + 1)
    rw [hcast] at h2
    simp only [hM'def, hBdef] at *
    linarith
  have hMcap : ∀ j, 1 ≤ j → j ≤ n - d → B * j ≤ M j ∧ B * j + j + hf j ≤ M j := by
    intro j hj1 hjn
    have habs := abs_le.1 (hhf j hj1 hjn)
    have hmin : (0 : ℝ) ≤ min a (j : ℝ) := le_min ha0 (Nat.cast_nonneg j)
    simp only [hMdef]
    exact ⟨by nlinarith [hlogn j, ha0, hB0, hmin],
      by nlinarith [habs.2, hlogn j, ha0, hB0, hmin]⟩
  have hMup : ∀ j : ℕ, a < (j : ℝ) → j ≤ n - d →
      (3 + B) * a + B * j + j + 20 * Real.log j ≤ M j := by
    intro j hj _
    have hmin : min a (j : ℝ) = a := min_eq_left hj.le
    simp only [hMdef, hmin]
    exact le_rfl
  have hMM : ∀ m, m < n - d → M m + M (m + 1) + blockWindow m ≤ M' m := by
    intro m _
    simp only [hM'def]
    exact le_rfl
  
  have hX : result2Threshold (1 / 16 : ℝ) (9 / 2 : ℝ) + 2 + driftConst 125 ≤ a :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) ha
  have hY4 : 4 + 2 * driftConst 125 ≤ a :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have hZ : max 1 (result1Threshold (1 / 16 : ℝ) (9 / 2 : ℝ)) ≤ a :=
    le_trans (le_max_right _ _) ha
  have haa : max (max (max 1 (result2Threshold (1 / 16 : ℝ) (9 / 2 : ℝ) + 2 + driftConst ϑ))
      (4 + 2 * driftConst ϑ)) (max 1 (result1Threshold (1 / 16 : ℝ) (9 / 2 : ℝ))) ≤ a :=
    max_le (max_le (max_le ha1 (by linarith)) (by linarith)) hZ
  obtain ⟨hlow, hup⟩ := H Ω' Y ν hY ϑ σ η a d n s M M' hf hϑ₀ hdn hres hσ0 hη0 hηE hσtop
    hM'0 hM'lin hM0 hMcap hMup hMM haa hn4 hbig hbig2 hhf
  refine ⟨hlow, le_trans hup ?_⟩
  have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt ((n - d : ℕ) : ℝ)) :=
    le_min zero_le_one (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ hmin0
  have hstep : 15 + B + 2 * driftConst ϑ + 10 * Real.log 2
      ≤ 15 + B + 2 * driftConst 125 + 10 * Real.log 2 := by linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by linarith)) (by linarith)

theorem exists_const_proposition5_steinhaus_of_top :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ) (a₀ α A : ℝ), 0 < α ∧ 0 < A ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (ϑ σ η a : ℝ) (d n : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ Real.exp d →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ η →
          a₀ ≤ a → 2 * d ≤ n → n₀ ≤ n - d →
          (∀ j, 1 ≤ j → j ≤ n - d → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt ((n - d : ℕ) : ℝ))
                ≤ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω)
                      (blockCutoff ϑ n) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) (n - d)
                      (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω)
                      (blockCutoff ϑ n) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) (n - d)
                      (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
                  ≤ A * min 1 (a / Real.sqrt ((n - d : ℕ) : ℝ)) := by
  obtain ⟨ϑ₀, n₀, hα, hA, H⟩ := exists_const_proposition5_steinhaus_of_level
  exact ⟨ϑ₀, n₀, prop5TopLevel, prop5TopLower, prop5TopUpper, hα, hA, H⟩

end RMF
end HarperUnit94

/- Source: RMF.Probability.BlockShift -/
section HarperUnit95
open MeasureTheory
open scoped ENNReal NNReal

namespace RMF

lemma blockScale_add (θ : ℝ) (j r : ℕ) : blockScale θ (j + r) = blockScale (θ + r) j := by
  unfold blockScale
  congr 2
  push_cast
  ring

lemma primeBlockSub_add (θ : ℝ) (j r : ℕ) :
    primeBlockSub θ (j + r) = primeBlockSub (θ + r) j := by
  unfold primeBlockSub
  rw [show j + r + 1 = j + 1 + r from by omega, blockScale_add]

lemma blockCutoff_add {θ : ℝ} {n r : ℕ} (hrn : r ≤ n) :
    blockCutoff (θ + r) (n - r) = blockCutoff θ n := by
  unfold blockCutoff
  rw [← blockScale_add, show n - r + 1 + r = n + 1 from by omega]

noncomputable def shiftedHeight (a c : ℝ) (hf : ℕ → ℝ) (r : ℕ) : ℝ :=
  2 * a + (c + 1) * r + |hf r| + 10 * Real.log (1 + r)

lemma freeStart_subset_barrierEvent {Ω : Type*} {X : ℕ → Ω → ℝ} {n r : ℕ} {a c : ℝ}
    {hf : ℕ → ℝ} (hrn : r ≤ n)
    (hhf : ∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) :
    {ω | ∀ j, r ≤ j → j ≤ n →
        walk X j ω ∈ Set.Icc (-a - c * (j : ℝ)) (a + (j : ℝ) + hf j)}
      ⊆ barrierEvent (fun m => X (m + r)) (n - r)
          (fun m => -shiftedHeight a c hf r - c * (m : ℝ))
          (fun m => shiftedHeight a c hf r + (m : ℝ) + 10 * Real.log m) := by
  intro ω hω m hm1 hmn
  have hr := hω r le_rfl hrn
  have hmr := hω (m + r) (Nat.le_add_left r m) (by omega)
  have hm0 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlog1r : (0 : ℝ) ≤ Real.log (1 + (r : ℝ)) := Real.log_nonneg (by linarith)
  
  have hsplit : Real.log ((m : ℝ) + (r : ℝ)) ≤ Real.log m + Real.log (1 + (r : ℝ)) := by
    have hprod : (m : ℝ) + (r : ℝ) ≤ (m : ℝ) * (1 + (r : ℝ)) := by nlinarith
    calc Real.log ((m : ℝ) + (r : ℝ)) ≤ Real.log ((m : ℝ) * (1 + (r : ℝ))) :=
          Real.log_le_log (by linarith) hprod
      _ = Real.log m + Real.log (1 + (r : ℝ)) := Real.log_mul (by linarith) (by linarith)
  have hhfmr : hf (m + r) ≤ 10 * Real.log m + 10 * Real.log (1 + (r : ℝ)) := by
    have h := hhf (m + r) (by omega) (by omega)
    have hc : Real.log (((m + r : ℕ) : ℝ)) ≤ Real.log m + Real.log (1 + (r : ℝ)) := by
      push_cast
      exact hsplit
    calc hf (m + r) ≤ |hf (m + r)| := le_abs_self _
      _ ≤ 10 * Real.log (((m + r : ℕ) : ℝ)) := h
      _ ≤ 10 * (Real.log m + Real.log (1 + (r : ℝ))) := by linarith
      _ = 10 * Real.log m + 10 * Real.log (1 + (r : ℝ)) := by ring
  have hhfr : hf r ≤ |hf r| := le_abs_self _
  have habs : (0 : ℝ) ≤ |hf r| := abs_nonneg _
  have hshift : walk (fun i => X (i + r)) m ω = walk X (m + r) ω - walk X r ω := by
    rw [walk_shift X r m, Nat.add_comm r m]
  rw [Set.mem_Icc] at hr hmr ⊢
  rw [hshift, shiftedHeight]
  push_cast at hr hmr ⊢
  exact ⟨by linarith [hr.2, hmr.1], by linarith [hr.1, hmr.2]⟩

lemma shiftedHeight_le {a c : ℝ} {hf : ℕ → ℝ} {r : ℕ} (ha : 1 ≤ a) (hc : 0 ≤ c)
    (hr1 : 1 ≤ r) (hr : (r : ℝ) ≤ a / 4 + 1) (hhf : |hf r| ≤ 10 * Real.log r) :
    shiftedHeight a c hf r ≤ (29 + 2 * c) * a := by
  have hr0 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (r : ℝ) by linarith)
    linarith
  have hlog1r : Real.log (1 + (r : ℝ)) ≤ (r : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (r : ℝ) by linarith)
    linarith
  have hr5 : (r : ℝ) ≤ 5 * a / 4 := by linarith
  have hca : (0 : ℝ) ≤ c * a := mul_nonneg hc (by linarith)
  have hkey : (c + 21) * (r : ℝ) ≤ (c + 21) * (5 * a / 4) :=
    mul_le_mul_of_nonneg_left hr5 (by linarith)
  rw [shiftedHeight]
  linarith

lemma min_one_le_mul_min_one {K u v : ℝ} (hK : 1 ≤ K) (huv : u ≤ K * v) :
    min 1 u ≤ K * min 1 v := by
  rcases le_or_gt 1 v with h | h
  · rw [min_eq_left h]
    linarith [min_le_left (1 : ℝ) u]
  · rw [min_eq_right h.le]
    exact le_trans (min_le_right _ _) huv

theorem exists_const_freeStart_barrier_le_of_le (E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ) (a₀ C : ℝ), 0 < C ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (ϑ σ η a : ℝ) (n r : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ η →
          a₀ ≤ a → 1 ≤ a → n₀ ≤ n - r → 1 ≤ r → r ≤ n → (r : ℝ) ≤ a / 4 + 1 →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω) (blockCutoff ϑ n) s ν)
                {ω | ∀ j, r ≤ j → j ≤ n →
                  walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                    localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlopeOf E₀ 125 * (j : ℝ))
                        (a + (j : ℝ) + hf j)}).toReal
              ≤ C * min 1 (a / Real.sqrt ((n : ℝ) - r)) := by
  obtain ⟨ϑ₀, n₀, a₀, α, A, hα, hA, H⟩ := exists_const_proposition5_steinhaus_of_le E₀ hE₀
  have hc : (0 : ℝ) ≤ blockSlopeOf E₀ 125 := (blockSlopeOf_pos E₀ 125).le
  refine ⟨ϑ₀, n₀, a₀, A * (29 + 2 * blockSlopeOf E₀ 125), by positivity, ?_⟩
  intro Ω' _ Y ν hY ϑ σ η a n r s hf hϑ hres hσ0 hη0 hηE hσ ha₀ ha1 hn₀ hr1 hrn
    hra hhf
  have hspos : 0 < s.re := by rw [hres]; linarith
  haveI := hY.isProbabilityMeasure_tiltedMeasure (blockCutoff ϑ n) hspos
  set c := blockSlopeOf E₀ 125 with hcdef
  set a' := shiftedHeight a c hf r with ha'def
  have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hscale : blockScale (ϑ + r) (n - r + 1) = blockScale ϑ (n + 1) := by
    rw [← blockScale_add, show n - r + 1 + r = n + 1 from by omega]
  have ha'0 : a ≤ a' := by
    rw [ha'def, shiftedHeight]
    have h1 : (0 : ℝ) ≤ (c + 1) * (r : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ |hf r| := abs_nonneg _
    have h3 : (0 : ℝ) ≤ Real.log (1 + (r : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hp1 : ϑ₀ ≤ ϑ + (r : ℝ) := by linarith
  have hp2 : |σ| * Real.log (blockScale (ϑ + r) (n - r + 1)) ≤ η := by
    rw [hscale]; exact hσ
  have hp3 : a₀ ≤ a' := by linarith
  have hp4 : ∀ j : ℕ, 1 ≤ j → j ≤ n - r →
      |(fun m : ℕ => 10 * Real.log m) j| ≤ 10 * Real.log j := by
    intro j hj1 _
    have hl : (0 : ℝ) ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj1)
    simp only
    rw [abs_of_nonneg (by linarith)]
  have hP5 := (H Ω' Y ν hY (ϑ + r) σ η a' (n - r) s (fun m => 10 * Real.log m)
    hp1 hres hσ0 hη0 hηE hp2 hp3 hn₀ hp4).2
  rw [blockCutoff_add hrn, Nat.cast_sub hrn] at hP5
  have hXshift : (fun m (ω : Ω') => ∑ p ∈ primeBlockSub ϑ (m + r),
        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
      = fun m ω => ∑ p ∈ primeBlockSub (ϑ + r) m,
        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω) := by
    funext m
    rw [primeBlockSub_add]
  have hsub := freeStart_subset_barrierEvent (X := fun m (ω : Ω') => ∑ p ∈ primeBlockSub ϑ m,
    localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) (a := a) (c := c) (hf := hf) hrn hhf
  rw [hXshift] at hsub
  have hmono := measure_mono (μ := tiltedMeasure
    (fun ω => compMultExtension fun p => Y p ω) (blockCutoff ϑ n) s ν) hsub
  refine le_trans (le_trans (ENNReal.toReal_mono (measure_ne_top _ _) hmono) hP5) ?_
  have hheight : a' ≤ (29 + 2 * c) * a :=
    shiftedHeight_le ha1 hc hr1 hra (hhf r hr1 hrn)
  have hK : (1 : ℝ) ≤ 29 + 2 * c := by linarith
  have hsq : (0 : ℝ) ≤ Real.sqrt ((n : ℝ) - r) := Real.sqrt_nonneg _
  have hdiv : a' / Real.sqrt ((n : ℝ) - r)
      ≤ (29 + 2 * c) * (a / Real.sqrt ((n : ℝ) - r)) := by
    rw [← mul_div_assoc]
    gcongr
  have h1 := min_one_le_mul_min_one hK hdiv
  calc A * min 1 (a' / Real.sqrt ((n : ℝ) - r))
      ≤ A * ((29 + 2 * c) * min 1 (a / Real.sqrt ((n : ℝ) - r))) :=
        mul_le_mul_of_nonneg_left h1 hA.le
    _ = A * (29 + 2 * c) * min 1 (a / Real.sqrt ((n : ℝ) - r)) := by ring

theorem exists_const_freeStart_barrier_le_of_top :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ) (a₀ C : ℝ), 0 < C ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (ϑ σ η a : ℝ) (d n r : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ Real.exp d →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ η →
          a₀ ≤ a → 1 ≤ a → 1 ≤ r → r ≤ n → 2 * d ≤ n - r → n₀ ≤ n - r - d →
          (r : ℝ) ≤ a / 4 + 1 →
          (∀ j, 1 ≤ j → j ≤ n - d → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω) (blockCutoff ϑ n) s ν)
                {ω | ∀ j, r ≤ j → j ≤ n - d →
                  walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                    localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ))
                        (a + (j : ℝ) + hf j)}).toReal
              ≤ C * min 1 (a / Real.sqrt (((n - d : ℕ) : ℝ) - r)) := by
  obtain ⟨ϑ₀, n₀, a₀, α, A, hα, hA, H⟩ := exists_const_proposition5_steinhaus_of_top
  have hc : (0 : ℝ) ≤ blockSlope 125 := (blockSlope_pos 125).le
  refine ⟨ϑ₀, n₀, a₀, A * (29 + 2 * blockSlope 125), by positivity, ?_⟩
  intro Ω' _ Y ν hY ϑ σ η a d n r s hf hϑ hres hσ0 hη0 hηE hσ ha₀ ha1 hr1 hrn hdn
    hn₀ hra hhf
  have hspos : 0 < s.re := by rw [hres]; linarith
  haveI := hY.isProbabilityMeasure_tiltedMeasure (blockCutoff ϑ n) hspos
  have hrnd : r ≤ n - d := by omega
  set c := blockSlope 125 with hcdef
  set a' := shiftedHeight a c hf r with ha'def
  have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hscale : blockScale (ϑ + r) (n - r + 1) = blockScale ϑ (n + 1) := by
    rw [← blockScale_add, show n - r + 1 + r = n + 1 from by omega]
  have ha'0 : a ≤ a' := by
    rw [ha'def, shiftedHeight]
    have h1 : (0 : ℝ) ≤ (c + 1) * (r : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ |hf r| := abs_nonneg _
    have h3 : (0 : ℝ) ≤ Real.log (1 + (r : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hp1 : ϑ₀ ≤ ϑ + (r : ℝ) := by linarith
  have hp2 : |σ| * Real.log (blockScale (ϑ + r) (n - r + 1)) ≤ η := by
    rw [hscale]; exact hσ
  have hp3 : a₀ ≤ a' := by linarith
  have hp4 : ∀ j : ℕ, 1 ≤ j → j ≤ n - r - d →
      |(fun m : ℕ => 10 * Real.log m) j| ≤ 10 * Real.log j := by
    intro j hj1 _
    have hl : (0 : ℝ) ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj1)
    simp only
    rw [abs_of_nonneg (by linarith)]
  have hP5 := (H Ω' Y ν hY (ϑ + r) σ η a' d (n - r) s (fun m => 10 * Real.log m)
    hp1 hres hσ0 hη0 hηE hp2 hp3 hdn hn₀ hp4).2
  have hcast : ((n - r - d : ℕ) : ℝ) = ((n - d : ℕ) : ℝ) - (r : ℝ) := by
    rw [show n - r - d = n - d - r from by omega, Nat.cast_sub hrnd]
  rw [blockCutoff_add hrn, hcast] at hP5
  have hXshift : (fun m (ω : Ω') => ∑ p ∈ primeBlockSub ϑ (m + r),
        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
      = fun m ω => ∑ p ∈ primeBlockSub (ϑ + r) m,
        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω) := by
    funext m
    rw [primeBlockSub_add]
  have hsub := freeStart_subset_barrierEvent (X := fun m (ω : Ω') => ∑ p ∈ primeBlockSub ϑ m,
    localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) (a := a) (c := c) (hf := hf) hrnd hhf
  rw [hXshift, show n - d - r = n - r - d from by omega] at hsub
  have hmono := measure_mono (μ := tiltedMeasure
    (fun ω => compMultExtension fun p => Y p ω) (blockCutoff ϑ n) s ν) hsub
  refine le_trans (le_trans (ENNReal.toReal_mono (measure_ne_top _ _) hmono) hP5) ?_
  have hheight : a' ≤ (29 + 2 * c) * a :=
    shiftedHeight_le ha1 hc hr1 hra (hhf r hr1 hrnd)
  have hK : (1 : ℝ) ≤ 29 + 2 * c := by linarith
  have hsq : (0 : ℝ) ≤ Real.sqrt (((n - d : ℕ) : ℝ) - r) := Real.sqrt_nonneg _
  have hdiv : a' / Real.sqrt (((n - d : ℕ) : ℝ) - r)
      ≤ (29 + 2 * c) * (a / Real.sqrt (((n - d : ℕ) : ℝ) - r)) := by
    rw [← mul_div_assoc]
    gcongr
  have h1 := min_one_le_mul_min_one hK hdiv
  calc A * min 1 (a' / Real.sqrt (((n - d : ℕ) : ℝ) - r))
      ≤ A * ((29 + 2 * c) * min 1 (a / Real.sqrt (((n - d : ℕ) : ℝ) - r))) :=
        mul_le_mul_of_nonneg_left h1 hA.le
    _ = A * (29 + 2 * c) * min 1 (a / Real.sqrt (((n - d : ℕ) : ℝ) - r)) := by ring

lemma mem_primesBelowSub_floor {x : ℝ} (hx : 0 ≤ x) {p : Nat.Primes} :
    p ∈ primesBelowSub (⌊x⌋₊ + 1) ↔ ((p : ℕ) : ℝ) ≤ x := by
  rw [mem_primesBelowSub, Nat.mem_primesBelow]
  constructor
  · rintro ⟨h, -⟩
    exact (Nat.le_floor_iff hx).1 (Nat.lt_succ_iff.1 h)
  · intro h
    exact ⟨Nat.lt_succ_iff.2 ((Nat.le_floor_iff hx).2 h), p.2⟩

lemma primeBlockSub_eq_sdiff (θ : ℝ) (m : ℕ) :
    primeBlockSub θ m
      = primesBelowSub (⌊blockScale θ (m + 1)⌋₊ + 1)
          \ primesBelowSub (⌊blockScale θ m⌋₊ + 1) := by
  ext p
  rw [mem_primeBlockSub, Finset.mem_sdiff,
    mem_primesBelowSub_floor (blockScale_pos θ (m + 1)).le,
    mem_primesBelowSub_floor (blockScale_pos θ m).le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, not_le.2 h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨not_le.1 h2, h1⟩

lemma primesBelowSub_floor_mono {θ : ℝ} {a b : ℕ} (h : a ≤ b) :
    primesBelowSub (⌊blockScale θ a⌋₊ + 1) ⊆ primesBelowSub (⌊blockScale θ b⌋₊ + 1) := by
  intro p hp
  rw [mem_primesBelowSub_floor (blockScale_pos θ a).le] at hp
  rw [mem_primesBelowSub_floor (blockScale_pos θ b).le]
  exact le_trans hp (blockScale_mono θ h)

lemma biUnion_primeBlockSub_eq_sdiff (θ : ℝ) (j : ℕ) :
    (Finset.range j).biUnion (primeBlockSub θ)
      = primesBelowSub (⌊blockScale θ j⌋₊ + 1) \ primesBelowSub (⌊blockScale θ 0⌋₊ + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, primeBlockSub_eq_sdiff]
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, fun hc => h2 (primesBelowSub_floor_mono (Nat.zero_le j) hc)⟩
      · exact ⟨primesBelowSub_floor_mono (Nat.le_succ j) h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hj : p ∈ primesBelowSub (⌊blockScale θ j⌋₊ + 1)
      · exact Or.inr ⟨hj, h2⟩
      · exact Or.inl ⟨h1, hj⟩

theorem walk_blockSum_eq_sum_sdiff {Ω : Type*} {X : ℕ → Ω → ℂ} (θ : ℝ) (w : Nat.Primes → ℂ)
    (j : ℕ) (ω : Ω) :
    walk (fun m ω => ∑ p ∈ primeBlockSub θ m, localLog (w p) (X (p : ℕ) ω)) j ω
      = ∑ p ∈ primesBelowSub (⌊blockScale θ j⌋₊ + 1)
            \ primesBelowSub (⌊blockScale θ 0⌋₊ + 1),
          localLog (w p) (X (p : ℕ) ω) := by
  classical
  rw [walk_apply, ← biUnion_primeBlockSub_eq_sdiff θ j]
  refine (Finset.sum_biUnion ?_).symm
  intro a _ b _ hab
  exact pairwise_disjoint_primeBlockSub θ hab

end RMF
end HarperUnit95
