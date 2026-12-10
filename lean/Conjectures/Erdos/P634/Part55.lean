import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part04
import Conjectures.Erdos.P634.Part06
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part21
import Conjectures.Erdos.P634.Part22
import Conjectures.Erdos.P634.Part25
import Conjectures.Erdos.P634.Part42
import Conjectures.Erdos.P634.Part54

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

section PackMod_55_01
open scoped Classical

namespace Erdos634.Draft.R8F3Contradiction

open Erdos634.Geometry
open Erdos634.Row8Arith
open Erdos634.Draft.R8F3AreaFormula (F3_area_formula)

private lemma c_sq (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hl := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hl
  linarith

private lemma F3_factor_alpha (ν : ℝ) {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b)) = ν * (c - 2 * a - b) * (c + a - b) := by
  linear_combination -2 * ν * hc2

private lemma F3_factor_beta (ν : ℝ) {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b)) = -(ν * (c + 2 * a + b) * (c + b - a)) := by
  linear_combination 2 * ν * hc2

private lemma f3_n3_false
    {a b c ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hNreal3 : ν ^ 2 * (a + b) * (a + 2 * b) = 1)
    (j s z : ℤ)
    (hs_pos : 0 < s) (hz_pos : 0 < z)
    (hs_R : (s : ℝ) = ν * (2 * a + b))
    (hz_R : (z : ℝ) = ν * c)
    (hjs_int : j * s = 1 - z ^ 2)
    (hj3_sq : 3 * j ^ 2 = 4 * z ^ 2 - s ^ 2) : False := by
  
  have h4zs_R : 4 * (z : ℝ) ^ 2 - (s : ℝ) ^ 2 = 3 * ν ^ 2 * b ^ 2 := by
    rw [hs_R, hz_R]; nlinarith [hc2]
  
  have hj_sq_R : (j : ℝ) ^ 2 = ν ^ 2 * b ^ 2 := by
    have hc1 : (3 : ℝ) * (j : ℝ) ^ 2 = 4 * (z : ℝ) ^ 2 - (s : ℝ) ^ 2 := by
      norm_cast
    linarith only [hc1, h4zs_R]
  
  have hjs_R : (j : ℝ) * (s : ℝ) = 1 - (z : ℝ) ^ 2 := by exact_mod_cast hjs_int
  
  have hj_nonpos : (j : ℝ) ≤ 0 := by
    have hs_pos_R : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hz_sq : 1 ≤ (z : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ z := hz_pos
      have h2 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
      nlinarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos hc hs_pos_R]
  
  have hfact : ((j : ℝ) - ν * b) * ((j : ℝ) + ν * b) = 0 := by nlinarith [hj_sq_R]
  
  have h1mc2 : 1 - ν ^ 2 * c ^ 2 = ν ^ 2 * b * (2 * a + b) := by
    have key : (a + b) * (a + 2 * b) = c ^ 2 + b * (2 * a + b) := by nlinarith [hc2]
    have expand : ν ^ 2 * (a + b) * (a + 2 * b) = ν ^ 2 * c ^ 2 + ν ^ 2 * b * (2 * a + b) :=
      calc ν ^ 2 * (a + b) * (a + 2 * b)
          = ν ^ 2 * ((a + b) * (a + 2 * b)) := by ring
        _ = ν ^ 2 * (c ^ 2 + b * (2 * a + b)) := by rw [key]
        _ = ν ^ 2 * c ^ 2 + ν ^ 2 * b * (2 * a + b) := by ring
    linarith [hNreal3, expand]
  
  rcases mul_eq_zero.mp hfact with hjb | hjb
  · 
    linarith [mul_pos hν hb]
  · 
    have hjneg : (j : ℝ) = -(ν * b) := by linarith
    have key2 : -(ν * b) * (ν * (2 * a + b)) = ν ^ 2 * b * (2 * a + b) :=
      calc -(ν * b) * (ν * (2 * a + b))
          = (j : ℝ) * (s : ℝ) := by rw [hjneg, hs_R]
        _ = 1 - (z : ℝ) ^ 2 := hjs_R
        _ = 1 - ν ^ 2 * c ^ 2 := by rw [hz_R]; ring
        _ = ν ^ 2 * b * (2 * a + b) := h1mc2
    have hpos : 0 < ν ^ 2 * b * (2 * a + b) :=
      mul_pos (mul_pos (pow_pos hν 2) hb) (by linarith)
    nlinarith [hpos]

private lemma f3_core
    {N : ℕ} (hN : N.Prime)
    {a b c ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hNreal : (N : ℝ) = 3 * ν ^ 2 * (a + b) * (a + 2 * b))
    (s : ℤ) (hs_pos : 0 < s) (hs_R : (s : ℝ) = ν * (2 * a + b))
    (z : ℤ) (hz_pos : 0 < z) (hz_R : (z : ℝ) = ν * c) : False := by
  
  have hA_R : (N : ℝ) + 3 * (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2 =
      6 * ν ^ 2 * (a + b) * (2 * a + b) := by
    rw [hs_R, hz_R, hNreal]; linear_combination -3 * ν ^ 2 * hc2
  have hB_R : (N : ℝ) + (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2 =
      2 * ν ^ 2 * (2 * a + b) * (a + 2 * b) := by
    rw [hs_R, hz_R, hNreal]; linear_combination -3 * ν ^ 2 * hc2
  
  have hR_eq : (N : ℝ) * 4 * (s : ℝ) ^ 2 =
      ((N : ℝ) + 3 * (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2) *
      ((N : ℝ) + (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2) := by
    rw [hA_R, hB_R, hNreal, hs_R]; ring
  
  have hZ_eq : (N : ℤ) * 4 * s ^ 2 =
      ((N : ℤ) + 3 * s ^ 2 - 3 * z ^ 2) * ((N : ℤ) + s ^ 2 - 3 * z ^ 2) := by
    have hRZ : ((N : ℤ) : ℝ) * 4 * (s : ℝ) ^ 2 =
        (((N : ℤ) : ℝ) + 3 * (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2) *
        (((N : ℤ) : ℝ) + (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2) := by
      push_cast; exact hR_eq
    exact_mod_cast hRZ
  
  set M : ℤ := (N : ℤ) + 2 * s ^ 2 - 3 * z ^ 2 with hM_def
  have hM_sq : M ^ 2 = s ^ 2 * (s ^ 2 + 4 * (N : ℤ)) := by linear_combination -hZ_eq
  
  have hs_dvd : s ∣ M := by
    have hsq_dvd : s ^ 2 ∣ M ^ 2 := ⟨s ^ 2 + 4 * (N : ℤ), by linarith [hM_sq]⟩
    exact (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).mp hsq_dvd
  
  obtain ⟨m, hm⟩ := hs_dvd   
  have hm_sq : m ^ 2 = s ^ 2 + 4 * (N : ℤ) := by
    have : s ^ 2 * m ^ 2 = s ^ 2 * (s ^ 2 + 4 * (N : ℤ)) :=
      calc s ^ 2 * m ^ 2 = (s * m) ^ 2 := by ring
        _ = M ^ 2 := by rw [← hm]
        _ = s ^ 2 * (s ^ 2 + 4 * (N : ℤ)) := hM_sq
    exact Int.eq_of_mul_eq_mul_left (pow_ne_zero _ hs_pos.ne') this
  
  set k : ℤ := m - 2 * s
  have hks : k * s = (N : ℤ) - 3 * z ^ 2 := by
    have h1 : s * m = M := hm.symm ▸ rfl
    have h2 : M = (N : ℤ) + 2 * s ^ 2 - 3 * z ^ 2 := hM_def
    have h3 : m * s = (N : ℤ) + 2 * s ^ 2 - 3 * z ^ 2 := by linarith [mul_comm s m, h1, h2]
    nlinarith [h3]
  
  have hm_s : m * s = (N : ℤ) - 3 * z ^ 2 + 2 * s ^ 2 := by nlinarith [hks]
  have hk_sq : k ^ 2 = 3 * (4 * z ^ 2 - s ^ 2) := by nlinarith [hm_sq, hm_s]
  
  have h4z2s2_nn : 0 ≤ 4 * z ^ 2 - s ^ 2 := by
    have hineq : (s : ℝ) ^ 2 < 4 * (z : ℝ) ^ 2 := by
      rw [hs_R, hz_R]
      have : (2 * a + b) ^ 2 < 4 * c ^ 2 := by nlinarith [hc2, mul_pos ha hb]
      nlinarith [sq_pos_of_pos hν]
    have hZ : (s : ℤ) ^ 2 < 4 * z ^ 2 := by exact_mod_cast hineq
    linarith
  
  have h3_dvd_k_sq : (3 : ℤ) ∣ k ^ 2 := ⟨4 * z ^ 2 - s ^ 2, by linarith [hk_sq]⟩
  have h3_dvd_k : (3 : ℤ) ∣ k :=
    (by norm_num : Prime (3 : ℤ)).dvd_of_dvd_pow h3_dvd_k_sq
  
  obtain ⟨j, hj⟩ := h3_dvd_k   
  have h3_dvd_N : (3 : ℤ) ∣ (N : ℤ) := by
    use j * s + z ^ 2
    nlinarith [hks, hj]
  have hN3_eq : N = 3 := by
    rcases hN.eq_one_or_self_of_dvd 3 (by exact_mod_cast h3_dvd_N) with h1 | h2
    · norm_num at h1
    · exact h2.symm
  
  have hN3R : (N : ℝ) = 3 := by exact_mod_cast hN3_eq
  have hNreal3 : ν ^ 2 * (a + b) * (a + 2 * b) = 1 := by
    linarith [hNreal, hN3R]
  have hj3_sq : 3 * j ^ 2 = 4 * z ^ 2 - s ^ 2 := by
    have h := hk_sq; rw [hj] at h; nlinarith
  have hjs_int : j * s = 1 - z ^ 2 := by
    have hN3Z : (N : ℤ) = 3 := by exact_mod_cast hN3_eq
    have hks3 : k * s = 3 - 3 * z ^ 2 := by
      have hh := hks; rw [hN3Z] at hh; exact hh
    have h3 : 3 * (j * s) = 3 * (1 - z ^ 2) := by
      have hjks : 3 * j * s = 3 - 3 * z ^ 2 := by rw [← hj]; exact hks3
      linear_combination hjks
    exact Int.eq_of_mul_eq_mul_left (by norm_num) h3
  exact f3_n3_false ha hb hν hc2 hNreal3 j s z hs_pos hz_pos hs_R hz_R hjs_int hj3_sq

theorem f3_prime_contradiction {N : ℕ} (D : CongruentDissection N)
    {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F3Data α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hN : N.Prime) (hN3 : 3 < N) : False := by
  obtain ⟨-, hc0, -, -⟩ := cos_alpha_of_TwoPiThree D.model hm
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := c_sq D.model hm
  have hcpos : 0 < c := hc0
  
  have hNreal : (N : ℝ) = 3 * ν ^ 2 * (a + b) * (a + 2 * b) :=
    F3_area_formula D hm ht ha hb hν
  
  obtain ⟨Mα, Mβ, hpar_α, hpar_β, hflux_α, hflux_β⟩ := Paper.cor_int D hα hm
  
  have hW_α := Row8.lemmaW_F3_alpha D.target hα ht
  have hW_β := Row8.lemmaW_F3_beta D.target hα ht
  
  have hfact_α := F3_factor_alpha ν hc2
  have hfact_β := F3_factor_beta ν hc2
  
  have hdiv_α : 0 < c + a - b := divisor_alpha_pos hc2 ha hb hcpos
  have hdiv_β : 0 < c + b - a := divisor_beta_pos hc2 ha hb hcpos
  
  have hN_odd : ¬ (2 : ℤ) ∣ (N : ℤ) := fun hdvd => by
    have : N = 2 := (hN.eq_one_or_self_of_dvd 2 (by exact_mod_cast hdvd)).resolve_left
      (by omega) |>.symm
    omega
  
  have hMα_odd : ¬ (2 : ℤ) ∣ Mα := fun h => hN_odd (by
    have := Int.dvd_sub hpar_α h; simp at this; exact this)
  have hMβ_odd : ¬ (2 : ℤ) ∣ Mβ := fun h => hN_odd (by
    have := Int.dvd_sub hpar_β h; simp at this; exact this)
  
  have hsum_even : (2 : ℤ) ∣ Mα + Mβ := by omega
  have hdiff_even : (2 : ℤ) ∣ Mβ - Mα := by omega
  
  
  
  rcases hW_α with hα_pos | hα_neg <;> rcases hW_β with hβ_pos | hβ_neg
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b)) :=
      hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b)) :=
      hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = ν * (c - 2 * a - b) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans hfact_α)
    have hMβ_val : (Mβ : ℝ) = -(ν * (c + 2 * a + b)) :=
      mul_right_cancel₀ hdiv_β.ne' (by linear_combination hMβ_R.trans hfact_β)
    
    have h2s : 2 * (ν * (2 * a + b)) = -((Mα : ℝ) + Mβ) := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨p, hp⟩ := hsum_even
    obtain ⟨q, hq⟩ := hdiff_even
    have hs_R : (-p : ℝ) = ν * (2 * a + b) := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2s]
    have hz_R : (-q : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2z]
    have hs_pos : 0 < -p := by
      exact_mod_cast (show (0 : ℝ) < -p by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < -q := by
      exact_mod_cast (show (0 : ℝ) < -q by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3_core hN ha hb hν hc2 hNreal (-p) hs_pos (by exact_mod_cast hs_R)
      (-q) hz_pos (by exact_mod_cast hz_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b)) :=
      hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b))) :=
      hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = ν * (c - 2 * a - b) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans hfact_α)
    have hMβ_val : (Mβ : ℝ) = ν * (c + 2 * a + b) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans (by linear_combination -hfact_β))
    
    have h2s : 2 * (ν * (2 * a + b)) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = (Mα : ℝ) + Mβ := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨q, hq⟩ := hdiff_even
    obtain ⟨p, hp⟩ := hsum_even
    have hs_R : (q : ℝ) = ν * (2 * a + b) := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2s]
    have hz_R : (p : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2z]
    have hs_pos : 0 < q := by
      exact_mod_cast (show (0 : ℝ) < q by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < p := by
      exact_mod_cast (show (0 : ℝ) < p by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3_core hN ha hb hν hc2 hNreal q hs_pos (by exact_mod_cast hs_R)
      p hz_pos (by exact_mod_cast hz_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b))) :=
      hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b)) :=
      hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = -(ν * (c - 2 * a - b)) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans (by linear_combination -hfact_α))
    have hMβ_val : (Mβ : ℝ) = -(ν * (c + 2 * a + b)) :=
      mul_right_cancel₀ hdiv_β.ne' (by linear_combination hMβ_R.trans hfact_β)
    
    have h2s : 2 * (ν * (2 * a + b)) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = -((Mα : ℝ) + Mβ) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨q, hq⟩ := hdiff_even
    obtain ⟨p, hp⟩ := hsum_even
    have hs_R : (-q : ℝ) = ν * (2 * a + b) := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2s]
    have hz_R : (-p : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2z]
    have hs_pos : 0 < -q := by
      exact_mod_cast (show (0 : ℝ) < -q by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < -p := by
      exact_mod_cast (show (0 : ℝ) < -p by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3_core hN ha hb hν hc2 hNreal (-q) hs_pos (by exact_mod_cast hs_R)
      (-p) hz_pos (by exact_mod_cast hz_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b))) :=
      hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b))) :=
      hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = -(ν * (c - 2 * a - b)) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans (by linear_combination -hfact_α))
    have hMβ_val : (Mβ : ℝ) = ν * (c + 2 * a + b) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans (by linear_combination -hfact_β))
    
    have h2s : 2 * (ν * (2 * a + b)) = (Mα : ℝ) + Mβ := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨p, hp⟩ := hsum_even
    obtain ⟨q, hq⟩ := hdiff_even
    have hs_R : (p : ℝ) = ν * (2 * a + b) := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2s]
    have hz_R : (q : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2z]
    have hs_pos : 0 < p := by
      exact_mod_cast (show (0 : ℝ) < p by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < q := by
      exact_mod_cast (show (0 : ℝ) < q by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3_core hN ha hb hν hc2 hNreal p hs_pos (by exact_mod_cast hs_R)
      q hz_pos (by exact_mod_cast hz_R)

theorem f3_any_prime_contradiction {N : ℕ} (D : CongruentDissection N)
    {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F3Data α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hN : N.Prime) (hN2 : N ≠ 2) : False := by
  obtain ⟨-, hc0, -, -⟩ := cos_alpha_of_TwoPiThree D.model hm
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := c_sq D.model hm
  have hcpos : 0 < c := hc0
  have hNreal : (N : ℝ) = 3 * ν ^ 2 * (a + b) * (a + 2 * b) :=
    F3_area_formula D hm ht ha hb hν
  obtain ⟨Mα, Mβ, hpar_α, hpar_β, hflux_α, hflux_β⟩ := Paper.cor_int D hα hm
  have hW_α := Row8.lemmaW_F3_alpha D.target hα ht
  have hW_β := Row8.lemmaW_F3_beta D.target hα ht
  have hfact_α := F3_factor_alpha ν hc2
  have hfact_β := F3_factor_beta ν hc2
  have hdiv_α : 0 < c + a - b := divisor_alpha_pos hc2 ha hb hcpos
  have hdiv_β : 0 < c + b - a := divisor_beta_pos hc2 ha hb hcpos
  
  have hN_odd : ¬ (2 : ℤ) ∣ (N : ℤ) := fun hdvd => by
    have : N = 2 := (hN.eq_one_or_self_of_dvd 2 (by exact_mod_cast hdvd)).resolve_left
      (by omega) |>.symm
    exact hN2 this
  have hMα_odd : ¬ (2 : ℤ) ∣ Mα := fun h => hN_odd (by
    have := Int.dvd_sub hpar_α h; simp at this; exact this)
  have hMβ_odd : ¬ (2 : ℤ) ∣ Mβ := fun h => hN_odd (by
    have := Int.dvd_sub hpar_β h; simp at this; exact this)
  have hsum_even : (2 : ℤ) ∣ Mα + Mβ := by omega
  have hdiff_even : (2 : ℤ) ∣ Mβ - Mα := by omega
  rcases hW_α with hα_pos | hα_neg <;> rcases hW_β with hβ_pos | hβ_neg
  · have hMα_R : (Mα : ℝ) * (c + a - b) = ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b)) :=
      hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b)) :=
      hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = ν * (c - 2 * a - b) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans hfact_α)
    have hMβ_val : (Mβ : ℝ) = -(ν * (c + 2 * a + b)) :=
      mul_right_cancel₀ hdiv_β.ne' (by linear_combination hMβ_R.trans hfact_β)
    have h2s : 2 * (ν * (2 * a + b)) = -((Mα : ℝ) + Mβ) := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨p, hp⟩ := hsum_even
    obtain ⟨q, hq⟩ := hdiff_even
    have hs_R : (-p : ℝ) = ν * (2 * a + b) := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2s]
    have hz_R : (-q : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2z]
    have hs_pos : 0 < -p := by
      exact_mod_cast (show (0 : ℝ) < -p by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < -q := by
      exact_mod_cast (show (0 : ℝ) < -q by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3_core hN ha hb hν hc2 hNreal (-p) hs_pos (by exact_mod_cast hs_R)
      (-q) hz_pos (by exact_mod_cast hz_R)
  · have hMα_R : (Mα : ℝ) * (c + a - b) = ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b)) :=
      hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b))) :=
      hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = ν * (c - 2 * a - b) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans hfact_α)
    have hMβ_val : (Mβ : ℝ) = ν * (c + 2 * a + b) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans (by linear_combination -hfact_β))
    have h2s : 2 * (ν * (2 * a + b)) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = (Mα : ℝ) + Mβ := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨q, hq⟩ := hdiff_even
    obtain ⟨p, hp⟩ := hsum_even
    have hs_R : (q : ℝ) = ν * (2 * a + b) := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2s]
    have hz_R : (p : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2z]
    have hs_pos : 0 < q := by
      exact_mod_cast (show (0 : ℝ) < q by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < p := by
      exact_mod_cast (show (0 : ℝ) < p by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3_core hN ha hb hν hc2 hNreal q hs_pos (by exact_mod_cast hs_R)
      p hz_pos (by exact_mod_cast hz_R)
  · have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b))) :=
      hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b)) :=
      hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = -(ν * (c - 2 * a - b)) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans (by linear_combination -hfact_α))
    have hMβ_val : (Mβ : ℝ) = -(ν * (c + 2 * a + b)) :=
      mul_right_cancel₀ hdiv_β.ne' (by linear_combination hMβ_R.trans hfact_β)
    have h2s : 2 * (ν * (2 * a + b)) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = -((Mα : ℝ) + Mβ) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨q, hq⟩ := hdiff_even
    obtain ⟨p, hp⟩ := hsum_even
    have hs_R : (-q : ℝ) = ν * (2 * a + b) := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2s]
    have hz_R : (-p : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2z]
    have hs_pos : 0 < -q := by
      exact_mod_cast (show (0 : ℝ) < -q by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < -p := by
      exact_mod_cast (show (0 : ℝ) < -p by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3_core hN ha hb hν hc2 hNreal (-q) hs_pos (by exact_mod_cast hs_R)
      (-p) hz_pos (by exact_mod_cast hz_R)
  · have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b))) :=
      hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b))) :=
      hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = -(ν * (c - 2 * a - b)) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans (by linear_combination -hfact_α))
    have hMβ_val : (Mβ : ℝ) = ν * (c + 2 * a + b) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans (by linear_combination -hfact_β))
    have h2s : 2 * (ν * (2 * a + b)) = (Mα : ℝ) + Mβ := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨p, hp⟩ := hsum_even
    obtain ⟨q, hq⟩ := hdiff_even
    have hs_R : (p : ℝ) = ν * (2 * a + b) := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2s]
    have hz_R : (q : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2z]
    have hs_pos : 0 < p := by
      exact_mod_cast (show (0 : ℝ) < p by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < q := by
      exact_mod_cast (show (0 : ℝ) < q by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3_core hN ha hb hν hc2 hNreal p hs_pos (by exact_mod_cast hs_R)
      q hz_pos (by exact_mod_cast hz_R)

end Erdos634.Draft.R8F3Contradiction
end PackMod_55_01

section PackMod_55_02
open scoped Classical

namespace Erdos634.Draft.R8F3PrimeContradiction

open Erdos634.Geometry
open Erdos634.Row8Arith
open Erdos634.Draft.R8F3PrimeAreaFormula (F3prime_area_formula)

private lemma c_sq (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hl := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hl
  linarith

private lemma F3prime_factor_alpha (ν : ℝ) {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b)) = -(ν * (c + a + 2 * b) * (c + a - b)) := by
  linear_combination 2 * ν * hc2

private lemma F3prime_factor_beta (ν : ℝ) {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b)) = ν * (c - a - 2 * b) * (c + b - a) := by
  linear_combination -2 * ν * hc2

private lemma f3prime_core
    {N : ℕ} (hN : N.Prime) (hN3 : 3 < N)
    {a b c ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (hcpos : 0 < c)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hNreal : (N : ℝ) = 3 * ν ^ 2 * (a + b) * (2 * a + b))
    (s : ℤ) (hs_pos : 0 < s) (hs_R : (s : ℝ) = ν * (a + 2 * b))
    (z : ℤ) (hz_pos : 0 < z) (hz_R : (z : ℝ) = ν * c) : False := by
  have hA_R : (N : ℝ) + 3 * (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2 =
      6 * ν ^ 2 * (a + b) * (a + 2 * b) := by
    rw [hs_R, hz_R, hNreal]; linear_combination -3 * ν ^ 2 * hc2
  have hB_R : (N : ℝ) + (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2 =
      2 * ν ^ 2 * (2 * a + b) * (a + 2 * b) := by
    rw [hs_R, hz_R, hNreal]; linear_combination -3 * ν ^ 2 * hc2
  have hR_eq : (N : ℝ) * 4 * (s : ℝ) ^ 2 =
      ((N : ℝ) + 3 * (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2) *
      ((N : ℝ) + (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2) := by
    rw [hA_R, hB_R, hNreal, hs_R]; ring
  have hZ_eq : (N : ℤ) * 4 * s ^ 2 =
      ((N : ℤ) + 3 * s ^ 2 - 3 * z ^ 2) * ((N : ℤ) + s ^ 2 - 3 * z ^ 2) := by
    have hRZ : ((N : ℤ) : ℝ) * 4 * (s : ℝ) ^ 2 =
        (((N : ℤ) : ℝ) + 3 * (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2) *
        (((N : ℤ) : ℝ) + (s : ℝ) ^ 2 - 3 * (z : ℝ) ^ 2) := by
      push_cast; exact hR_eq
    exact_mod_cast hRZ
  set M : ℤ := (N : ℤ) + 2 * s ^ 2 - 3 * z ^ 2 with hM_def
  have hM_sq : M ^ 2 = s ^ 2 * (s ^ 2 + 4 * (N : ℤ)) := by linear_combination -hZ_eq
  have hs_dvd : s ∣ M := by
    have hsq_dvd : s ^ 2 ∣ M ^ 2 := ⟨s ^ 2 + 4 * (N : ℤ), by linarith [hM_sq]⟩
    exact (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).mp hsq_dvd
  obtain ⟨m, hm⟩ := hs_dvd
  have hm_sq : m ^ 2 = s ^ 2 + 4 * (N : ℤ) := by
    have : s ^ 2 * m ^ 2 = s ^ 2 * (s ^ 2 + 4 * (N : ℤ)) :=
      calc s ^ 2 * m ^ 2 = (s * m) ^ 2 := by ring
        _ = M ^ 2 := by rw [← hm]
        _ = s ^ 2 * (s ^ 2 + 4 * (N : ℤ)) := hM_sq
    exact Int.eq_of_mul_eq_mul_left (pow_ne_zero _ hs_pos.ne') this
  set k : ℤ := m - 2 * s
  have hks : k * s = (N : ℤ) - 3 * z ^ 2 := by
    have h1 : s * m = M := hm.symm ▸ rfl
    have h2 : M = (N : ℤ) + 2 * s ^ 2 - 3 * z ^ 2 := hM_def
    have h3 : m * s = (N : ℤ) + 2 * s ^ 2 - 3 * z ^ 2 := by linarith [mul_comm s m, h1, h2]
    nlinarith [h3]
  have hm_s : m * s = (N : ℤ) - 3 * z ^ 2 + 2 * s ^ 2 := by nlinarith [hks]
  have hk_sq : k ^ 2 = 3 * (4 * z ^ 2 - s ^ 2) := by nlinarith [hm_sq, hm_s]
  have h4z2s2_nn : 0 ≤ 4 * z ^ 2 - s ^ 2 := by
    have hineq : (s : ℝ) ^ 2 < 4 * (z : ℝ) ^ 2 := by
      rw [hs_R, hz_R]
      have : (a + 2 * b) ^ 2 < 4 * c ^ 2 := by nlinarith [hc2, sq_pos_of_pos ha]
      nlinarith [sq_pos_of_pos hν]
    have hZ : (s : ℤ) ^ 2 < 4 * z ^ 2 := by exact_mod_cast hineq
    linarith
  have h3_dvd_k_sq : (3 : ℤ) ∣ k ^ 2 := ⟨4 * z ^ 2 - s ^ 2, by linarith [hk_sq]⟩
  have h3_dvd_k : (3 : ℤ) ∣ k :=
    (by norm_num : Prime (3 : ℤ)).dvd_of_dvd_pow h3_dvd_k_sq
  obtain ⟨j, hj⟩ := h3_dvd_k
  have h3_dvd_N : (3 : ℤ) ∣ (N : ℤ) := by
    use j * s + z ^ 2
    nlinarith [hks, hj]
  have hN3_eq : N = 3 := by
    rcases hN.eq_one_or_self_of_dvd 3 (by exact_mod_cast h3_dvd_N) with h1 | h2
    · norm_num at h1
    · exact h2.symm
  omega

theorem f3prime_contradiction {N : ℕ} (D : CongruentDissection N)
    {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F3PrimeData α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hN : N.Prime) (hN3 : 3 < N) : False := by
  obtain ⟨-, hc0, -, -⟩ := cos_alpha_of_TwoPiThree D.model hm
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := c_sq D.model hm
  have hcpos : 0 < c := hc0
  have hNreal : (N : ℝ) = 3 * ν ^ 2 * (a + b) * (2 * a + b) :=
    F3prime_area_formula D hm ht ha hb hν
  obtain ⟨Mα, Mβ, hpar_α, hpar_β, hflux_α, hflux_β⟩ := Paper.cor_int D hα hm
  have hW_α := Row8.lemmaW_F3prime_alpha D.target hα ht
  have hW_β := Row8.lemmaW_F3prime_beta D.target hα ht
  have hfact_α := F3prime_factor_alpha ν hc2
  have hfact_β := F3prime_factor_beta ν hc2
  
  have hdiv_α : 0 < c + a - b := divisor_alpha_pos hc2 ha hb hcpos
  have hdiv_β : 0 < c + b - a := divisor_beta_pos hc2 ha hb hcpos
  have hN_odd : ¬ (2 : ℤ) ∣ (N : ℤ) := fun hdvd => by
    have : N = 2 := (hN.eq_one_or_self_of_dvd 2 (by exact_mod_cast hdvd)).resolve_left
      (by omega) |>.symm
    omega
  have hMα_odd : ¬ (2 : ℤ) ∣ Mα := fun h => hN_odd (by
    have := Int.dvd_sub hpar_α h; simp at this; exact this)
  have hMβ_odd : ¬ (2 : ℤ) ∣ Mβ := fun h => hN_odd (by
    have := Int.dvd_sub hpar_β h; simp at this; exact this)
  have hsum_even : (2 : ℤ) ∣ Mα + Mβ := by omega
  have hdiff_even : (2 : ℤ) ∣ Mβ - Mα := by omega
  rcases hW_α with hα_pos | hα_neg <;> rcases hW_β with hβ_pos | hβ_neg
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b)) :=
      hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b)) :=
      hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = -(ν * (c + a + 2 * b)) :=
      mul_right_cancel₀ hdiv_α.ne' (by linear_combination hMα_R.trans hfact_α)
    have hMβ_val : (Mβ : ℝ) = ν * (c - a - 2 * b) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans hfact_β)
    
    have h2s : 2 * (ν * (a + 2 * b)) = -((Mα : ℝ) + Mβ) := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨p, hp⟩ := hsum_even
    obtain ⟨q, hq⟩ := hdiff_even
    have hs_R : (-p : ℝ) = ν * (a + 2 * b) := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2s]
    have hz_R : (q : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2z]
    have hs_pos : 0 < -p := by
      exact_mod_cast (show (0 : ℝ) < -p by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < q := by
      exact_mod_cast (show (0 : ℝ) < q by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3prime_core hN hN3 ha hb hν hcpos hc2 hNreal (-p) hs_pos (by exact_mod_cast hs_R)
      q hz_pos (by exact_mod_cast hz_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b)) :=
      hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b))) :=
      hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = -(ν * (c + a + 2 * b)) :=
      mul_right_cancel₀ hdiv_α.ne' (by linear_combination hMα_R.trans hfact_α)
    have hMβ_val : (Mβ : ℝ) = -(ν * (c - a - 2 * b)) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans (by linear_combination -hfact_β))
    
    have h2s : 2 * (ν * (a + 2 * b)) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = -((Mα : ℝ) + Mβ) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨q, hq⟩ := hdiff_even
    obtain ⟨p, hp⟩ := hsum_even
    have hs_R : (q : ℝ) = ν * (a + 2 * b) := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2s]
    have hz_R : (-p : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2z]
    have hs_pos : 0 < q := by
      exact_mod_cast (show (0 : ℝ) < q by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < -p := by
      exact_mod_cast (show (0 : ℝ) < -p by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3prime_core hN hN3 ha hb hν hcpos hc2 hNreal q hs_pos (by exact_mod_cast hs_R)
      (-p) hz_pos (by exact_mod_cast hz_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b))) :=
      hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b)) :=
      hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = ν * (c + a + 2 * b) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans (by linear_combination -hfact_α))
    have hMβ_val : (Mβ : ℝ) = ν * (c - a - 2 * b) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans hfact_β)
    
    have h2s : 2 * (ν * (a + 2 * b)) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = (Mα : ℝ) + Mβ := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨q, hq⟩ := hdiff_even
    obtain ⟨p, hp⟩ := hsum_even
    have hs_R : (-q : ℝ) = ν * (a + 2 * b) := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2s]
    have hz_R : (p : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2z]
    have hs_pos : 0 < -q := by
      exact_mod_cast (show (0 : ℝ) < -q by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < p := by
      exact_mod_cast (show (0 : ℝ) < p by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3prime_core hN hN3 ha hb hν hcpos hc2 hNreal (-q) hs_pos (by exact_mod_cast hs_R)
      p hz_pos (by exact_mod_cast hz_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b))) :=
      hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b))) :=
      hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = ν * (c + a + 2 * b) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans (by linear_combination -hfact_α))
    have hMβ_val : (Mβ : ℝ) = -(ν * (c - a - 2 * b)) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans (by linear_combination -hfact_β))
    
    have h2s : 2 * (ν * (a + 2 * b)) = (Mα : ℝ) + Mβ := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨p, hp⟩ := hsum_even
    obtain ⟨q, hq⟩ := hdiff_even
    have hs_R : (p : ℝ) = ν * (a + 2 * b) := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2s]
    have hz_R : (-q : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2z]
    have hs_pos : 0 < p := by
      exact_mod_cast (show (0 : ℝ) < p by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < -q := by
      exact_mod_cast (show (0 : ℝ) < -q by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3prime_core hN hN3 ha hb hν hcpos hc2 hNreal p hs_pos (by exact_mod_cast hs_R)
      (-q) hz_pos (by exact_mod_cast hz_R)

private lemma f3prime_core_n3
    {a b c ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (hcpos : 0 < c)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hNreal : (3 : ℝ) = 3 * ν ^ 2 * (a + b) * (2 * a + b))
    (z : ℤ) (hz_pos : 0 < z) (hz_R : (z : ℝ) = ν * c) : False := by
  
  have h1 : ν ^ 2 * (a + b) * (2 * a + b) = 1 := by linarith
  
  have h_key : ν ^ 2 * a * (a + 2 * b) = 1 - (z : ℝ) ^ 2 := by
    have hzc : (z : ℝ) ^ 2 = ν ^ 2 * c ^ 2 := by rw [hz_R]; ring
    rw [hzc, hc2]; nlinarith [h1]
  
  have h_pos : 0 < ν ^ 2 * a * (a + 2 * b) := by positivity
  
  have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
    nlinarith [sq_nonneg ((z : ℝ) - 1)]
  linarith

private lemma f3prime_core_any
    {N : ℕ} (hN : N.Prime) (hN2 : N ≠ 2)
    {a b c ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (hcpos : 0 < c)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hNreal : (N : ℝ) = 3 * ν ^ 2 * (a + b) * (2 * a + b))
    (s : ℤ) (hs_pos : 0 < s) (hs_R : (s : ℝ) = ν * (a + 2 * b))
    (z : ℤ) (hz_pos : 0 < z) (hz_R : (z : ℝ) = ν * c) : False := by
  by_cases hN3 : 3 < N
  · exact f3prime_core hN hN3 ha hb hν hcpos hc2 hNreal s hs_pos hs_R z hz_pos hz_R
  · 
    have hN3_eq : N = 3 := by
      have := hN.two_le; have : N ≤ 3 := Nat.not_lt.mp hN3; omega
    subst hN3_eq
    
    have hNreal3 : (3 : ℝ) = 3 * ν ^ 2 * (a + b) * (2 * a + b) := by exact_mod_cast hNreal
    exact f3prime_core_n3 ha hb hν hcpos hc2 hNreal3 z hz_pos hz_R

theorem f3prime_any_prime_contradiction {N : ℕ} (D : CongruentDissection N)
    {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F3PrimeData α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hN : N.Prime) (hN2 : N ≠ 2) : False := by
  obtain ⟨-, hc0, -, -⟩ := cos_alpha_of_TwoPiThree D.model hm
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := c_sq D.model hm
  have hcpos : 0 < c := hc0
  have hNreal : (N : ℝ) = 3 * ν ^ 2 * (a + b) * (2 * a + b) :=
    F3prime_area_formula D hm ht ha hb hν
  obtain ⟨Mα, Mβ, hpar_α, hpar_β, hflux_α, hflux_β⟩ := Paper.cor_int D hα hm
  have hW_α := Row8.lemmaW_F3prime_alpha D.target hα ht
  have hW_β := Row8.lemmaW_F3prime_beta D.target hα ht
  have hfact_α := F3prime_factor_alpha ν hc2
  have hfact_β := F3prime_factor_beta ν hc2
  have hdiv_α : 0 < c + a - b := divisor_alpha_pos hc2 ha hb hcpos
  have hdiv_β : 0 < c + b - a := divisor_beta_pos hc2 ha hb hcpos
  have hN_odd : ¬ (2 : ℤ) ∣ (N : ℤ) := fun hdvd => by
    have : N = 2 := (hN.eq_one_or_self_of_dvd 2 (by exact_mod_cast hdvd)).resolve_left
      (by omega) |>.symm
    exact hN2 this
  have hMα_odd : ¬ (2 : ℤ) ∣ Mα := fun h => hN_odd (by
    have := Int.dvd_sub hpar_α h; simp at this; exact this)
  have hMβ_odd : ¬ (2 : ℤ) ∣ Mβ := fun h => hN_odd (by
    have := Int.dvd_sub hpar_β h; simp at this; exact this)
  have hsum_even : (2 : ℤ) ∣ Mα + Mβ := by omega
  have hdiff_even : (2 : ℤ) ∣ Mβ - Mα := by omega
  rcases hW_α with hα_pos | hα_neg <;> rcases hW_β with hβ_pos | hβ_neg
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b)) :=
      hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b)) :=
      hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = -(ν * (c + a + 2 * b)) :=
      mul_right_cancel₀ hdiv_α.ne' (by linear_combination hMα_R.trans hfact_α)
    have hMβ_val : (Mβ : ℝ) = ν * (c - a - 2 * b) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans hfact_β)
    have h2s : 2 * (ν * (a + 2 * b)) = -((Mα : ℝ) + Mβ) := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨p, hp⟩ := hsum_even
    obtain ⟨q, hq⟩ := hdiff_even
    have hs_R : (-p : ℝ) = ν * (a + 2 * b) := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2s]
    have hz_R : (q : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2z]
    have hs_pos : 0 < -p := by
      exact_mod_cast (show (0 : ℝ) < -p by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < q := by
      exact_mod_cast (show (0 : ℝ) < q by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3prime_core_any hN hN2 ha hb hν hcpos hc2 hNreal (-p) hs_pos
      (by exact_mod_cast hs_R) q hz_pos (by exact_mod_cast hz_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b)) :=
      hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b))) :=
      hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = -(ν * (c + a + 2 * b)) :=
      mul_right_cancel₀ hdiv_α.ne' (by linear_combination hMα_R.trans hfact_α)
    have hMβ_val : (Mβ : ℝ) = -(ν * (c - a - 2 * b)) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans (by linear_combination -hfact_β))
    have h2s : 2 * (ν * (a + 2 * b)) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = -((Mα : ℝ) + Mβ) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨q, hq⟩ := hdiff_even
    obtain ⟨p, hp⟩ := hsum_even
    have hs_R : (q : ℝ) = ν * (a + 2 * b) := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2s]
    have hz_R : (-p : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2z]
    have hs_pos : 0 < q := by
      exact_mod_cast (show (0 : ℝ) < q by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < -p := by
      exact_mod_cast (show (0 : ℝ) < -p by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3prime_core_any hN hN2 ha hb hν hcpos hc2 hNreal q hs_pos
      (by exact_mod_cast hs_R) (-p) hz_pos (by exact_mod_cast hz_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b))) :=
      hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b)) :=
      hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = ν * (c + a + 2 * b) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans (by linear_combination -hfact_α))
    have hMβ_val : (Mβ : ℝ) = ν * (c - a - 2 * b) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans hfact_β)
    have h2s : 2 * (ν * (a + 2 * b)) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = (Mα : ℝ) + Mβ := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨q, hq⟩ := hdiff_even
    obtain ⟨p, hp⟩ := hsum_even
    have hs_R : (-q : ℝ) = ν * (a + 2 * b) := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2s]
    have hz_R : (p : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2z]
    have hs_pos : 0 < -q := by
      exact_mod_cast (show (0 : ℝ) < -q by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < p := by
      exact_mod_cast (show (0 : ℝ) < p by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3prime_core_any hN hN2 ha hb hν hcpos hc2 hNreal (-q) hs_pos
      (by exact_mod_cast hs_R) p hz_pos (by exact_mod_cast hz_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b))) :=
      hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b))) :=
      hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = ν * (c + a + 2 * b) :=
      mul_right_cancel₀ hdiv_α.ne' (hMα_R.trans (by linear_combination -hfact_α))
    have hMβ_val : (Mβ : ℝ) = -(ν * (c - a - 2 * b)) :=
      mul_right_cancel₀ hdiv_β.ne' (hMβ_R.trans (by linear_combination -hfact_β))
    have h2s : 2 * (ν * (a + 2 * b)) = (Mα : ℝ) + Mβ := by rw [hMα_val, hMβ_val]; ring
    have h2z : 2 * (ν * c) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨p, hp⟩ := hsum_even
    obtain ⟨q, hq⟩ := hdiff_even
    have hs_R : (p : ℝ) = ν * (a + 2 * b) := by
      have : (Mα + Mβ : ℝ) = 2 * p := by exact_mod_cast hp
      linarith [h2s]
    have hz_R : (-q : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * q := by exact_mod_cast hq
      linarith [h2z]
    have hs_pos : 0 < p := by
      exact_mod_cast (show (0 : ℝ) < p by rw [hs_R]; exact mul_pos hν (by linarith))
    have hz_pos : 0 < -q := by
      exact_mod_cast (show (0 : ℝ) < -q by rw [hz_R]; exact mul_pos hν hcpos)
    exact f3prime_core_any hN hN2 ha hb hν hcpos hc2 hNreal p hs_pos
      (by exact_mod_cast hs_R) (-q) hz_pos (by exact_mod_cast hz_R)

end Erdos634.Draft.R8F3PrimeContradiction
end PackMod_55_02

section PackMod_55_03
open scoped Classical

namespace Erdos634.Draft.ISUCore

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional

private lemma twoPiThreeData_swap {T : Tri} {α a b c : ℝ}
    (h : T.TwoPiThreeData α a b c) :
    T.TwoPiThreeData (Real.pi / 3 - α) b a c := by
  obtain ⟨σ, h0, ha, h1, hb, h2, hc⟩ := h
  refine ⟨σ * Equiv.swap 0 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact h1
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact hb
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]; rw [h0]; ring
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]; exact ha
  · simp only [Equiv.Perm.mul_apply]
    have : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    rw [this]; exact h2
  · simp only [Equiv.Perm.mul_apply]
    have : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    rw [this]; exact hc

private lemma irrPi_beta {α : ℝ} (h : IrrPi α) : IrrPi (Real.pi / 3 - α) :=
  fun ⟨r, hr⟩ => h ⟨1 / 3 - r, by push_cast at hr ⊢; linarith⟩

private lemma rat_den_eq (q r : ℚ) (heq : r ^ 2 = q ^ 2 + q + 1) : q.den = r.den := by
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hrd_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  
  have hint : (r.num : ℤ) ^ 2 * (q.den : ℤ) ^ 2 =
      ((q.num : ℤ) ^ 2 + q.num * q.den + (q.den : ℤ) ^ 2) * (r.den : ℤ) ^ 2 := by
    have hq : (q : ℚ) = q.num / q.den := q.num_div_den.symm
    have hr : (r : ℚ) = r.num / r.den := r.num_div_den.symm
    have key := heq
    rw [hq, hr] at key
    have h : (r.num : ℚ) ^ 2 * q.den ^ 2 =
        (q.num ^ 2 + q.num * q.den + q.den ^ 2) * r.den ^ 2 := by
      field_simp [hqd_ne, hrd_ne] at key ⊢
      linarith
    exact_mod_cast h
  
  have hrd_dvd : r.den ∣ q.den := by
    have hdvd : (r.den : ℤ) ^ 2 ∣ (r.num : ℤ) ^ 2 * (q.den : ℤ) ^ 2 :=
      ⟨(q.num : ℤ)^2 + q.num * q.den + (q.den : ℤ)^2, by linear_combination hint⟩
    have hrcop2 : IsCoprime ((r.den : ℤ) ^ 2) ((r.num : ℤ) ^ 2) :=
      (Rat.isCoprime_num_den r).symm.pow_left.pow_right
    have h2 : (r.den : ℤ) ^ 2 ∣ (q.den : ℤ) ^ 2 :=
      hrcop2.dvd_of_dvd_mul_left hdvd
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp (by exact_mod_cast h2)
  
  have hqd_dvd : q.den ∣ r.den := by
    have hdvd2 : (q.den : ℤ) ^ 2 ∣
        ((q.num : ℤ) ^ 2 + q.num * q.den + (q.den : ℤ) ^ 2) * (r.den : ℤ) ^ 2 :=
      ⟨(r.num : ℤ) ^ 2, by linear_combination -hint⟩
    have hcop : IsCoprime (q.den : ℤ) ((q.num : ℤ) ^ 2 + q.num * q.den + (q.den : ℤ) ^ 2) := by
      have h : IsCoprime (q.den : ℤ) ((q.num : ℤ) ^ 2) :=
        (Rat.isCoprime_num_den q).symm.pow_right
      have h2 : IsCoprime (q.den : ℤ) ((q.num : ℤ) ^ 2 + (q.den : ℤ) * (q.num + q.den)) :=
        h.add_mul_left_right _
      rwa [show (q.num : ℤ) ^ 2 + (q.den : ℤ) * (q.num + q.den) =
               q.num ^ 2 + q.num * q.den + q.den ^ 2 from by ring] at h2
    have h2 : (q.den : ℤ) ^ 2 ∣ (r.den : ℤ) ^ 2 :=
      hcop.pow_left.dvd_of_dvd_mul_left hdvd2
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp (by exact_mod_cast h2)
  exact (Nat.dvd_antisymm hrd_dvd hqd_dvd).symm

set_option maxHeartbeats 800000 in
private lemma thmIso_arith_bridge
    (N : ℕ) (hN_prime : N.Prime)
    (a b c μ : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hμ : 0 < μ)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (harea : (N : ℝ) * b = μ ^ 2 * (a + 2 * b))
    (nA nB : ℤ)
    (hA : (nA : ℝ) = (μ / b) * (c - a - b))
    (hB : (nB : ℝ) = (μ / b) * (c + a + b)) :
    False := by
  have hP_ne : μ / b ≠ 0 := (div_pos hμ hb).ne'
  
  obtain ⟨q, r, haq, hcr⟩ :=
    Erdos634.Rationality.tile_rational a b c (μ/b) hc2 hb.ne' hP_ne (by positivity) N nA nB
      (by push_cast; field_simp [hb.ne']; linarith [harea])
      (by push_cast; linarith [hA])
      (by push_cast; linarith [hB])
  
  have hrq_sq : r ^ 2 = q ^ 2 + q + 1 := by
    have hb2 : (b : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
    have key : ((r : ℝ) ^ 2 - ((q : ℝ) ^ 2 + q + 1)) * b ^ 2 = 0 := by
      push_cast [haq, hcr] at hc2 ⊢; nlinarith
    have := (mul_eq_zero.mp key).resolve_right hb2
    exact_mod_cast sub_eq_zero.mp this
  
  have hden_eq : q.den = r.den := rat_den_eq q r hrq_sq
  
  set a₀ : ℤ := q.num
  set b₀ : ℤ := (q.den : ℤ)
  set c₀ : ℤ := r.num
  have hb0_pos : 0 < b₀ := by simp only [b₀]; exact_mod_cast q.pos
  have ha0_pos : 0 < a₀ := by
    have hq_pos : 0 < (q : ℚ) := by
      have : 0 < (q : ℝ) := by
        have hqb : (q : ℝ) * b = a := haq.symm
        exact (mul_pos_iff.mp (show 0 < q * b by rw [hqb]; exact ha)).resolve_right
          (fun ⟨_, hh⟩ => absurd hh (not_lt.mpr hb.le)) |>.1
      exact_mod_cast this
    exact_mod_cast Rat.num_pos.mpr hq_pos
  have hc0_pos : 0 < c₀ := by
    have hr_pos : 0 < (r : ℚ) := by
      have : 0 < (r : ℝ) := by
        have hrb : (r : ℝ) * b = c := hcr.symm
        exact (mul_pos_iff.mp (show 0 < r * b by rw [hrb]; exact hc)).resolve_right
          (fun ⟨_, hh⟩ => absurd hh (not_lt.mpr hb.le)) |>.1
      exact_mod_cast this
    exact_mod_cast Rat.num_pos.mpr hr_pos
  
  have hc0_sq : c₀ ^ 2 = a₀ ^ 2 + a₀ * b₀ + b₀ ^ 2 := by
    have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have h_rat : (r.num : ℚ) ^ 2 =
        (q.num : ℚ) ^ 2 + (q.num : ℚ) * q.den + (q.den : ℚ) ^ 2 := by
      have h := hrq_sq
      rw [show (q : ℚ) = q.num / q.den from q.num_div_den.symm,
          show (r : ℚ) = r.num / r.den from r.num_div_den.symm, ← hden_eq] at h
      field_simp [hqd_ne] at h
      linarith
    exact_mod_cast h_rat
  have hcop_ab : IsCoprime a₀ b₀ := Rat.isCoprime_num_den q
  have hcop_b_a2b : IsCoprime b₀ (a₀ + 2 * b₀) := hcop_ab.symm.add_mul_right_right 2
  
  have hcop_ac : IsCoprime a₀ c₀ := by
    
    rw [← IsCoprime.pow_right_iff (by norm_num : 0 < 2)]
    rw [show c₀ ^ 2 = b₀ ^ 2 + a₀ * (a₀ + b₀) from by linarith [hc0_sq]]
    exact hcop_ab.pow_right.add_mul_left_right (a₀ + b₀)
  
  have hb0_r : (b₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0_pos.ne'
  
  have hqnd : (q : ℝ) * q.den = q.num := by
    have : (q : ℚ) * q.den = q.num := by
      nth_rw 1 [q.num_div_den.symm]; field_simp [Nat.cast_ne_zero.mpr q.pos.ne']
    exact_mod_cast this
  have hrnd : (r : ℝ) * q.den = r.num := by
    have h : (r : ℝ) * r.den = r.num := by
      have : (r : ℚ) * r.den = r.num := by
        nth_rw 1 [r.num_div_den.symm]; field_simp [Nat.cast_ne_zero.mpr r.pos.ne']
      exact_mod_cast this
    have hd : (q.den : ℝ) = r.den := by exact_mod_cast hden_eq
    rw [← hd] at h; exact h
  
  have hcab_real : μ * ((c₀ - a₀ - b₀ : ℤ) : ℝ) = ((nA * b₀ : ℤ) : ℝ) := by
    push_cast
    have hAb : (nA : ℝ) * b = μ * (c - a - b) := by rw [hA]; field_simp [hb.ne']
    have h1 : μ * ((r.num : ℝ) - q.num - q.den) * b = μ * (c - a - b) * q.den := by
      rw [hcr, haq, ← hrnd, ← hqnd]; ring
    apply mul_right_cancel₀ hb.ne'
    linear_combination h1 - (q.den : ℝ) * hAb
  
  have hcab2_real : μ * ((c₀ + a₀ + b₀ : ℤ) : ℝ) = ((nB * b₀ : ℤ) : ℝ) := by
    push_cast
    have hBb : (nB : ℝ) * b = μ * (c + a + b) := by rw [hB]; field_simp [hb.ne']
    have h1 : μ * ((r.num : ℝ) + q.num + q.den) * b = μ * (c + a + b) * q.den := by
      rw [hcr, haq, ← hrnd, ← hqnd]; ring
    apply mul_right_cancel₀ hb.ne'
    linear_combination h1 - (q.den : ℝ) * hBb
  
  have ha_eq : (a : ℝ) = a₀ / b₀ * b := by
    simp only [a₀, b₀]; push_cast
    rw [← show (q : ℝ) = q.num / q.den from by exact_mod_cast q.num_div_den.symm]
    exact haq
  
  have hd_ne : (c₀ - a₀ - b₀ : ℤ) ≠ 0 := by
    intro h0
    have hcab0_zero := hcab_real
    rw [show ((c₀ - a₀ - b₀ : ℤ) : ℝ) = 0 from by exact_mod_cast h0, mul_zero] at hcab0_zero
    have hnA : nA = 0 := by
      have : (nA * b₀ : ℤ) = 0 := by exact_mod_cast hcab0_zero.symm
      exact (mul_eq_zero.mp this).resolve_right hb0_pos.ne'
    have hcab0 : c = a + b := by
      have hnA_r : (nA : ℝ) = 0 := by exact_mod_cast hnA
      have hmcab : (μ / b) * (c - a - b) = 0 := by linarith [hA, hnA_r]
      rcases mul_eq_zero.mp hmcab with h | h
      · exact absurd h hP_ne
      · linarith
    have hc2' := hc2; rw [hcab0] at hc2'
    nlinarith [hc2', mul_pos ha hb]
  let qμ : ℚ := (nA * b₀ : ℤ) / ((c₀ - a₀ - b₀ : ℤ) : ℚ)
  have hqmu_eq : μ = qμ := by
    have hd_r : ((c₀ - a₀ - b₀ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hd_ne
    rw [show (qμ : ℝ) = ((nA * b₀ : ℤ) : ℝ) / ((c₀ - a₀ - b₀ : ℤ) : ℝ) from by simp [qμ]]
    rw [eq_comm, div_eq_iff hd_r]
    linarith [hcab_real]
  have h2mu2 : 2 * μ ^ 2 = (N : ℝ) + nA * nB := by
    have hprod : μ ^ 2 * ((c₀ - a₀ - b₀ : ℤ) : ℝ) * ((c₀ + a₀ + b₀ : ℤ) : ℝ) =
        (nA : ℝ) * nB * (b₀ : ℝ) ^ 2 := by
      have h1 : μ * ((c₀ - a₀ - b₀ : ℤ) : ℝ) = (nA : ℝ) * b₀ := by
        have := hcab_real; push_cast at this ⊢; linarith
      have h2 : μ * ((c₀ + a₀ + b₀ : ℤ) : ℝ) = (nB : ℝ) * b₀ := by
        have := hcab2_real; push_cast at this ⊢; linarith
      calc μ ^ 2 * ((c₀ - a₀ - b₀ : ℤ) : ℝ) * ((c₀ + a₀ + b₀ : ℤ) : ℝ)
          = μ * ((c₀ - a₀ - b₀ : ℤ) : ℝ) * (μ * ((c₀ + a₀ + b₀ : ℤ) : ℝ)) := by ring
        _ = (nA : ℝ) * b₀ * ((nB : ℝ) * b₀) := by rw [h1, h2]
        _ = nA * nB * b₀ ^ 2 := by ring
    have hident : ((c₀ - a₀ - b₀ : ℤ) : ℝ) * ((c₀ + a₀ + b₀ : ℤ) : ℝ) =
        -(a₀ : ℝ) * b₀ := by
      have hc0_sq_r : ((c₀ : ℤ) : ℝ) ^ 2 = (a₀ : ℝ) ^ 2 + (a₀ : ℝ) * b₀ + (b₀ : ℝ) ^ 2 :=
        by exact_mod_cast hc0_sq
      push_cast; nlinarith [hc0_sq_r]
    have hprod_fac : μ ^ 2 * (-(a₀ : ℝ) * b₀) = (nA : ℝ) * nB * b₀ ^ 2 :=
      calc μ ^ 2 * (-(a₀ : ℝ) * b₀)
          = μ ^ 2 * (((c₀-a₀-b₀:ℤ):ℝ) * ((c₀+a₀+b₀:ℤ):ℝ)) := by rw [hident]
        _ = μ ^ 2 * ((c₀-a₀-b₀:ℤ):ℝ) * ((c₀+a₀+b₀:ℤ):ℝ) := by ring
        _ = (nA : ℝ) * nB * b₀ ^ 2 := hprod
    have harea_sc : μ ^ 2 * ((a₀ : ℝ) + 2 * b₀) = (N : ℝ) * b₀ := by
      apply mul_right_cancel₀ hb.ne'
      calc μ ^ 2 * ((a₀ : ℝ) + 2 * b₀) * b
          = μ ^ 2 * (a₀ / b₀ * b + 2 * b) * b₀ := by field_simp [hb0_r]
        _ = μ ^ 2 * (a + 2 * b) * b₀ := by rw [ha_eq]
        _ = N * b * b₀ := by rw [harea]
        _ = N * b₀ * b := by ring
    have h2b : 2 * μ ^ 2 * b₀ ^ 2 = ((N : ℝ) + nA * nB) * b₀ ^ 2 := by
      
      have key : μ ^ 2 * ((a₀ : ℝ) + 2 * b₀) * b₀ = (N : ℝ) * b₀ ^ 2 := by
        rw [show μ ^ 2 * ((a₀ : ℝ) + 2 * b₀) * b₀ =
              (μ ^ 2 * ((a₀ : ℝ) + 2 * b₀)) * b₀ from by ring, harea_sc]; ring
      
      have h1 : μ ^ 2 * (a₀ : ℝ) * b₀ + 2 * μ ^ 2 * b₀ ^ 2 = (N : ℝ) * b₀ ^ 2 := by
        linarith [show μ^2*((a₀:ℝ)+2*b₀)*b₀ = μ^2*(a₀:ℝ)*b₀ + 2*μ^2*b₀^2 from by ring, key]
      
      have h2 : μ ^ 2 * (a₀ : ℝ) * b₀ = -((nA : ℝ) * nB * b₀ ^ 2) := by
        linarith [show μ^2*(-(a₀:ℝ)*b₀) = -(μ^2*(a₀:ℝ)*b₀) from by ring, hprod_fac]
      linarith [h1, h2]
    exact mul_right_cancel₀ (pow_ne_zero 2 hb0_r) (by linarith [h2b])
  have hden1 : qμ.den = 1 := by
    have h2q2 : 2 * qμ ^ 2 = ((N : ℤ) + nA * nB : ℤ) := by
      have : (2 * qμ ^ 2 : ℝ) = (((N : ℤ) + nA * nB : ℤ) : ℝ) := by
        push_cast; rw [← hqmu_eq]; linarith [h2mu2]
      exact_mod_cast this
    have hd_ne' : (qμ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr qμ.pos.ne'
    have hint_int : 2 * (qμ.num : ℤ) ^ 2 = (qμ.den : ℤ) ^ 2 * ((N : ℤ) + nA * nB) := by
      have h2q2' := h2q2
      rw [show (qμ : ℚ) = (qμ.num : ℚ) / qμ.den from qμ.num_div_den.symm] at h2q2'
      field_simp [hd_ne'] at h2q2'
      exact_mod_cast h2q2'
    have hdvd : (qμ.den : ℤ) ^ 2 ∣ 2 * qμ.num ^ 2 := by
      rw [hint_int]; exact dvd_mul_right _ _
    have hcop_pow : IsCoprime ((qμ.den : ℤ) ^ 2) ((qμ.num : ℤ) ^ 2) :=
      (Rat.isCoprime_num_den qμ).symm.pow_left.pow_right
    have hdvd2 : (qμ.den : ℤ) ^ 2 ∣ 2 :=
      hcop_pow.dvd_of_dvd_mul_left (by rwa [mul_comm] at hdvd)
    have hd_le : (qμ.den : ℤ) ^ 2 ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
    have hd_le1 : qμ.den ≤ 1 := by
      have hd_int : (0 : ℤ) < qμ.den := by exact_mod_cast qμ.pos
      have : (qμ.den : ℤ) ≤ 1 := by nlinarith [sq_nonneg ((qμ.den : ℤ) - 1), hd_le]
      exact_mod_cast this
    exact Nat.le_antisymm hd_le1 qμ.pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, μ = k :=
    ⟨qμ.num, by
      rw [hqmu_eq]
      have hqnum_eq : (qμ.num : ℚ) = qμ := by
        nth_rw 2 [← qμ.num_div_den]; rw [hden1, Nat.cast_one, div_one]
      exact_mod_cast hqnum_eq.symm⟩
  have hk_pos : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by rw [← hk]; exact hμ)
  
  have harea_int : b₀ * (N : ℤ) = k ^ 2 * (a₀ + 2 * b₀) := by
    have h_r : (b₀ : ℝ) * N = k ^ 2 * (a₀ + 2 * b₀) := by
      rw [hk] at harea
      apply mul_right_cancel₀ hb.ne'
      calc (b₀ : ℝ) * N * b
          = N * b * b₀ := by ring
        _ = k ^ 2 * (a + 2 * b) * b₀ := by rw [harea]
        _ = k ^ 2 * (a₀ / b₀ * b + 2 * b) * b₀ := by rw [ha_eq]
        _ = k ^ 2 * (a₀ + 2 * b₀) * b := by field_simp [hb0_r]
    exact_mod_cast h_r
  have ha2b_ge3 : 3 ≤ a₀ + 2 * b₀ := by linarith [ha0_pos, hb0_pos]
  obtain ⟨hksq, _⟩ := Row9.k_sq_eq_b a₀ b₀ k N hN_prime ha2b_ge3 hcop_b_a2b
    (by linarith [harea_int])
  
  have hkM : k * nA = c₀ - a₀ - b₀ := by
    have h_int : k * (c₀ - a₀ - b₀) = nA * k ^ 2 := by
      have h_real : (k : ℝ) * ((c₀ - a₀ - b₀ : ℤ) : ℝ) = ((nA * b₀ : ℤ) : ℝ) := by
        rw [← hk]; exact hcab_real
      have this_int := by exact_mod_cast h_real
      linear_combination this_int - nA * hksq
    exact Int.eq_of_mul_eq_mul_left hk_pos.ne' (by linear_combination -h_int)
  
  exact Row9.iso_arith_core a₀ b₀ c₀ k nA N
    ha0_pos hb0_pos hc0_pos hk_pos hc0_sq hcop_ac hN_prime ha2b_ge3 hcop_b_a2b
    (by linarith [harea_int]) hkM

private lemma twoPiThree_c_sq' {T : Tri} {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha', -, hb', hγ, hc'⟩ := h
  have hlc := T.lawCos_perm σ
  rw [ha', hb', hc', hγ, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
  linarith

set_option maxHeartbeats 800000 in
theorem thmIsoCore : ∀ (N : ℕ) (D : CongruentDissection N), N.Prime →
    ∀ α a b c : ℝ, IrrPi α → D.model.TwoPiThreeData α a b c → IsoTP D α → False := by
  intro N D hN_prime α a b c hα hm hisoTP
  obtain ⟨_, hc, ha, hb⟩ := cos_alpha_of_TwoPiThree D.model hm
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := twoPiThree_c_sq' hm
  obtain ⟨hiso_α, hiso_β⟩ := Row9.iso_closed_forms a b c hc2
  obtain ⟨hcamb_pos, hcbma_pos, Mα, Mβ, hMα_raw, hMβ_raw, -, -, -⟩ :=
    Paper.cor_int_at D hα hm 0
  change (Mα : ℝ) = D.target.flux (fAlpha α hα).weight / (c+a-b) at hMα_raw
  change (Mβ : ℝ) = D.target.flux (fBeta α hα).weight / (c+b-a) at hMβ_raw
  
  have hA_eq : ∀ μ : ℝ, 0 < μ →
      D.target.flux (fAlpha α hα).weight = μ*(a+2*b-2*c) →
      (Mα : ℝ) = (μ/b)*(c-a-b) := fun μ _ sgn => by
    rw [hMα_raw, sgn]; field_simp [hcamb_pos.ne', hb.ne']; linear_combination -hiso_α
  have hA_neg : ∀ μ : ℝ, 0 < μ →
      D.target.flux (fAlpha α hα).weight = -(μ*(a+2*b-2*c)) →
      ((-Mα : ℤ) : ℝ) = (μ/b)*(c-a-b) := fun μ _ sgn => by
    push_cast
    have hgoal : -(Mα : ℝ) = μ*(a+2*b-2*c) / (c+a-b) := by rw [hMα_raw, sgn]; ring
    rw [hgoal]; field_simp [hcamb_pos.ne', hb.ne']; linear_combination -hiso_α
  have hB_eq : ∀ μ : ℝ, 0 < μ →
      D.target.flux (fBeta α hα).weight = μ*(a+2*b+2*c) →
      (Mβ : ℝ) = (μ/b)*(c+a+b) := fun μ _ sgn => by
    rw [hMβ_raw, sgn]; field_simp [hcbma_pos.ne', hb.ne']; linear_combination -hiso_β
  have hB_neg : ∀ μ : ℝ, 0 < μ →
      D.target.flux (fBeta α hα).weight = -(μ*(a+2*b+2*c)) →
      ((-Mβ : ℤ) : ℝ) = (μ/b)*(c+a+b) := fun μ _ sgn => by
    push_cast
    have hgoal : -(Mβ : ℝ) = μ*(a+2*b+2*c) / (c+b-a) := by rw [hMβ_raw, sgn]; ring
    rw [hgoal]; field_simp [hcbma_pos.ne', hb.ne']; linear_combination -hiso_β
  rcases hisoTP with htgt | htgt
  
  · obtain ⟨μ, hμ, hbase⟩ := base_alpha_of_isoTP D hm htgt
    have harea := Erdos634.Draft.ThmIso.base_alpha_area_identity D hm hbase ha hb hμ
    obtain hcf_α | hcf_α := Row9.lemmaCF_alpha D.target hα hbase <;>
    obtain hcf_β | hcf_β := Row9.lemmaCF_beta D.target hα hbase
    · exact thmIso_arith_bridge N hN_prime a b c μ ha hb hc hμ hc2 harea Mα Mβ
        (hA_eq μ hμ hcf_α) (hB_eq μ hμ hcf_β)
    · exact thmIso_arith_bridge N hN_prime a b c μ ha hb hc hμ hc2 harea Mα (-Mβ)
        (hA_eq μ hμ hcf_α) (hB_neg μ hμ hcf_β)
    · exact thmIso_arith_bridge N hN_prime a b c μ ha hb hc hμ hc2 harea (-Mα) Mβ
        (hA_neg μ hμ hcf_α) (hB_eq μ hμ hcf_β)
    · exact thmIso_arith_bridge N hN_prime a b c μ ha hb hc hμ hc2 harea (-Mα) (-Mβ)
        (hA_neg μ hμ hcf_α) (hB_neg μ hμ hcf_β)
  
  · have hm' := twoPiThreeData_swap hm
    have hα' := irrPi_beta hα
    have htgt' : TgtAngles D (Real.pi/3-α) (Real.pi/3-α)
        ((Real.pi/3-α) + 3*(Real.pi/3-(Real.pi/3-α))) := by convert htgt using 2; ring
    obtain ⟨μ, hμ, hbase⟩ := base_alpha_of_isoTP D hm' htgt'
    have hc2' : c ^ 2 = b ^ 2 + b * a + a ^ 2 := by linarith [hc2, mul_comm a b]
    have harea := Erdos634.Draft.ThmIso.base_alpha_area_identity D hm' hbase hb ha hμ
    obtain ⟨hiso_α', hiso_β'⟩ := Row9.iso_closed_forms b a c hc2'
    obtain ⟨hcamb_pos', hcbma_pos', Mα', Mβ', hMα_raw', hMβ_raw', -, -, -⟩ :=
      Paper.cor_int_at D hα' hm' 0
    change (Mα' : ℝ) = D.target.flux (fAlpha (Real.pi/3-α) hα').weight / (c+b-a) at hMα_raw'
    change (Mβ' : ℝ) = D.target.flux (fBeta (Real.pi/3-α) hα').weight / (c+a-b) at hMβ_raw'
    have hA_eq' : ∀ μ : ℝ, 0 < μ →
        D.target.flux (fAlpha (Real.pi/3-α) hα').weight = μ*(b+2*a-2*c) →
        (Mα' : ℝ) = (μ/a)*(c-b-a) := fun μ _ sgn => by
      rw [hMα_raw', sgn]; field_simp [hcamb_pos'.ne', ha.ne']; linear_combination -hiso_α'
    have hA_neg' : ∀ μ : ℝ, 0 < μ →
        D.target.flux (fAlpha (Real.pi/3-α) hα').weight = -(μ*(b+2*a-2*c)) →
        ((-Mα' : ℤ) : ℝ) = (μ/a)*(c-b-a) := fun μ _ sgn => by
      push_cast
      have hgoal : -(Mα' : ℝ) = μ*(b+2*a-2*c) / (c+b-a) := by rw [hMα_raw', sgn]; ring
      rw [hgoal]; field_simp [hcamb_pos'.ne', ha.ne']; linear_combination -hiso_α'
    have hB_eq' : ∀ μ : ℝ, 0 < μ →
        D.target.flux (fBeta (Real.pi/3-α) hα').weight = μ*(b+2*a+2*c) →
        (Mβ' : ℝ) = (μ/a)*(c+b+a) := fun μ _ sgn => by
      rw [hMβ_raw', sgn]; field_simp [hcbma_pos'.ne', ha.ne']; linear_combination -hiso_β'
    have hB_neg' : ∀ μ : ℝ, 0 < μ →
        D.target.flux (fBeta (Real.pi/3-α) hα').weight = -(μ*(b+2*a+2*c)) →
        ((-Mβ' : ℤ) : ℝ) = (μ/a)*(c+b+a) := fun μ _ sgn => by
      push_cast
      have hgoal : -(Mβ' : ℝ) = μ*(b+2*a+2*c) / (c+a-b) := by rw [hMβ_raw', sgn]; ring
      rw [hgoal]; field_simp [hcbma_pos'.ne', ha.ne']; linear_combination -hiso_β'
    obtain hcf_α | hcf_α := Row9.lemmaCF_alpha D.target hα' hbase <;>
    obtain hcf_β | hcf_β := Row9.lemmaCF_beta D.target hα' hbase
    · exact thmIso_arith_bridge N hN_prime b a c μ hb ha hc hμ hc2' harea Mα' Mβ'
        (hA_eq' μ hμ hcf_α) (hB_eq' μ hμ hcf_β)
    · exact thmIso_arith_bridge N hN_prime b a c μ hb ha hc hμ hc2' harea Mα' (-Mβ')
        (hA_eq' μ hμ hcf_α) (hB_neg' μ hμ hcf_β)
    · exact thmIso_arith_bridge N hN_prime b a c μ hb ha hc hμ hc2' harea (-Mα') Mβ'
        (hA_neg' μ hμ hcf_α) (hB_eq' μ hμ hcf_β)
    · exact thmIso_arith_bridge N hN_prime b a c μ hb ha hc hμ hc2' harea (-Mα') (-Mβ')
        (hA_neg' μ hμ hcf_α) (hB_neg' μ hμ hcf_β)

end Erdos634.Draft.ISUCore
end PackMod_55_03

section PackMod_55_04
open scoped Classical

namespace Erdos634.Draft.ThmIsoFull

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional

private lemma twoPiThreeData_swap {T : Tri} {α a b c : ℝ}
    (h : T.TwoPiThreeData α a b c) :
    T.TwoPiThreeData (Real.pi / 3 - α) b a c := by
  obtain ⟨σ, h0, ha, h1, hb, h2, hc⟩ := h
  refine ⟨σ * Equiv.swap 0 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact h1
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact hb
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]; rw [h0]; ring
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]; exact ha
  · simp only [Equiv.Perm.mul_apply]
    have : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    rw [this]; exact h2
  · simp only [Equiv.Perm.mul_apply]
    have : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    rw [this]; exact hc

private lemma irrPi_beta {α : ℝ} (h : IrrPi α) : IrrPi (Real.pi / 3 - α) :=
  fun ⟨r, hr⟩ => h ⟨1 / 3 - r, by push_cast at hr ⊢; linarith⟩

private lemma rat_den_eq (q r : ℚ) (heq : r ^ 2 = q ^ 2 + q + 1) : q.den = r.den := by
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hrd_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  
  have hint : (r.num : ℤ) ^ 2 * (q.den : ℤ) ^ 2 =
      ((q.num : ℤ) ^ 2 + q.num * q.den + (q.den : ℤ) ^ 2) * (r.den : ℤ) ^ 2 := by
    have hq : (q : ℚ) = q.num / q.den := q.num_div_den.symm
    have hr : (r : ℚ) = r.num / r.den := r.num_div_den.symm
    have key := heq
    rw [hq, hr] at key
    have h : (r.num : ℚ) ^ 2 * q.den ^ 2 =
        (q.num ^ 2 + q.num * q.den + q.den ^ 2) * r.den ^ 2 := by
      field_simp [hqd_ne, hrd_ne] at key ⊢
      linarith
    exact_mod_cast h
  
  have hrd_dvd : r.den ∣ q.den := by
    have hdvd : (r.den : ℤ) ^ 2 ∣ (r.num : ℤ) ^ 2 * (q.den : ℤ) ^ 2 :=
      ⟨(q.num : ℤ)^2 + q.num * q.den + (q.den : ℤ)^2, by linear_combination hint⟩
    have hrcop2 : IsCoprime ((r.den : ℤ) ^ 2) ((r.num : ℤ) ^ 2) :=
      (Rat.isCoprime_num_den r).symm.pow_left.pow_right
    have h2 : (r.den : ℤ) ^ 2 ∣ (q.den : ℤ) ^ 2 :=
      hrcop2.dvd_of_dvd_mul_left hdvd
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp (by exact_mod_cast h2)
  
  have hqd_dvd : q.den ∣ r.den := by
    have hdvd2 : (q.den : ℤ) ^ 2 ∣
        ((q.num : ℤ) ^ 2 + q.num * q.den + (q.den : ℤ) ^ 2) * (r.den : ℤ) ^ 2 :=
      ⟨(r.num : ℤ) ^ 2, by linear_combination -hint⟩
    have hcop : IsCoprime (q.den : ℤ) ((q.num : ℤ) ^ 2 + q.num * q.den + (q.den : ℤ) ^ 2) := by
      have h : IsCoprime (q.den : ℤ) ((q.num : ℤ) ^ 2) :=
        (Rat.isCoprime_num_den q).symm.pow_right
      have h2 : IsCoprime (q.den : ℤ) ((q.num : ℤ) ^ 2 + (q.den : ℤ) * (q.num + q.den)) :=
        h.add_mul_left_right _
      rwa [show (q.num : ℤ) ^ 2 + (q.den : ℤ) * (q.num + q.den) =
               q.num ^ 2 + q.num * q.den + q.den ^ 2 from by ring] at h2
    have h2 : (q.den : ℤ) ^ 2 ∣ (r.den : ℤ) ^ 2 :=
      hcop.pow_left.dvd_of_dvd_mul_left hdvd2
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp (by exact_mod_cast h2)
  exact (Nat.dvd_antisymm hrd_dvd hqd_dvd).symm

set_option maxHeartbeats 800000 in
private lemma thmIso_arith_bridge
    (N : ℕ) (hN_prime : N.Prime) (hN3 : 3 < N)
    (a b c μ : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hμ : 0 < μ)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (harea : (N : ℝ) * b = μ ^ 2 * (a + 2 * b))
    (nA nB : ℤ)
    (hA : (nA : ℝ) = (μ / b) * (c - a - b))
    (hB : (nB : ℝ) = (μ / b) * (c + a + b)) :
    False := by
  have hP_ne : μ / b ≠ 0 := (div_pos hμ hb).ne'
  
  obtain ⟨q, r, haq, hcr⟩ :=
    Erdos634.Rationality.tile_rational a b c (μ/b) hc2 hb.ne' hP_ne (by positivity) N nA nB
      (by push_cast; field_simp [hb.ne']; linarith [harea])
      (by push_cast; linarith [hA])
      (by push_cast; linarith [hB])
  
  have hrq_sq : r ^ 2 = q ^ 2 + q + 1 := by
    have hb2 : (b : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
    have key : ((r : ℝ) ^ 2 - ((q : ℝ) ^ 2 + q + 1)) * b ^ 2 = 0 := by
      push_cast [haq, hcr] at hc2 ⊢; nlinarith
    have := (mul_eq_zero.mp key).resolve_right hb2
    exact_mod_cast sub_eq_zero.mp this
  
  have hden_eq : q.den = r.den := rat_den_eq q r hrq_sq
  
  set a₀ : ℤ := q.num
  set b₀ : ℤ := (q.den : ℤ)
  set c₀ : ℤ := r.num
  have hb0_pos : 0 < b₀ := by simp only [b₀]; exact_mod_cast q.pos
  have ha0_pos : 0 < a₀ := by
    have hq_pos : 0 < (q : ℚ) := by
      have : 0 < (q : ℝ) := by
        have hqb : (q : ℝ) * b = a := haq.symm
        exact (mul_pos_iff.mp (show 0 < q * b by rw [hqb]; exact ha)).resolve_right
          (fun ⟨_, hh⟩ => absurd hh (not_lt.mpr hb.le)) |>.1
      exact_mod_cast this
    exact_mod_cast Rat.num_pos.mpr hq_pos
  have hc0_pos : 0 < c₀ := by
    have hr_pos : 0 < (r : ℚ) := by
      have : 0 < (r : ℝ) := by
        have hrb : (r : ℝ) * b = c := hcr.symm
        exact (mul_pos_iff.mp (show 0 < r * b by rw [hrb]; exact hc)).resolve_right
          (fun ⟨_, hh⟩ => absurd hh (not_lt.mpr hb.le)) |>.1
      exact_mod_cast this
    exact_mod_cast Rat.num_pos.mpr hr_pos
  
  have hc0_sq : c₀ ^ 2 = a₀ ^ 2 + a₀ * b₀ + b₀ ^ 2 := by
    have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have h_rat : (r.num : ℚ) ^ 2 =
        (q.num : ℚ) ^ 2 + (q.num : ℚ) * q.den + (q.den : ℚ) ^ 2 := by
      have h := hrq_sq
      rw [show (q : ℚ) = q.num / q.den from q.num_div_den.symm,
          show (r : ℚ) = r.num / r.den from r.num_div_den.symm, ← hden_eq] at h
      field_simp [hqd_ne] at h
      linarith
    exact_mod_cast h_rat
  have hcop_ab : IsCoprime a₀ b₀ := Rat.isCoprime_num_den q
  have hcop_b_a2b : IsCoprime b₀ (a₀ + 2 * b₀) := hcop_ab.symm.add_mul_right_right 2
  
  have hcop_ac : IsCoprime a₀ c₀ := by
    
    rw [← IsCoprime.pow_right_iff (by norm_num : 0 < 2)]
    rw [show c₀ ^ 2 = b₀ ^ 2 + a₀ * (a₀ + b₀) from by linarith [hc0_sq]]
    exact hcop_ab.pow_right.add_mul_left_right (a₀ + b₀)
  
  have hb0_r : (b₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0_pos.ne'
  
  have hqnd : (q : ℝ) * q.den = q.num := by
    have : (q : ℚ) * q.den = q.num := by
      nth_rw 1 [q.num_div_den.symm]; field_simp [Nat.cast_ne_zero.mpr q.pos.ne']
    exact_mod_cast this
  have hrnd : (r : ℝ) * q.den = r.num := by
    have h : (r : ℝ) * r.den = r.num := by
      have : (r : ℚ) * r.den = r.num := by
        nth_rw 1 [r.num_div_den.symm]; field_simp [Nat.cast_ne_zero.mpr r.pos.ne']
      exact_mod_cast this
    have hd : (q.den : ℝ) = r.den := by exact_mod_cast hden_eq
    rw [← hd] at h; exact h
  
  have hcab_real : μ * ((c₀ - a₀ - b₀ : ℤ) : ℝ) = ((nA * b₀ : ℤ) : ℝ) := by
    push_cast
    have hAb : (nA : ℝ) * b = μ * (c - a - b) := by rw [hA]; field_simp [hb.ne']
    have h1 : μ * ((r.num : ℝ) - q.num - q.den) * b = μ * (c - a - b) * q.den := by
      rw [hcr, haq, ← hrnd, ← hqnd]; ring
    apply mul_right_cancel₀ hb.ne'
    linear_combination h1 - (q.den : ℝ) * hAb
  
  have hcab2_real : μ * ((c₀ + a₀ + b₀ : ℤ) : ℝ) = ((nB * b₀ : ℤ) : ℝ) := by
    push_cast
    have hBb : (nB : ℝ) * b = μ * (c + a + b) := by rw [hB]; field_simp [hb.ne']
    have h1 : μ * ((r.num : ℝ) + q.num + q.den) * b = μ * (c + a + b) * q.den := by
      rw [hcr, haq, ← hrnd, ← hqnd]; ring
    apply mul_right_cancel₀ hb.ne'
    linear_combination h1 - (q.den : ℝ) * hBb
  
  have ha_eq : (a : ℝ) = a₀ / b₀ * b := by
    simp only [a₀, b₀]; push_cast
    rw [← show (q : ℝ) = q.num / q.den from by exact_mod_cast q.num_div_den.symm]
    exact haq
  
  have hd_ne : (c₀ - a₀ - b₀ : ℤ) ≠ 0 := by
    intro h0
    have hcab0_zero := hcab_real
    rw [show ((c₀ - a₀ - b₀ : ℤ) : ℝ) = 0 from by exact_mod_cast h0, mul_zero] at hcab0_zero
    have hnA : nA = 0 := by
      have : (nA * b₀ : ℤ) = 0 := by exact_mod_cast hcab0_zero.symm
      exact (mul_eq_zero.mp this).resolve_right hb0_pos.ne'
    have hcab0 : c = a + b := by
      have hnA_r : (nA : ℝ) = 0 := by exact_mod_cast hnA
      have hmcab : (μ / b) * (c - a - b) = 0 := by linarith [hA, hnA_r]
      rcases mul_eq_zero.mp hmcab with h | h
      · exact absurd h hP_ne
      · linarith
    have hc2' := hc2; rw [hcab0] at hc2'
    nlinarith [hc2', mul_pos ha hb]
  let qμ : ℚ := (nA * b₀ : ℤ) / ((c₀ - a₀ - b₀ : ℤ) : ℚ)
  have hqmu_eq : μ = qμ := by
    have hd_r : ((c₀ - a₀ - b₀ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hd_ne
    rw [show (qμ : ℝ) = ((nA * b₀ : ℤ) : ℝ) / ((c₀ - a₀ - b₀ : ℤ) : ℝ) from by simp [qμ]]
    rw [eq_comm, div_eq_iff hd_r]
    linarith [hcab_real]
  have h2mu2 : 2 * μ ^ 2 = (N : ℝ) + nA * nB := by
    have hprod : μ ^ 2 * ((c₀ - a₀ - b₀ : ℤ) : ℝ) * ((c₀ + a₀ + b₀ : ℤ) : ℝ) =
        (nA : ℝ) * nB * (b₀ : ℝ) ^ 2 := by
      have h1 : μ * ((c₀ - a₀ - b₀ : ℤ) : ℝ) = (nA : ℝ) * b₀ := by
        have := hcab_real; push_cast at this ⊢; linarith
      have h2 : μ * ((c₀ + a₀ + b₀ : ℤ) : ℝ) = (nB : ℝ) * b₀ := by
        have := hcab2_real; push_cast at this ⊢; linarith
      calc μ ^ 2 * ((c₀ - a₀ - b₀ : ℤ) : ℝ) * ((c₀ + a₀ + b₀ : ℤ) : ℝ)
          = μ * ((c₀ - a₀ - b₀ : ℤ) : ℝ) * (μ * ((c₀ + a₀ + b₀ : ℤ) : ℝ)) := by ring
        _ = (nA : ℝ) * b₀ * ((nB : ℝ) * b₀) := by rw [h1, h2]
        _ = nA * nB * b₀ ^ 2 := by ring
    have hident : ((c₀ - a₀ - b₀ : ℤ) : ℝ) * ((c₀ + a₀ + b₀ : ℤ) : ℝ) =
        -(a₀ : ℝ) * b₀ := by
      have hc0_sq_r : ((c₀ : ℤ) : ℝ) ^ 2 = (a₀ : ℝ) ^ 2 + (a₀ : ℝ) * b₀ + (b₀ : ℝ) ^ 2 :=
        by exact_mod_cast hc0_sq
      push_cast; nlinarith [hc0_sq_r]
    have hprod_fac : μ ^ 2 * (-(a₀ : ℝ) * b₀) = (nA : ℝ) * nB * b₀ ^ 2 :=
      calc μ ^ 2 * (-(a₀ : ℝ) * b₀)
          = μ ^ 2 * (((c₀-a₀-b₀:ℤ):ℝ) * ((c₀+a₀+b₀:ℤ):ℝ)) := by rw [hident]
        _ = μ ^ 2 * ((c₀-a₀-b₀:ℤ):ℝ) * ((c₀+a₀+b₀:ℤ):ℝ) := by ring
        _ = (nA : ℝ) * nB * b₀ ^ 2 := hprod
    have harea_sc : μ ^ 2 * ((a₀ : ℝ) + 2 * b₀) = (N : ℝ) * b₀ := by
      apply mul_right_cancel₀ hb.ne'
      calc μ ^ 2 * ((a₀ : ℝ) + 2 * b₀) * b
          = μ ^ 2 * (a₀ / b₀ * b + 2 * b) * b₀ := by field_simp [hb0_r]
        _ = μ ^ 2 * (a + 2 * b) * b₀ := by rw [ha_eq]
        _ = N * b * b₀ := by rw [harea]
        _ = N * b₀ * b := by ring
    have h2b : 2 * μ ^ 2 * b₀ ^ 2 = ((N : ℝ) + nA * nB) * b₀ ^ 2 := by
      
      have key : μ ^ 2 * ((a₀ : ℝ) + 2 * b₀) * b₀ = (N : ℝ) * b₀ ^ 2 := by
        rw [show μ ^ 2 * ((a₀ : ℝ) + 2 * b₀) * b₀ =
              (μ ^ 2 * ((a₀ : ℝ) + 2 * b₀)) * b₀ from by ring, harea_sc]; ring
      
      have h1 : μ ^ 2 * (a₀ : ℝ) * b₀ + 2 * μ ^ 2 * b₀ ^ 2 = (N : ℝ) * b₀ ^ 2 := by
        linarith [show μ^2*((a₀:ℝ)+2*b₀)*b₀ = μ^2*(a₀:ℝ)*b₀ + 2*μ^2*b₀^2 from by ring, key]
      
      have h2 : μ ^ 2 * (a₀ : ℝ) * b₀ = -((nA : ℝ) * nB * b₀ ^ 2) := by
        linarith [show μ^2*(-(a₀:ℝ)*b₀) = -(μ^2*(a₀:ℝ)*b₀) from by ring, hprod_fac]
      linarith [h1, h2]
    exact mul_right_cancel₀ (pow_ne_zero 2 hb0_r) (by linarith [h2b])
  have hden1 : qμ.den = 1 := by
    have h2q2 : 2 * qμ ^ 2 = ((N : ℤ) + nA * nB : ℤ) := by
      have : (2 * qμ ^ 2 : ℝ) = (((N : ℤ) + nA * nB : ℤ) : ℝ) := by
        push_cast; rw [← hqmu_eq]; linarith [h2mu2]
      exact_mod_cast this
    have hd_ne' : (qμ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr qμ.pos.ne'
    have hint_int : 2 * (qμ.num : ℤ) ^ 2 = (qμ.den : ℤ) ^ 2 * ((N : ℤ) + nA * nB) := by
      have h2q2' := h2q2
      rw [show (qμ : ℚ) = (qμ.num : ℚ) / qμ.den from qμ.num_div_den.symm] at h2q2'
      field_simp [hd_ne'] at h2q2'
      exact_mod_cast h2q2'
    have hdvd : (qμ.den : ℤ) ^ 2 ∣ 2 * qμ.num ^ 2 := by
      rw [hint_int]; exact dvd_mul_right _ _
    have hcop_pow : IsCoprime ((qμ.den : ℤ) ^ 2) ((qμ.num : ℤ) ^ 2) :=
      (Rat.isCoprime_num_den qμ).symm.pow_left.pow_right
    have hdvd2 : (qμ.den : ℤ) ^ 2 ∣ 2 :=
      hcop_pow.dvd_of_dvd_mul_left (by rwa [mul_comm] at hdvd)
    have hd_le : (qμ.den : ℤ) ^ 2 ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
    have hd_le1 : qμ.den ≤ 1 := by
      have hd_int : (0 : ℤ) < qμ.den := by exact_mod_cast qμ.pos
      have : (qμ.den : ℤ) ≤ 1 := by nlinarith [sq_nonneg ((qμ.den : ℤ) - 1), hd_le]
      exact_mod_cast this
    exact Nat.le_antisymm hd_le1 qμ.pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, μ = k :=
    ⟨qμ.num, by
      rw [hqmu_eq]
      have hqnum_eq : (qμ.num : ℚ) = qμ := by
        nth_rw 2 [← qμ.num_div_den]; rw [hden1, Nat.cast_one, div_one]
      exact_mod_cast hqnum_eq.symm⟩
  have hk_pos : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by rw [← hk]; exact hμ)
  
  have harea_int : b₀ * (N : ℤ) = k ^ 2 * (a₀ + 2 * b₀) := by
    have h_r : (b₀ : ℝ) * N = k ^ 2 * (a₀ + 2 * b₀) := by
      rw [hk] at harea
      apply mul_right_cancel₀ hb.ne'
      calc (b₀ : ℝ) * N * b
          = N * b * b₀ := by ring
        _ = k ^ 2 * (a + 2 * b) * b₀ := by rw [harea]
        _ = k ^ 2 * (a₀ / b₀ * b + 2 * b) * b₀ := by rw [ha_eq]
        _ = k ^ 2 * (a₀ + 2 * b₀) * b := by field_simp [hb0_r]
    exact_mod_cast h_r
  have ha2b_ge3 : 3 ≤ a₀ + 2 * b₀ := by linarith [ha0_pos, hb0_pos]
  obtain ⟨hksq, _⟩ := Row9.k_sq_eq_b a₀ b₀ k N hN_prime ha2b_ge3 hcop_b_a2b
    (by linarith [harea_int])
  
  have hkM : k * nA = c₀ - a₀ - b₀ := by
    have h_int : k * (c₀ - a₀ - b₀) = nA * k ^ 2 := by
      have h_real : (k : ℝ) * ((c₀ - a₀ - b₀ : ℤ) : ℝ) = ((nA * b₀ : ℤ) : ℝ) := by
        rw [← hk]; exact hcab_real
      have this_int := by exact_mod_cast h_real
      linear_combination this_int - nA * hksq
    exact Int.eq_of_mul_eq_mul_left hk_pos.ne' (by linear_combination -h_int)
  
  exact Row9.iso_arith_core a₀ b₀ c₀ k nA N
    ha0_pos hb0_pos hc0_pos hk_pos hc0_sq hcop_ac hN_prime ha2b_ge3 hcop_b_a2b
    (by linarith [harea_int]) hkM

private lemma twoPiThree_c_sq' {T : Tri} {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha', -, hb', hγ, hc'⟩ := h
  have hlc := T.lawCos_perm σ
  rw [ha', hb', hc', hγ, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
  linarith

set_option maxHeartbeats 800000 in
theorem thmIso : ThmIsoStatement := by
  intro N D hN_prime _hN4 hN3 α a b c hα hm hisoTP
  exact Erdos634.Draft.ISUCore.thmIsoCore N D hN_prime α a b c hα hm hisoTP

end Erdos634.Draft.ThmIsoFull
end PackMod_55_04

section PackMod_55_05
open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LemmaCFigures

namespace Erdos634.Draft.LemmaCIso

theorem corner_fig2 {N : ℕ} (D : CongruentDissection N) (a b : ℝ)
    (hmod : ∀ k : Fin 3, cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2)) = a
      ∨ cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2)) = b)
    (hab : a ≠ b) (ha0 : 0 < a) (hb0 : 0 < b) (haπ : a < Real.pi) (hbπ : b < Real.pi) (k : Fin 3) :
    D.target.pts k ∈ cornerPts D.toDissection ∧
    (({i | (D.tile i).localAngle (D.target.pts k) = a} : Finset (Fin N)).card : ℝ) * a
      + (({i | (D.tile i).localAngle (D.target.pts k) = b} : Finset (Fin N)).card : ℝ) * b
      = cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) ∧
    1 ≤ ({i | (D.tile i).localAngle (D.target.pts k) = a} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle (D.target.pts k) = b} : Finset (Fin N)).card := by
  have hpi := Real.pi_pos
  set x0 := cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) with hx0
  set x1 := cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) with hx1
  set x2 := cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) with hx2
  have hxab : ∀ y, (y = x0 ∨ y = x1 ∨ y = x2) → y = a ∨ y = b := by
    intro y hy
    rcases hy with rfl | rfl | rfl
    · exact hmod 0
    · exact hmod 1
    · exact hmod 2
  have hvals : ∀ i, (D.tile i).localAngle (D.target.pts k) ∈ ({a, b, Real.pi, 0} : Finset ℝ) := by
    intro i
    have hmem := congruentDissection_localAngle_mem_all D x0 x1 x2 rfl rfl rfl (D.target.pts k) i
    have h2 := Erdos634.Geometry.Dissection.localAngle_ne_two_pi_of_not_mem_interior
      (D.toDissection.target_vertex_not_interior_tile k i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h | h | h | h
    · rcases hxab _ (Or.inl rfl) with e | e <;> [exact Or.inl (h.trans e); exact Or.inr (Or.inl (h.trans e))]
    · rcases hxab _ (Or.inr (Or.inl rfl)) with e | e <;> [exact Or.inl (h.trans e); exact Or.inr (Or.inl (h.trans e))]
    · rcases hxab _ (Or.inr (Or.inr rfl)) with e | e <;> [exact Or.inl (h.trans e); exact Or.inr (Or.inl (h.trans e))]
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd h h2
    · exact Or.inr (Or.inr (Or.inr h))
  have hsumv := VertexFigureReal.sum_by_value ({a, b, Real.pi, 0} : Finset ℝ)
    (fun i => (D.tile i).localAngle (D.target.pts k)) hvals
  rw [show ({a, b, Real.pi, 0} : Finset ℝ) = insert a (insert b (insert Real.pi {0})) from rfl] at hsumv
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, haπ.ne, ha0.ne'⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbπ.ne, hb0.ne'⟩),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hpi.ne'),
      Finset.sum_singleton] at hsumv
  beta_reduce at hsumv
  have hθ := Erdos634.VertexFigureReal.corner_angle_sum D.toDissection k
  have hθlt := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.target k
  have hθpos := Erdos634.MarchFlank.cornerAngle_pos D.target k
  set cα := (({i | (D.tile i).localAngle (D.target.pts k) = a} : Finset (Fin N)).card : ℝ) with hca
  set cβ := (({i | (D.tile i).localAngle (D.target.pts k) = b} : Finset (Fin N)).card : ℝ) with hcb
  set cπ := (({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card : ℝ) with hcp
  have hc0 : 0 ≤ cα := Nat.cast_nonneg _
  have hc1 : 0 ≤ cβ := Nat.cast_nonneg _
  have hcπ0 : cπ = 0 := by
    by_contra hne
    have : 1 ≤ cπ := by
      have : (({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card) ≠ 0 := by
        intro h; apply hne; simp [cπ, h]
      exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr this)
    nlinarith [mul_nonneg hc0 ha0.le, mul_nonneg hc1 hb0.le]
  rw [hcπ0] at hsumv
  have hF : cα * a + cβ * b = cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) := by linarith
  have hFpos : 0 < cα * a + cβ * b := by rw [hF]; exact hθpos
  have hsum1 : 1 ≤ ({i | (D.tile i).localAngle (D.target.pts k) = a} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle (D.target.pts k) = b} : Finset (Fin N)).card := by
    by_contra hlt
    have h0 : ({i | (D.tile i).localAngle (D.target.pts k) = a} : Finset (Fin N)).card = 0 := by omega
    have h1 : ({i | (D.tile i).localAngle (D.target.pts k) = b} : Finset (Fin N)).card = 0 := by omega
    have e0 : cα = 0 := by simp [cα, h0]
    have e1 : cβ = 0 := by simp [cβ, h1]
    rw [e0, e1] at hFpos; simp at hFpos
  refine ⟨?_, hF, hsum1⟩
  have : ∃ i, (D.tile i).localAngle (D.target.pts k) = a ∨ (D.tile i).localAngle (D.target.pts k) = b := by
    by_contra hno
    push Not at hno
    have hz : ∀ (θ : ℝ), (∀ i, (D.tile i).localAngle (D.target.pts k) ≠ θ) →
        ({i | (D.tile i).localAngle (D.target.pts k) = θ} : Finset (Fin N)).card = 0 := by
      intro θ h; simp [h]
    have := hz a (fun i => (hno i).1)
    have := hz b (fun i => (hno i).2)
    omega
  obtain ⟨i, hi⟩ := this
  have hne : ∀ θ, (D.tile i).localAngle (D.target.pts k) = θ → 0 < θ → θ < Real.pi →
      D.target.pts k ∈ cornerPts D.toDissection := by
    intro θ h h0 hpi'
    obtain ⟨m, hm⟩ := vertex_of_localAngle_corner (D.tile i) h h0.ne' hpi'.ne (by linarith)
    rw [← hm]; exact mem_cornerPts D.toDissection i m
  rcases hi with h | h
  · exact hne a h ha0 haπ
  · exact hne b h hb0 hbπ

theorem iso_arith (a b : ℝ) (hb : 2 * a + b = Real.pi) (hirr : IrrPi a) (m n : ℤ)
    (h : (m : ℝ) * a + (n : ℝ) * b = 0) : m = 0 ∧ n = 0 := by
  have hpi := Real.pi_pos
  have h2 : ((m : ℝ) - 2 * n) * a + (n : ℝ) * Real.pi = 0 := by
    have : b = Real.pi - 2 * a := by linarith
    rw [this] at h; linarith
  by_cases hm : (m : ℝ) - 2 * n = 0
  · rw [hm] at h2
    have hn : (n : ℝ) = 0 := by
      rcases mul_eq_zero.mp (by linarith : (n : ℝ) * Real.pi = 0) with h | h
      · exact h
      · exact absurd h hpi.ne'
    have hn' : n = 0 := by exact_mod_cast hn
    refine ⟨?_, hn'⟩
    have : (m : ℝ) = 0 := by rw [hn] at hm; linarith
    exact_mod_cast this
  · exfalso
    apply hirr
    refine ⟨(-(n : ℚ)) / ((m : ℚ) - 2 * n), ?_⟩
    push_cast
    have hm' : ((m : ℝ) - 2 * n) ≠ 0 := hm
    rw [div_mul_eq_mul_div, eq_div_iff hm']
    linarith

theorem swap_match (f g : Fin 3 → ℝ) (a b : ℝ) (i j : Fin 3)
    (hf : f i = b ∧ ∀ k, k ≠ i → f k = a) (hg : g j = b ∧ ∀ k, k ≠ j → g k = a) :
    ∀ k, f k = g (Equiv.swap i j k) := by
  intro k
  by_cases hki : k = i
  · subst hki; rw [Equiv.swap_apply_left, hf.1, hg.1]
  · by_cases hkj : k = j
    · subst hkj
      rw [Equiv.swap_apply_right, hf.2 _ hki]
      have : k ≠ i := hki
      exact (hg.2 i (fun h => hki h.symm)).symm
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, hf.2 _ hki, hg.2 _ hkj]

theorem iso_similar {N : ℕ} (D : CongruentDissection N) (p q r : Fin 3)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (heq : D.model.angleAt p = D.model.angleAt q)
    (hirr : ∃ i, IrrPi (D.model.angleAt i)) : SimilarTM D := by
  have hpi := Real.pi_pos
  have key : ∀ p q r k : Fin 3, p ≠ q → p ≠ r → q ≠ r → k = p ∨ k = q ∨ k = r := by decide
  have hall : ∀ k, k = p ∨ k = q ∨ k = r := fun k => key p q r k hpq hpr hqr
  have huniv : (Finset.univ : Finset (Fin 3)) = {p, q, r} := by
    ext k; simp [hall k]
  have hsumA : D.model.angleAt 0 + D.model.angleAt 1 + D.model.angleAt 2 = Real.pi :=
    Erdos634.Geometry.cornerAngle_sum D.model
  have hpqr : D.model.angleAt p + D.model.angleAt q + D.model.angleAt r = Real.pi := by
    have h := Fin.sum_univ_three (fun k => D.model.angleAt k)
    rw [huniv, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]),
      Finset.sum_singleton] at h
    linarith
  set a := D.model.angleAt p with ha
  set b := D.model.angleAt r with hb
  have h2ab : 2 * a + b = Real.pi := by rw [← heq] at hpqr; linarith
  have hirra : IrrPi a := by
    obtain ⟨i, hi⟩ := hirr
    rcases hall i with rfl | rfl | rfl
    · exact hi
    · rw [← heq] at hi; exact hi
    · rintro ⟨s, hs⟩
      apply hi
      refine ⟨1 - 2 * s, ?_⟩
      push_cast
      have : b = Real.pi - 2 * a := by linarith
      rw [show D.model.angleAt i = b from rfl, this, hs]; ring
  have hposA : ∀ k, 0 < D.model.angleAt k := fun k => Erdos634.MarchFlank.cornerAngle_pos D.model k
  have hltA : ∀ k, D.model.angleAt k < Real.pi := fun k => Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model k
  have ha0 := hposA p
  have hb0 := hposA r
  have haπ := hltA p
  have hbπ := hltA r
  have hab : a ≠ b := by
    intro h
    apply hirra
    refine ⟨1 / 3, ?_⟩
    push_cast
    linarith
  have hmod : ∀ k : Fin 3, cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2)) = a
      ∨ cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2)) = b := by
    intro k
    rcases hall k with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl heq.symm
    · exact Or.inr rfl
  have hcor := fun k => corner_fig2 D a b hmod hab ha0 hb0 haπ hbπ k
  have e0 := (hcor 0).2
  have e1 := (hcor 1).2
  have e2 := (hcor 2).2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at e0 e1 e2
  have hT := Erdos634.Geometry.cornerAngle_sum D.target
  set A : Fin 3 → ℕ := fun k => ({i | (D.tile i).localAngle (D.target.pts k) = a} : Finset (Fin N)).card
    with hA
  set B : Fin 3 → ℕ := fun k => ({i | (D.tile i).localAngle (D.target.pts k) = b} : Finset (Fin N)).card
    with hB
  have hreal : ((A 0 + A 1 + A 2 : ℕ) : ℝ) * a + ((B 0 + B 1 + B 2 : ℕ) : ℝ) * b = Real.pi := by
    push_cast
    have := e0.1; have := e1.1; have := e2.1
    simp only [hA, hB]
    linarith [e0.1, e1.1, e2.1]
  have hz := iso_arith a b h2ab hirra ((A 0 + A 1 + A 2 : ℕ) - 2 : ℤ) ((B 0 + B 1 + B 2 : ℕ) - 1 : ℤ)
    (by push_cast; nlinarith [hreal])
  have hA2 : A 0 + A 1 + A 2 = 2 := by have := hz.1; omega
  have hB1 : B 0 + B 1 + B 2 = 1 := by have := hz.2; omega
  have hp0 : 1 ≤ A 0 + B 0 := e0.2
  have hp1 : 1 ≤ A 1 + B 1 := e1.2
  have hp2 : 1 ≤ A 2 + B 2 := e2.2
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hpick : ∃ i, B i = 1 ∧ ∀ k, k ≠ i → B k = 0 := by
    have : (B 0 = 1 ∧ B 1 = 0 ∧ B 2 = 0) ∨ (B 0 = 0 ∧ B 1 = 1 ∧ B 2 = 0)
        ∨ (B 0 = 0 ∧ B 1 = 0 ∧ B 2 = 1) := by omega
    rcases this with h | h | h
    · refine ⟨0, h.1, fun k hk => ?_⟩
      rcases fin3 k with rfl | rfl | rfl
      · exact absurd rfl hk
      · exact h.2.1
      · exact h.2.2
    · refine ⟨1, h.2.1, fun k hk => ?_⟩
      rcases fin3 k with rfl | rfl | rfl
      · exact h.1
      · exact absurd rfl hk
      · exact h.2.2
    · refine ⟨2, h.2.2, fun k hk => ?_⟩
      rcases fin3 k with rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact absurd rfl hk
  obtain ⟨i, hi1, hi0⟩ := hpick
  have hAk : ∀ k, A k + B k = 1 := by
    intro k; rcases fin3 k with rfl | rfl | rfl <;> omega
  have hθ : ∀ k, (A k : ℝ) * a + (B k : ℝ) * b = D.target.angleAt k := by
    intro k; rcases fin3 k with rfl | rfl | rfl
    · exact e0.1
    · exact e1.1
    · exact e2.1
  have hf : D.target.angleAt i = b ∧ ∀ k, k ≠ i → D.target.angleAt k = a := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [← hθ i]; have := hAk i; have : A i = 0 := by omega
      rw [this, hi1]; simp
    · rw [← hθ k]; have := hAk k; have h0 := hi0 k hk
      have : A k = 1 := by omega
      rw [this, h0]; simp
  have hg : D.model.angleAt r = b ∧ ∀ k, k ≠ r → D.model.angleAt k = a := by
    refine ⟨rfl, fun k hk => ?_⟩
    rcases hall k with rfl | rfl | rfl
    · rfl
    · exact heq.symm
    · exact absurd rfl hk
  have hτ := swap_match (fun k => D.target.angleAt k) (fun k => D.model.angleAt k) a b i r hf hg
  obtain ⟨μ, hμ⟩ := Erdos634.Draft.LemmaCSimilar.sides_of_angles D.target D.model (Equiv.swap i r) hτ
  exact ⟨μ, Equiv.swap i r, fun k => ⟨hτ k, hμ k⟩⟩

end Erdos634.Draft.LemmaCIso
end PackMod_55_05

section PackMod_55_06
open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.BaseBetaTargetCoord Erdos634.Realizable
  Erdos634.Draft.TheoremPConditional Erdos634.Draft.RAAssemble Erdos634.CertCoord

namespace Erdos634.Draft.RAStatementProof

set_option maxHeartbeats 4000000 in
theorem raStatement : RAStatement := by
  intro N D hN h4 h3 α β a b c r hα hrel hmod har hbr htgt
  
  obtain ⟨σ_t, ht0, ht1, ht2⟩ := htgt
  set D' := D.relabelTarget' σ_t
  have hD'_tgt_pts : ∀ k, D'.target.pts k = D.target.pts (σ_t k) := fun _ => rfl
  have hP0 : D'.target.angleAt 0 = α + β :=
    (Row14AnyLabel.angleAt_of_pts σ_t hD'_tgt_pts 0).trans ht0
  have hP1 : D'.target.angleAt 1 = α + β :=
    (Row14AnyLabel.angleAt_of_pts σ_t hD'_tgt_pts 1).trans ht1
  
  obtain ⟨s, K, hs0, hs1, hc, ha_sc, hb_sc, hO1, hO2, hKc, hNK⟩ :=
    Row13.setup D' hα hrel hmod hP0 hP1
  have hsr : s = (r : ℝ) := mul_right_cancel₀ hc.ne' (by rw [← ha_sc, ← har])
  set p_i := r.num
  set q_i : ℤ := (r.den : ℤ)
  have hq_pos : (0 : ℤ) < q_i := by show (0 : ℤ) < (r.den : ℤ); exact_mod_cast r.pos
  have hq_r : (q_i : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hr_pq : (r : ℝ) = (p_i : ℝ) / (q_i : ℝ) := by
    have h1 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    simpa [p_i, q_i, Int.cast_natCast] using h1
  have hqR : (0 : ℝ) < (q_i : ℝ) := by exact_mod_cast hq_pos
  have hp_pos : (0 : ℤ) < p_i := by
    have hpR : (0 : ℝ) < (p_i : ℝ) := by
      have := hs0; rw [hsr, hr_pq] at this
      rcases div_pos_iff.mp this with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · linarith
    exact_mod_cast hpR
  have hp_lt_q : p_i < q_i := by
    have := hs1; rw [hsr, hr_pq] at this
    exact_mod_cast (div_lt_one hqR).mp this
  have hpR : (0 : ℝ) < (p_i : ℝ) := by exact_mod_cast hp_pos
  
  have hX0pos : 0 < D'.target.oppLen 0 := Row3.RP.oppLen_pos D'.target 0
  have hKpos : 0 < K := by
    have h1 : (0 : ℝ) < (K : ℝ) * c * (1 - s) := by rw [hKc]; exact hX0pos
    have h2 : (0 : ℝ) < (K : ℝ) := by
      by_contra hle; push Not at hle
      have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hc.le)
        (by linarith : (0 : ℝ) ≤ 1 - s)
      linarith
    exact_mod_cast h2
  have hEq : (N : ℤ) * (q_i + p_i) = K ^ 2 * (q_i - p_i) := by
    have h1 := hNK; rw [hsr, hr_pq] at h1
    have h2 : (N : ℝ) * ((q_i : ℝ) + p_i) = (K : ℝ) ^ 2 * ((q_i : ℝ) - p_i) := by
      field_simp at h1; linarith
    exact_mod_cast h2
  
  obtain ⟨σz, hσpos, hσb, hσk⟩ := RAArith.ra_arith hN hp_pos hp_lt_q hKpos hEq
  set σn : ℕ := σz.toNat
  have hσn : (σn : ℤ) = σz := Int.toNat_of_nonneg hσpos.le
  have hσn_pos : 0 < σn := by omega
  have hσR : (σn : ℝ) = (σz : ℝ) := by exact_mod_cast hσn
  have hσb_R : (q_i : ℝ) ^ 2 - (p_i : ℝ) ^ 2 = (N : ℝ) * (σz : ℝ) ^ 2 := by exact_mod_cast hσb
  have hσk_R : ((q_i : ℝ) - p_i) * (K : ℝ) = (N : ℝ) * (σz : ℝ) := by exact_mod_cast hσk
  
  have hO0 : D'.target.oppLen 0 = (N : ℝ) * (σz : ℝ) * c / (q_i : ℝ) := by
    rw [← hKc, hsr, hr_pq]
    have : (K : ℝ) * c * (1 - (p_i : ℝ) / q_i) = ((q_i : ℝ) - p_i) * (K : ℝ) * c / q_i := by
      field_simp
    rw [this, hσk_R]
  have hO1' : D'.target.oppLen 1 = (N : ℝ) * (σz : ℝ) * c / (q_i : ℝ) := by rw [hO1, hO0]
  have hO2' : D'.target.oppLen 2 = (p_i : ℝ) * (N : ℝ) * (σz : ℝ) * c / (q_i : ℝ) ^ 2 := by
    rw [hO2, hO0, hsr, hr_pq]; field_simp
  
  set e_n : ℕ := p_i.natAbs
  set f_n : ℕ := q_i.natAbs
  have he_pos : 0 < e_n := Int.natAbs_pos.mpr (Int.ne_of_gt hp_pos)
  have he_int : (e_n : ℤ) = p_i := Int.natAbs_of_nonneg hp_pos.le
  have hf_int : (f_n : ℤ) = q_i := Int.natAbs_of_nonneg hq_pos.le
  have hef_lt : e_n < f_n := by
    have : (e_n : ℤ) < (f_n : ℤ) := by rw [he_int, hf_int]; exact hp_lt_q
    exact_mod_cast this
  have hcop_nat : Nat.Coprime e_n f_n := by
    show Nat.Coprime p_i.natAbs q_i.natAbs
    rw [Nat.Coprime]; exact_mod_cast r.reduced
  have he_cast : (e_n : ℝ) = (p_i : ℝ) := by exact_mod_cast he_int
  have hf_cast : (f_n : ℝ) = (q_i : ℝ) := by exact_mod_cast hf_int
  
  obtain ⟨σm, hα0m, ham, hβ1m, hbm, hγ2m, hcm⟩ := hmod
  set scale_r := (f_n : ℝ) ^ 2 / c with hscale
  have hscale_pos : 0 < scale_r := div_pos (by positivity) hc
  let D_sc := scaleDissection (D'.model.pts 0) scale_r hscale_pos.ne' D'
  let D'' := D_sc.relabelModel σm
  have hoppLen : ∀ k : Fin 3, D''.model.oppLen k = scale_r * D'.model.oppLen (σm k) := fun k => by
    have heq : D''.model.oppLen k = D_sc.model.oppLen (σm k) :=
      Row14AnyLabel.oppLen_of_pts σm (fun _ => rfl) k
    rw [heq]
    unfold Tri.oppLen
    rw [scaleDissection_model_pts, scaleDissection_model_pts, homothetyEquiv_dist,
      abs_of_nonneg (le_of_lt hscale_pos)]
  have hso : ∀ (T : Tri) (k : Fin 3), sideOpp T k = T.oppLen k := fun _ _ => rfl
  have hm0 : sideOpp D''.model 0 = (e_n : ℝ) * f_n := by
    rw [hso, hoppLen 0]
    show scale_r * D.model.oppLen (σm 0) = _
    rw [ham, ha_sc, hscale, hsr, hr_pq, hf_cast, he_cast]; field_simp
  have hm1 : sideOpp D''.model 1 = (f_n : ℝ) ^ 2 - (e_n : ℝ) ^ 2 := by
    rw [hso, hoppLen 1]
    show scale_r * D.model.oppLen (σm 1) = _
    rw [hbm, hb_sc, hscale, hsr, hr_pq, hf_cast, he_cast]; field_simp
  have hm2 : sideOpp D''.model 2 = (f_n : ℝ) ^ 2 := by
    rw [hso, hoppLen 2]
    show scale_r * D.model.oppLen (σm 2) = _
    rw [hcm, hscale, hf_cast]; field_simp
  
  let D3 := D''.relabelTarget' (finRotate 3).symm
  have hD''_tpts : ∀ k, D''.target.pts k =
      homothetyEquiv (D'.model.pts 0) scale_r hscale_pos.ne' (D'.target.pts k) := fun _ => rfl
  have hD3p0 : D3.target.pts 0 = D''.target.pts 2 := rfl
  have hD3p1 : D3.target.pts 1 = D''.target.pts 0 := rfl
  have hD3p2 : D3.target.pts 2 = D''.target.pts 1 := rfl
  have hdist : ∀ i j : Fin 3, dist (D''.target.pts i) (D''.target.pts j) = scale_r * dist (D'.target.pts i) (D'.target.pts j) := by
    intro i j
    rw [hD''_tpts i, hD''_tpts j, homothetyEquiv_dist, abs_of_pos hscale_pos]
  have hσf : (σn : ℝ) * dist (D3.target.pts 0) (D3.target.pts 1)
      = (f_n : ℝ) * ((f_n : ℝ) ^ 2 - (e_n : ℝ) ^ 2) := by
    rw [hD3p0, hD3p1, hdist, show dist (D'.target.pts 2) (D'.target.pts 0) = D'.target.oppLen 1 from rfl,
      hO1', hscale, hσR, hf_cast, he_cast, hσb_R]
    field_simp
  have hσe : (σn : ℝ) * dist (D3.target.pts 1) (D3.target.pts 2)
      = (e_n : ℝ) * ((f_n : ℝ) ^ 2 - (e_n : ℝ) ^ 2) := by
    rw [hD3p1, hD3p2, hdist, show dist (D'.target.pts 0) (D'.target.pts 1) = D'.target.oppLen 2 from rfl,
      hO2', hscale, hσR, hf_cast, he_cast, hσb_R]
    field_simp
  have hσf' : (σn : ℝ) * dist (D3.target.pts 2) (D3.target.pts 0)
      = (f_n : ℝ) * ((f_n : ℝ) ^ 2 - (e_n : ℝ) ^ 2) := by
    rw [hD3p2, hD3p0, hdist, show dist (D'.target.pts 1) (D'.target.pts 2) = D'.target.oppLen 0 from rfl,
      hO0, hscale, hσR, hf_cast, he_cast, hσb_R]
    field_simp
  obtain ⟨N', D4, h4c, h40, h41, h42⟩ := ra_tiled e_n f_n σn he_pos hef_lt hσn_pos D3 hσf hσe hσf'
    hm0 hm1 hm2
  exact ⟨e_n, f_n, he_pos, hef_lt, hcop_nat, N', D4, h4c, h40, h41, h42⟩

end Erdos634.Draft.RAStatementProof
end PackMod_55_06

