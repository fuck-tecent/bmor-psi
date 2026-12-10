import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part04
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part22
import Conjectures.Erdos.P634.Part40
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

section PackMod_56_01
open scoped Classical

namespace Erdos634.Draft.R8F4PrimeContradiction

open Erdos634.Geometry
open Erdos634.Row8Arith
open Erdos634.Draft.R8F4PrimeAreaFormula (F4prime_area_formula)
open Erdos634.Draft.R8CompositeArg (no_prime_F4_form)

private lemma c_sq (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hl := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hl
  linarith

private lemma F4prime_factor_alpha {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (b + c) * (c + a - b) = a * (a + 2 * b + c) := by linear_combination hc2

private lemma F4prime_factor_beta {a b c : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    (b - c) * (c + b - a) = a * (c - a - 2 * b) := by linear_combination -hc2

private lemma f4prime_core
    {N : ℕ} (hN : N.Prime)
    {a b c ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hNreal : (N : ℝ) = (ν * b + ν * a) * (2 * (ν * b) + ν * a))
    (yb : ℤ) (hyb_pos : 0 < yb) (hyb_R : (yb : ℝ) = ν * b)
    (zc : ℤ) (hzc_R : (zc : ℝ) = ν * c) : False := by
  
  have hNid : (N : ℝ) - (yb : ℝ) ^ 2 - (zc : ℝ) ^ 2 = 2 * (yb : ℝ) * (ν * a) := by
    have hc2' : (ν * c) ^ 2 = (ν * b) ^ 2 + (ν * b) * (ν * a) + (ν * a) ^ 2 := by
      have h1 : (ν * c) ^ 2 = ν ^ 2 * c ^ 2 := by ring
      have h2 : (ν * b) ^ 2 = ν ^ 2 * b ^ 2 := by ring
      have h3 : (ν * a) ^ 2 = ν ^ 2 * a ^ 2 := by ring
      linear_combination ν ^ 2 * hc2
    rw [hNreal, hyb_R, hzc_R]
    linarith only [hc2']
  
  have hyb_ne_q : (yb : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ne_of_gt hyb_pos)
  set y_q : ℚ := ((N : ℚ) - (yb : ℚ) ^ 2 - (zc : ℚ) ^ 2) / (2 * (yb : ℚ))
  
  have hy_R : (y_q : ℝ) = ν * a := by
    have h2yb_ne_q : (2 : ℚ) * yb ≠ 0 := mul_ne_zero two_ne_zero hyb_ne_q
    have h2yb_ne : (2 : ℝ) * (yb : ℝ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr (Int.ne_of_gt hyb_pos))
    have hq_mul : y_q * (2 * (yb : ℚ)) = (N : ℚ) - yb ^ 2 - zc ^ 2 :=
      div_mul_cancel₀ _ h2yb_ne_q
    have hR_eq : (y_q : ℝ) * (2 * (yb : ℝ)) = (N : ℝ) - (yb : ℝ) ^ 2 - (zc : ℝ) ^ 2 := by
      exact_mod_cast hq_mul
    exact mul_right_cancel₀ h2yb_ne (by linarith [hNid])
  
  have hy_pos : 0 < y_q := by
    have : (0 : ℝ) < (y_q : ℝ) := by rw [hy_R]; exact mul_pos hν ha
    exact_mod_cast this
  
  have hyb_nat_pos : 0 < yb.toNat := by
    have h : 0 < (yb.toNat : ℤ) := by rw [Int.toNat_of_nonneg hyb_pos.le]; exact hyb_pos
    exact_mod_cast h
  
  have hyb_nat_R : (yb.toNat : ℝ) = ν * b := by
    have h : (yb.toNat : ℤ) = yb := Int.toNat_of_nonneg hyb_pos.le
    have : (yb.toNat : ℝ) = (yb : ℝ) := by exact_mod_cast h
    rw [this, hyb_R]
  
  have hNq : (N : ℚ) = ((yb.toNat : ℚ) + y_q) * (2 * (yb.toNat : ℚ) + y_q) := by
    have hNR : (N : ℝ) = ((yb.toNat : ℝ) + (y_q : ℝ)) * (2 * (yb.toNat : ℝ) + (y_q : ℝ)) := by
      rw [hyb_nat_R, hy_R]; linarith [hNreal]
    exact_mod_cast show ((N : ℚ) : ℝ) =
        (((yb.toNat : ℚ) + y_q) * (2 * (yb.toNat : ℚ) + y_q) : ℚ) by push_cast; linarith [hNR]
  exact no_prime_F4_form N hN yb.toNat hyb_nat_pos y_q hy_pos hNq

theorem f4prime_prime_contradiction {N : ℕ} (D : CongruentDissection N)
    {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F4PrimeData α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hN : N.Prime)
    (hN2 : 2 < N) : False := by
  obtain ⟨-, hc0, -, -⟩ := cos_alpha_of_TwoPiThree D.model hm
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := c_sq D.model hm
  have hcpos : 0 < c := hc0
  
  have hNreal : (N : ℝ) = (ν * b + ν * a) * (2 * (ν * b) + ν * a) := by
    have h := F4prime_area_formula D hm ht ha hb hν; ring_nf at h ⊢; linarith
  
  obtain ⟨Mα, Mβ, hpar_α, hpar_β, hflux_α, hflux_β⟩ := Paper.cor_int D hα hm
  
  have hW_α := Row8.lemmaW_F4prime_alpha D.target hα ht
  have hW_β := Row8.lemmaW_F4prime_beta D.target hα ht
  
  have hdiv_α : 0 < c + a - b := divisor_alpha_pos hc2 ha hb hcpos
  have hdiv_β : 0 < c + b - a := divisor_beta_pos hc2 ha hb hcpos
  
  have hN_odd : ¬ (2 : ℤ) ∣ (N : ℤ) := by
    intro hdvd
    have : N = 2 := (hN.eq_one_or_self_of_dvd 2 (by exact_mod_cast hdvd) |>.resolve_left
      (by omega)).symm
    omega
  
  have hMα_odd : ¬ (2 : ℤ) ∣ Mα := fun h => hN_odd (by
    have := Int.dvd_sub hpar_α h; simp at this; exact this)
  have hMβ_odd : ¬ (2 : ℤ) ∣ Mβ := fun h => hN_odd (by
    have := Int.dvd_sub hpar_β h; simp at this; exact this)
  
  have hsum_even : (2 : ℤ) ∣ Mα + Mβ := by omega
  have hdiff_even : (2 : ℤ) ∣ Mβ - Mα := by omega
  
  have hfact_α := F4prime_factor_alpha hc2   
  have hfact_β := F4prime_factor_beta hc2    
  
  rcases hW_α with hα_pos | hα_neg <;> rcases hW_β with hβ_pos | hβ_neg
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = ν * (b * c - a * (a + 2 * b) - c * (a + b)) :=
      hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * (-(b * c) - a * (a + 2 * b) + c * (a + b)) :=
      hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = -(ν * (b + c)) := by
      have h : (Mα : ℝ) * (c + a - b) = -(ν * (b + c)) * (c + a - b) := by
        linear_combination hMα_R + ν * hfact_α
      exact mul_right_cancel₀ hdiv_α.ne' h
    have hMβ_val : (Mβ : ℝ) = ν * (b - c) := by
      have h : (Mβ : ℝ) * (c + b - a) = ν * (b - c) * (c + b - a) := by
        linear_combination hMβ_R - ν * hfact_β
      exact mul_right_cancel₀ hdiv_β.ne' h
    
    have h2νb : 2 * (ν * b) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    have h2νc : 2 * (ν * c) = -((Mα : ℝ) + Mβ) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨d, hd⟩ := hdiff_even   
    obtain ⟨s, hs⟩ := hsum_even    
    have hyb_R : (d : ℝ) = ν * b := by
      have : (Mβ - Mα : ℝ) = 2 * d := by exact_mod_cast hd
      linarith [h2νb]
    have hzc_R : (-s : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      linarith [h2νc]
    have hd_pos : 0 < d := by
      have : (0 : ℝ) < d := by rw [hyb_R]; exact mul_pos hν hb
      exact_mod_cast this
    exact f4prime_core hN ha hb hν hc2 hNreal d hd_pos hyb_R (-s) (by exact_mod_cast hzc_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = ν * (b * c - a * (a + 2 * b) - c * (a + b)) :=
      hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * (-(b * c) - a * (a + 2 * b) + c * (a + b))) :=
      hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = -(ν * (b + c)) := by
      have h : (Mα : ℝ) * (c + a - b) = -(ν * (b + c)) * (c + a - b) := by
        linear_combination hMα_R + ν * hfact_α
      exact mul_right_cancel₀ hdiv_α.ne' h
    have hMβ_val : (Mβ : ℝ) = -(ν * (b - c)) := by
      have hsimp : -(ν * (-(b * c) - a * (a + 2 * b) + c * (a + b))) = -(ν * (b - c)) * (c + b - a) := by
        linear_combination -ν * hfact_β - 2 * ν * hc2
      have h := hMβ_R.trans hsimp
      exact mul_right_cancel₀ hdiv_β.ne' h
    
    have h2νb : 2 * (ν * b) = -((Mα : ℝ) + Mβ) := by rw [hMα_val, hMβ_val]; ring
    have h2νc : 2 * (ν * c) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨s, hs⟩ := hsum_even    
    obtain ⟨d, hd⟩ := hdiff_even   
    have hyb_R : (-s : ℝ) = ν * b := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      linarith [h2νb]
    have hzc_R : (d : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * d := by exact_mod_cast hd
      linarith [h2νc]
    have hms_pos : 0 < -s := by
      have : (0 : ℝ) < (-s : ℝ) := by rw [hyb_R]; exact mul_pos hν hb
      exact_mod_cast this
    exact f4prime_core hN ha hb hν hc2 hNreal (-s) hms_pos (by exact_mod_cast hyb_R) d
      (by exact_mod_cast hzc_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * (b * c - a * (a + 2 * b) - c * (a + b))) :=
      hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * (-(b * c) - a * (a + 2 * b) + c * (a + b)) :=
      hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = ν * (b + c) := by
      have h : (Mα : ℝ) * (c + a - b) = ν * (b + c) * (c + a - b) := by
        calc (Mα : ℝ) * (c + a - b)
            = -(ν * (b * c - a * (a + 2 * b) - c * (a + b))) := hMα_R
          _ = ν * a * (a + 2 * b + c) := by ring
          _ = ν * (b + c) * (c + a - b) := by linear_combination -ν * hfact_α
      exact mul_right_cancel₀ hdiv_α.ne' h
    have hMβ_val : (Mβ : ℝ) = ν * (b - c) := by
      have h : (Mβ : ℝ) * (c + b - a) = ν * (b - c) * (c + b - a) := by
        linear_combination hMβ_R - ν * hfact_β
      exact mul_right_cancel₀ hdiv_β.ne' h
    
    have h2νb : 2 * (ν * b) = (Mα : ℝ) + Mβ := by rw [hMα_val, hMβ_val]; ring
    have h2νc : 2 * (ν * c) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨s, hs⟩ := hsum_even    
    obtain ⟨d, hd⟩ := hdiff_even   
    have hyb_R : (s : ℝ) = ν * b := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      linarith [h2νb]
    have hzc_R : (-d : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * d := by exact_mod_cast hd
      linarith [h2νc]
    have hs_pos : 0 < s := by
      have : (0 : ℝ) < (s : ℝ) := by rw [hyb_R]; exact mul_pos hν hb
      exact_mod_cast this
    exact f4prime_core hN ha hb hν hc2 hNreal s hs_pos (by exact_mod_cast hyb_R) (-d)
      (by exact_mod_cast hzc_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * (b * c - a * (a + 2 * b) - c * (a + b))) :=
      hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * (-(b * c) - a * (a + 2 * b) + c * (a + b))) :=
      hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = ν * (b + c) := by
      have h : (Mα : ℝ) * (c + a - b) = ν * (b + c) * (c + a - b) := by
        calc (Mα : ℝ) * (c + a - b)
            = -(ν * (b * c - a * (a + 2 * b) - c * (a + b))) := hMα_R
          _ = ν * a * (a + 2 * b + c) := by ring
          _ = ν * (b + c) * (c + a - b) := by linear_combination -ν * hfact_α
      exact mul_right_cancel₀ hdiv_α.ne' h
    have hMβ_val : (Mβ : ℝ) = -(ν * (b - c)) := by
      have hsimp : -(ν * (-(b * c) - a * (a + 2 * b) + c * (a + b))) = -(ν * (b - c)) * (c + b - a) := by
        linear_combination -ν * hfact_β - 2 * ν * hc2
      have h := hMβ_R.trans hsimp
      exact mul_right_cancel₀ hdiv_β.ne' h
    
    have h2νb : 2 * (ν * b) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    have h2νc : 2 * (ν * c) = (Mα : ℝ) + Mβ := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨d, hd⟩ := hdiff_even   
    obtain ⟨s, hs⟩ := hsum_even    
    have hyb_R : (-d : ℝ) = ν * b := by
      have : (Mβ - Mα : ℝ) = 2 * d := by exact_mod_cast hd
      linarith [h2νb]
    have hzc_R : (s : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      linarith [h2νc]
    have hmd_pos : 0 < -d := by
      have : (0 : ℝ) < (-d : ℝ) := by rw [hyb_R]; exact mul_pos hν hb
      exact_mod_cast this
    exact f4prime_core hN ha hb hν hc2 hNreal (-d) hmd_pos (by exact_mod_cast hyb_R) s
      (by exact_mod_cast hzc_R)

end Erdos634.Draft.R8F4PrimeContradiction
end PackMod_56_01

section PackMod_56_02
open scoped Classical

namespace Erdos634.Draft.F1AlgebraPin

open Erdos634.Geometry
open Erdos634.F1AlgebraReal
open Erdos634.Draft.F1AreaIdentity

private lemma twoPiThree_c_sq' (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hl := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hl
  linarith

private lemma f1_pin_core {N : ℕ} {Ma Mb : ℤ} {a b c μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hca : a < c)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hN_b : (N : ℝ) * b = μ ^ 2 * (a + b))
    (hMa : (Ma : ℝ) * (c + a - b) = μ * (2 * a + b - c))
    (hMb : (Mb : ℝ) * (c + b - a) = μ * (2 * a + b + c))
    (hN_prime : N.Prime) :
    c * ((N : ℝ) - 1) = a * ((N : ℝ) + 1) := by
  have hca_pos : 0 < c - a := by linarith
  
  have hc_pos : 0 < c := by linarith
  
  have eMa : (Ma : ℝ) * b = μ * (c - a) := F1_Ma_real a b c μ Ma hc2 ha.ne' hMa
  have eMb : (Mb : ℝ) * b = μ * (c + a) := F1_Mb_real a b c μ Mb hc2 ha.ne' hMb
  
  have hMa_pos_R : 0 < (Ma : ℝ) := by
    have h : 0 < (Ma : ℝ) * b := by rw [eMa]; exact mul_pos hμ hca_pos
    rcases mul_pos_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
    · exact h'
    · linarith
  have hMb_pos_R : 0 < (Mb : ℝ) := by
    have h : 0 < (Mb : ℝ) * b := by rw [eMb]; exact mul_pos hμ (by linarith)
    rcases mul_pos_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
    · exact h'
    · linarith
  
  have hMa_Z : (0 : ℤ) < Ma := Int.cast_pos.mp hMa_pos_R
  have hMb_Z : (0 : ℤ) < Mb := Int.cast_pos.mp hMb_pos_R
  
  have hprod_R : (Ma : ℝ) * Mb = N :=
    F1_product_real a b c μ N Ma Mb hc2 ha.ne' hb.ne' hN_b hMa hMb
  have hprod_Z : Ma * Mb = ↑N := by exact_mod_cast hprod_R
  
  have hratio : (Mb : ℝ) * (c - a) = (Ma : ℝ) * (c + a) :=
    F1_ratio_real a b c μ Ma Mb hc2 ha.ne' hb.ne' hMa hMb
  
  have hMa_toNat : (Ma.toNat : ℤ) = Ma := Int.toNat_of_nonneg (le_of_lt hMa_Z)
  have hMb_toNat : (Mb.toNat : ℤ) = Mb := Int.toNat_of_nonneg (le_of_lt hMb_Z)
  have hprod_Nat : Ma.toNat * Mb.toNat = N := by
    have h : (Ma.toNat : ℤ) * Mb.toNat = N := by rw [hMa_toNat, hMb_toNat]; exact hprod_Z
    exact_mod_cast h
  have hMa_dvd : Ma.toNat ∣ N := ⟨Mb.toNat, hprod_Nat.symm⟩
  rcases hN_prime.eq_one_or_self_of_dvd Ma.toNat hMa_dvd with h1 | hN_eq
  · 
    have hMa1 : Ma = 1 := by
      have := hMa_toNat; rw [h1] at this; exact_mod_cast this.symm
    have hMbN : Mb = ↑N := by
      have : (1 : ℤ) * Mb = N := by rwa [hMa1] at hprod_Z
      omega
    
    have hkey : (N : ℝ) * (c - a) = c + a := by
      have hMa1_R : (Ma : ℝ) = 1 := by exact_mod_cast hMa1
      have hMbN_R : (Mb : ℝ) = N := by exact_mod_cast hMbN
      calc (N : ℝ) * (c - a) = (Mb : ℝ) * (c - a) := by rw [hMbN_R]
        _ = (Ma : ℝ) * (c + a) := hratio
        _ = 1 * (c + a) := by rw [hMa1_R]
        _ = c + a := by ring
    linarith
  · 
    have hMaN : Ma = ↑N := by rw [← hMa_toNat, hN_eq]
    have hMb1_Nat : Mb.toNat = 1 :=
      Nat.eq_of_mul_eq_mul_left hN_prime.pos
        ((by have := hprod_Nat; rw [hN_eq] at this; exact this : N * Mb.toNat = N).trans
          (mul_one N).symm)
    have hMb1 : Mb = 1 := by
      have := hMb_toNat; rw [hMb1_Nat] at this; exact_mod_cast this.symm
    have hMaN_R : (Ma : ℝ) = N := by exact_mod_cast hMaN
    have hMb1_R : (Mb : ℝ) = 1 := by exact_mod_cast hMb1
    
    have hcontra : c - a = (N : ℝ) * (c + a) := by
      have hMaN_R : (Ma : ℝ) = N := by exact_mod_cast hMaN
      have hMb1_R' : (Mb : ℝ) = 1 := by exact_mod_cast hMb1
      calc c - a = 1 * (c - a) := by ring
        _ = (Mb : ℝ) * (c - a) := by rw [hMb1_R']
        _ = (Ma : ℝ) * (c + a) := hratio
        _ = (N : ℝ) * (c + a) := by rw [hMaN_R]
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN_prime.two_le
    nlinarith

theorem f1_pin_of_prime {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ)
    (hμ : 0 < μ)
    (hN : N.Prime) :
    c * ((N : ℝ) - 1) = a * ((N : ℝ) + 1) := by
  
  obtain ⟨-, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := twoPiThree_c_sq' D.model hm
  
  have hca : a < c := by
    have h2 : a ^ 2 < c ^ 2 := by nlinarith [mul_pos ha0 hb0]
    by_contra hle
    push_neg at hle
    nlinarith [mul_le_mul hle hle hc0.le ha0.le]
  
  have hN_b : (N : ℝ) * b = μ ^ 2 * (a + b) := F1_area_identity D hm hF1 ha0 hb0 hμ
  
  obtain ⟨Mα, Mβ, -, -, hcor_α, hcor_β⟩ := Paper.cor_int D hα hm
  
  have hWα := Row7.lemmaW_alpha D.target hα hF1
  have hWβ := Row7.lemmaW_beta D.target hα hF1
  
  
  rcases hWα with hα1 | hα2 <;> rcases hWβ with hβ1 | hβ2
  · 
    apply f1_pin_core ha0 hb0 hμ hca hc2 hN_b (Ma := Mα) (Mb := Mβ) _ _ hN
    · exact hcor_α.symm.trans hα1
    · exact hcor_β.symm.trans hβ1
  · 
    apply f1_pin_core ha0 hb0 hμ hca hc2 hN_b (Ma := Mα) (Mb := -Mβ) _ _ hN
    · exact hcor_α.symm.trans hα1
    · have h : (Mβ : ℝ) * (c + b - a) = -(μ * (2 * a + b + c)) := hcor_β.symm.trans hβ2
      push_cast; linarith
  · 
    apply f1_pin_core ha0 hb0 hμ hca hc2 hN_b (Ma := -Mα) (Mb := Mβ) _ _ hN
    · have h : (Mα : ℝ) * (c + a - b) = -(μ * (2 * a + b - c)) := hcor_α.symm.trans hα2
      push_cast; linarith
    · exact hcor_β.symm.trans hβ1
  · 
    apply f1_pin_core ha0 hb0 hμ hca hc2 hN_b (Ma := -Mα) (Mb := -Mβ) _ _ hN
    · have h : (Mα : ℝ) * (c + a - b) = -(μ * (2 * a + b - c)) := hcor_α.symm.trans hα2
      push_cast; linarith
    · have h : (Mβ : ℝ) * (c + b - a) = -(μ * (2 * a + b + c)) := hcor_β.symm.trans hβ2
      push_cast; linarith

private lemma f1_pin_mu_core {N : ℕ} {Ma Mb : ℤ} {a b c μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hca : a < c)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hN_b : (N : ℝ) * b = μ ^ 2 * (a + b))
    (hMa : (Ma : ℝ) * (c + a - b) = μ * (2 * a + b - c))
    (hMb : (Mb : ℝ) * (c + b - a) = μ * (2 * a + b + c))
    (hN_prime : N.Prime) :
    c * ((N : ℝ) - 1) = a * ((N : ℝ) + 1) ∧ μ * (c - a) = b := by
  have hca_pos : 0 < c - a := by linarith
  have hc_pos : 0 < c := by linarith
  have eMa : (Ma : ℝ) * b = μ * (c - a) := F1_Ma_real a b c μ Ma hc2 ha.ne' hMa
  have eMb : (Mb : ℝ) * b = μ * (c + a) := F1_Mb_real a b c μ Mb hc2 ha.ne' hMb
  have hMa_pos_R : 0 < (Ma : ℝ) := by
    have h : 0 < (Ma : ℝ) * b := by rw [eMa]; exact mul_pos hμ hca_pos
    rcases mul_pos_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
    · exact h'
    · linarith
  have hMb_pos_R : 0 < (Mb : ℝ) := by
    have h : 0 < (Mb : ℝ) * b := by rw [eMb]; exact mul_pos hμ (by linarith)
    rcases mul_pos_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
    · exact h'
    · linarith
  have hMa_Z : (0 : ℤ) < Ma := Int.cast_pos.mp hMa_pos_R
  have hMb_Z : (0 : ℤ) < Mb := Int.cast_pos.mp hMb_pos_R
  have hprod_R : (Ma : ℝ) * Mb = N :=
    F1_product_real a b c μ N Ma Mb hc2 ha.ne' hb.ne' hN_b hMa hMb
  have hprod_Z : Ma * Mb = ↑N := by exact_mod_cast hprod_R
  have hratio : (Mb : ℝ) * (c - a) = (Ma : ℝ) * (c + a) :=
    F1_ratio_real a b c μ Ma Mb hc2 ha.ne' hb.ne' hMa hMb
  have hMa_toNat : (Ma.toNat : ℤ) = Ma := Int.toNat_of_nonneg (le_of_lt hMa_Z)
  have hMb_toNat : (Mb.toNat : ℤ) = Mb := Int.toNat_of_nonneg (le_of_lt hMb_Z)
  have hprod_Nat : Ma.toNat * Mb.toNat = N := by
    have h : (Ma.toNat : ℤ) * Mb.toNat = N := by rw [hMa_toNat, hMb_toNat]; exact hprod_Z
    exact_mod_cast h
  have hMa_dvd : Ma.toNat ∣ N := ⟨Mb.toNat, hprod_Nat.symm⟩
  rcases hN_prime.eq_one_or_self_of_dvd Ma.toNat hMa_dvd with h1 | hN_eq
  · 
    have hMa1 : Ma = 1 := by
      have := hMa_toNat; rw [h1] at this; exact_mod_cast this.symm
    have hMbN : Mb = ↑N := by
      have : (1 : ℤ) * Mb = N := by rwa [hMa1] at hprod_Z
      omega
    have hkey : (N : ℝ) * (c - a) = c + a := by
      have hMa1_R : (Ma : ℝ) = 1 := by exact_mod_cast hMa1
      have hMbN_R : (Mb : ℝ) = N := by exact_mod_cast hMbN
      calc (N : ℝ) * (c - a) = (Mb : ℝ) * (c - a) := by rw [hMbN_R]
        _ = (Ma : ℝ) * (c + a) := hratio
        _ = 1 * (c + a) := by rw [hMa1_R]
        _ = c + a := by ring
    have hmu : μ * (c - a) = b := by
      have hMa1_R : (Ma : ℝ) = 1 := by exact_mod_cast hMa1
      have := eMa; rw [hMa1_R, one_mul] at this; linarith
    exact ⟨by linarith, hmu⟩
  · 
    exfalso
    have hMaN : Ma = ↑N := by rw [← hMa_toNat, hN_eq]
    have hMb1_Nat : Mb.toNat = 1 :=
      Nat.eq_of_mul_eq_mul_left hN_prime.pos
        ((by have := hprod_Nat; rw [hN_eq] at this; exact this : N * Mb.toNat = N).trans
          (mul_one N).symm)
    have hMb1 : Mb = 1 := by
      have := hMb_toNat; rw [hMb1_Nat] at this; exact_mod_cast this.symm
    have hMaN_R : (Ma : ℝ) = N := by exact_mod_cast hMaN
    have hMb1_R : (Mb : ℝ) = 1 := by exact_mod_cast hMb1
    have hcontra : c - a = (N : ℝ) * (c + a) := by
      calc c - a = 1 * (c - a) := by ring
        _ = (Mb : ℝ) * (c - a) := by rw [hMb1_R]
        _ = (Ma : ℝ) * (c + a) := hratio
        _ = (N : ℝ) * (c + a) := by rw [hMaN_R]
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN_prime.two_le
    nlinarith

theorem f1_pin_mu_of_prime {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ)
    (hμ : 0 < μ)
    (hN : N.Prime) :
    c * ((N : ℝ) - 1) = a * ((N : ℝ) + 1) ∧ μ * (c - a) = b := by
  obtain ⟨-, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := twoPiThree_c_sq' D.model hm
  have hca : a < c := by
    have h2 : a ^ 2 < c ^ 2 := by nlinarith [mul_pos ha0 hb0]
    by_contra hle; push_neg at hle
    nlinarith [mul_le_mul hle hle hc0.le ha0.le]
  have hN_b : (N : ℝ) * b = μ ^ 2 * (a + b) := F1_area_identity D hm hF1 ha0 hb0 hμ
  obtain ⟨Mα, Mβ, -, -, hcor_α, hcor_β⟩ := Paper.cor_int D hα hm
  have hWα := Row7.lemmaW_alpha D.target hα hF1
  have hWβ := Row7.lemmaW_beta D.target hα hF1
  rcases hWα with hα1 | hα2 <;> rcases hWβ with hβ1 | hβ2
  · exact f1_pin_mu_core ha0 hb0 hμ hca hc2 hN_b (Ma := Mα) (Mb := Mβ)
      (hcor_α.symm.trans hα1) (hcor_β.symm.trans hβ1) hN
  · exact f1_pin_mu_core ha0 hb0 hμ hca hc2 hN_b (Ma := Mα) (Mb := -Mβ)
      (hcor_α.symm.trans hα1) (by push_cast; linarith [hcor_β.symm.trans hβ2]) hN
  · exact f1_pin_mu_core ha0 hb0 hμ hca hc2 hN_b (Ma := -Mα) (Mb := Mβ)
      (by push_cast; linarith [hcor_α.symm.trans hα2]) (hcor_β.symm.trans hβ1) hN
  · exact f1_pin_mu_core ha0 hb0 hμ hca hc2 hN_b (Ma := -Mα) (Mb := -Mβ)
      (by push_cast; linarith [hcor_α.symm.trans hα2])
      (by push_cast; linarith [hcor_β.symm.trans hβ2]) hN

end Erdos634.Draft.F1AlgebraPin
end PackMod_56_02

section PackMod_56_03
open scoped Classical

namespace Erdos634.Draft.R8F4Contradiction

open Erdos634.Geometry
open Erdos634.Row8Arith
open Erdos634.Draft.R8F4AreaFormula (F4_area_formula)
open Erdos634.Draft.R8CompositeArg (no_prime_F4_form)

private lemma c_sq (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hl := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hl
  linarith

private lemma f4_core
    {N : ℕ} (hN : N.Prime)
    {a b c ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hNreal : (N : ℝ) = (ν * a + ν * b) * (2 * (ν * a) + ν * b))
    (xa : ℤ) (hxa_pos : 0 < xa) (hxa_R : (xa : ℝ) = ν * a)
    (xc : ℤ) (hxc_R : (xc : ℝ) = ν * c) : False := by
  
  have hNid : (N : ℝ) - (xa : ℝ) ^ 2 - (xc : ℝ) ^ 2 = 2 * (xa : ℝ) * (ν * b) := by
    have hc2' : (ν * c) ^ 2 = (ν * a) ^ 2 + (ν * a) * (ν * b) + (ν * b) ^ 2 := by
      have h1 : (ν * c) ^ 2 = ν ^ 2 * c ^ 2 := by ring
      have h2 : (ν * a) ^ 2 = ν ^ 2 * a ^ 2 := by ring
      have h3 : (ν * b) ^ 2 = ν ^ 2 * b ^ 2 := by ring
      linear_combination ν ^ 2 * hc2
    rw [hNreal, hxa_R, hxc_R]
    linarith only [hc2']
  
  have hxa_ne_q : (xa : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ne_of_gt hxa_pos)
  set y_q : ℚ := ((N : ℚ) - (xa : ℚ) ^ 2 - (xc : ℚ) ^ 2) / (2 * (xa : ℚ))
  
  have hy_R : (y_q : ℝ) = ν * b := by
    have h2xa_ne_q : (2 : ℚ) * xa ≠ 0 := mul_ne_zero two_ne_zero hxa_ne_q
    have h2xa_ne : (2 : ℝ) * (xa : ℝ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr (Int.ne_of_gt hxa_pos))
    
    have hq_mul : y_q * (2 * (xa : ℚ)) = (N : ℚ) - xa ^ 2 - xc ^ 2 :=
      div_mul_cancel₀ _ h2xa_ne_q
    
    have hR_eq : (y_q : ℝ) * (2 * (xa : ℝ)) = (N : ℝ) - (xa : ℝ) ^ 2 - (xc : ℝ) ^ 2 := by
      exact_mod_cast hq_mul
    exact mul_right_cancel₀ h2xa_ne (by linarith [hNid])
  
  have hy_pos : 0 < y_q := by
    have : (0 : ℝ) < (y_q : ℝ) := by rw [hy_R]; exact mul_pos hν hb
    exact_mod_cast this
  
  have hxa_nat_pos : 0 < xa.toNat := by
    have h : 0 < (xa.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hxa_pos.le]; exact hxa_pos
    exact_mod_cast h
  
  have hxa_nat_R : (xa.toNat : ℝ) = ν * a := by
    have h : (xa.toNat : ℤ) = xa := Int.toNat_of_nonneg hxa_pos.le
    have : (xa.toNat : ℝ) = (xa : ℝ) := by exact_mod_cast h
    rw [this, hxa_R]
  
  have hNq : (N : ℚ) = ((xa.toNat : ℚ) + y_q) * (2 * (xa.toNat : ℚ) + y_q) := by
    have hNR : (N : ℝ) = ((xa.toNat : ℝ) + (y_q : ℝ)) * (2 * (xa.toNat : ℝ) + (y_q : ℝ)) := by
      rw [hxa_nat_R, hy_R]; linarith [hNreal]
    exact_mod_cast show ((N : ℚ) : ℝ) =
        (((xa.toNat : ℚ) + y_q) * (2 * (xa.toNat : ℚ) + y_q) : ℚ) by push_cast; linarith [hNR]
  
  exact no_prime_F4_form N hN xa.toNat hxa_nat_pos y_q hy_pos hNq

theorem f4_prime_contradiction {N : ℕ} (D : CongruentDissection N)
    {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F4Data α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hN : N.Prime)
    (hN2 : 2 < N) : False := by
  
  obtain ⟨-, hc0, -, -⟩ := cos_alpha_of_TwoPiThree D.model hm
  
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := c_sq D.model hm
  
  have hcpos : 0 < c := hc0
  
  have hNreal : (N : ℝ) = (ν * a + ν * b) * (2 * (ν * a) + ν * b) := by
    have h := F4_area_formula D hm ht ha hb hν; ring_nf at h ⊢; linarith
  
  obtain ⟨Mα, Mβ, hpar_α, hpar_β, hflux_α, hflux_β⟩ := Paper.cor_int D hα hm
  
  have hW_α := Row8.lemmaW_F4_alpha D.target hα ht
  have hW_β := Row8.lemmaW_F4_beta D.target hα ht
  
  have hdiv_α : 0 < c + a - b := divisor_alpha_pos hc2 ha hb hcpos
  have hdiv_β : 0 < c + b - a := divisor_beta_pos hc2 ha hb hcpos
  
  have hfact_α := F4_factor_alpha hc2  
  have hfact_β := F4_factor_beta hc2   
  
  have hN_odd : ¬ (2 : ℤ) ∣ (N : ℤ) := by
    intro hdvd
    have : N = 2 := (hN.eq_one_or_self_of_dvd 2 (by exact_mod_cast hdvd) |>.resolve_left (by omega)).symm
    omega
  
  have hMα_odd : ¬ (2 : ℤ) ∣ Mα := fun h => hN_odd (by
    have := Int.dvd_sub hpar_α h; simp at this; exact this)
  have hMβ_odd : ¬ (2 : ℤ) ∣ Mβ := fun h => hN_odd (by
    have := Int.dvd_sub hpar_β h; simp at this; exact this)
  
  have hsum_even : (2 : ℤ) ∣ Mα + Mβ := by omega
  have hdiff_even : (2 : ℤ) ∣ Mβ - Mα := by omega
  
  
  
  rcases hW_α with hα_pos | hα_neg <;> rcases hW_β with hβ_pos | hβ_neg
  · 
    
    
    have hMα_R : (Mα : ℝ) * (c + a - b) = ν * b * (2 * a + b - c) := hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * b * (2 * a + b + c) := hflux_β.symm.trans hβ_pos
    
    have hMα_val : (Mα : ℝ) = ν * (c - a) := by
      have : (Mα : ℝ) * (c + a - b) = ν * (c - a) * (c + a - b) := by
        linear_combination hMα_R + ν * hfact_α
      exact mul_right_cancel₀ hdiv_α.ne' this
    have hMβ_val : (Mβ : ℝ) = ν * (a + c) := by
      have : (Mβ : ℝ) * (c + b - a) = ν * (a + c) * (c + b - a) := by
        linear_combination hMβ_R - ν * hfact_β
      exact mul_right_cancel₀ hdiv_β.ne' this
    
    have h2νa : 2 * (ν * a) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    
    have h2νc : 2 * (ν * c) = (Mβ : ℝ) + Mα := by rw [hMα_val, hMβ_val]; ring
    
    obtain ⟨d, hd⟩ := hdiff_even  
    obtain ⟨s, hs⟩ := hsum_even   
    have hxa_R : (d : ℝ) = ν * a := by
      have : (Mβ - Mα : ℝ) = 2 * d := by exact_mod_cast hd
      linarith [h2νa]
    have hxc_R : (s : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      linarith [h2νc]
    have hd_pos : 0 < d := by
      have : (0 : ℝ) < d := by rw [hxa_R]; exact mul_pos hν ha
      exact_mod_cast this
    exact f4_core hN ha hb hν hc2 hNreal d hd_pos hxa_R s hxc_R
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = ν * b * (2 * a + b - c) := hflux_α.symm.trans hα_pos
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * b * (2 * a + b + c)) := hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = ν * (c - a) := by
      have : (Mα : ℝ) * (c + a - b) = ν * (c - a) * (c + a - b) := by
        linear_combination hMα_R + ν * hfact_α
      exact mul_right_cancel₀ hdiv_α.ne' this
    have hMβ_val : (Mβ : ℝ) = -(ν * (a + c)) := by
      have : (Mβ : ℝ) * (c + b - a) = -(ν * (a + c)) * (c + b - a) := by
        linear_combination hMβ_R + ν * hfact_β
      exact mul_right_cancel₀ hdiv_β.ne' this
    
    have h2νa : 2 * (ν * a) = -((Mβ : ℝ) + Mα) := by rw [hMα_val, hMβ_val]; ring
    
    have h2νc : 2 * (ν * c) = (Mα : ℝ) - Mβ := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨s, hs⟩ := hsum_even   
    obtain ⟨d, hd⟩ := hdiff_even  
    
    have hxa_R : (-s : ℝ) = ν * a := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      linarith [h2νa]
    have hxc_R : (-d : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * d := by exact_mod_cast hd
      linarith [h2νc]
    have hms_pos : 0 < -s := by
      have : (0 : ℝ) < (-s : ℝ) := by rw [hxa_R]; exact mul_pos hν ha
      exact_mod_cast this
    exact f4_core hN ha hb hν hc2 hNreal (-s) hms_pos (by exact_mod_cast hxa_R) (-d)
      (by exact_mod_cast hxc_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * b * (2 * a + b - c)) := hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = ν * b * (2 * a + b + c) := hflux_β.symm.trans hβ_pos
    have hMα_val : (Mα : ℝ) = -(ν * (c - a)) := by
      have : (Mα : ℝ) * (c + a - b) = -(ν * (c - a)) * (c + a - b) := by
        linear_combination hMα_R - ν * hfact_α
      exact mul_right_cancel₀ hdiv_α.ne' this
    have hMβ_val : (Mβ : ℝ) = ν * (a + c) := by
      have : (Mβ : ℝ) * (c + b - a) = ν * (a + c) * (c + b - a) := by
        linear_combination hMβ_R - ν * hfact_β
      exact mul_right_cancel₀ hdiv_β.ne' this
    have h2νa : 2 * (ν * a) = (Mβ : ℝ) + Mα := by rw [hMα_val, hMβ_val]; ring
    have h2νc : 2 * (ν * c) = (Mβ : ℝ) - Mα := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨s, hs⟩ := hsum_even
    obtain ⟨d, hd⟩ := hdiff_even
    have hxa_R : (s : ℝ) = ν * a := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      linarith [h2νa]
    have hxc_R : (d : ℝ) = ν * c := by
      have : (Mβ - Mα : ℝ) = 2 * d := by exact_mod_cast hd
      linarith [h2νc]
    have hs_pos : 0 < s := by
      have : (0 : ℝ) < (s : ℝ) := by rw [hxa_R]; exact mul_pos hν ha
      exact_mod_cast this
    exact f4_core hN ha hb hν hc2 hNreal s hs_pos (by exact_mod_cast hxa_R) d
      (by exact_mod_cast hxc_R)
  · 
    have hMα_R : (Mα : ℝ) * (c + a - b) = -(ν * b * (2 * a + b - c)) := hflux_α.symm.trans hα_neg
    have hMβ_R : (Mβ : ℝ) * (c + b - a) = -(ν * b * (2 * a + b + c)) := hflux_β.symm.trans hβ_neg
    have hMα_val : (Mα : ℝ) = -(ν * (c - a)) := by
      have : (Mα : ℝ) * (c + a - b) = -(ν * (c - a)) * (c + a - b) := by
        linear_combination hMα_R - ν * hfact_α
      exact mul_right_cancel₀ hdiv_α.ne' this
    have hMβ_val : (Mβ : ℝ) = -(ν * (a + c)) := by
      have : (Mβ : ℝ) * (c + b - a) = -(ν * (a + c)) * (c + b - a) := by
        linear_combination hMβ_R + ν * hfact_β
      exact mul_right_cancel₀ hdiv_β.ne' this
    have h2νa : 2 * (ν * a) = -((Mβ : ℝ) - Mα) := by rw [hMα_val, hMβ_val]; ring
    have h2νc : 2 * (ν * c) = -((Mβ : ℝ) + Mα) := by rw [hMα_val, hMβ_val]; ring
    obtain ⟨s, hs⟩ := hsum_even
    obtain ⟨d, hd⟩ := hdiff_even
    have hxa_R : (-d : ℝ) = ν * a := by
      have : (Mβ - Mα : ℝ) = 2 * d := by exact_mod_cast hd
      linarith [h2νa]
    have hxc_R : (-s : ℝ) = ν * c := by
      have : (Mα + Mβ : ℝ) = 2 * s := by exact_mod_cast hs
      linarith [h2νc]
    have hmd_pos : 0 < -d := by
      have : (0 : ℝ) < (-d : ℝ) := by rw [hxa_R]; exact mul_pos hν ha
      exact_mod_cast this
    exact f4_core hN ha hb hν hc2 hNreal (-d) hmd_pos (by exact_mod_cast hxa_R) (-s)
      (by exact_mod_cast hxc_R)

theorem f4_any_prime_contradiction {N : ℕ} (D : CongruentDissection N)
    {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.F4Data α a b c ν)
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (hN : N.Prime) (hN2 : N ≠ 2) : False := by
  have hN2lt : 2 < N := by
    have h2le : 2 ≤ N := hN.two_le
    omega
  exact f4_prime_contradiction D hα hm ht ha hb hν hN hN2lt

end Erdos634.Draft.R8F4Contradiction
end PackMod_56_03

section PackMod_56_04
open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.BaseBetaTargetCoord Erdos634.Realizable
  Erdos634.Draft.TheoremPConditional Erdos634.Draft.RWPieces Erdos634.Draft.RWAssemble Erdos634.CertCoord

namespace Erdos634.Draft.RWStatementProof

theorem cos_angleAt_mul (T : Tri) (k : Fin 3) :
    2 * T.oppLen (k + 1) * T.oppLen (k + 2) * Real.cos (T.angleAt k)
      = T.oppLen (k + 1) ^ 2 + T.oppLen (k + 2) ^ 2 - T.oppLen k ^ 2 := by
  have h := EuclideanGeometry.law_cos (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
  have e1 : dist (T.pts (k + 1)) (T.pts k) = T.oppLen (k + 2) := by
    unfold Tri.oppLen
    rw [show k + 2 + 1 = k by
      have : ∀ x : Fin 3, x + 2 + 1 = x := by decide
      exact this k, show k + 2 + 2 = k + 1 by
      have : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
      exact this k, dist_comm]
  have e2 : dist (T.pts (k + 2)) (T.pts k) = T.oppLen (k + 1) := by
    unfold Tri.oppLen
    rw [show k + 1 + 1 = k + 2 by
      have : ∀ x : Fin 3, x + 1 + 1 = x + 2 := by decide
      exact this k, show k + 1 + 2 = k by
      have : ∀ x : Fin 3, x + 1 + 2 = x := by decide
      exact this k]
  have e3 : dist (T.pts (k + 1)) (T.pts (k + 2)) = T.oppLen k := rfl
  unfold Tri.angleAt cornerAngle
  rw [e1, e2, e3] at h
  nlinarith [h]

theorem cos_angleAt_sym (T : Tri) (k : Fin 3) (i j : Fin 3)
    (hij : (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1)) :
    2 * T.oppLen i * T.oppLen j * Real.cos (T.angleAt k)
      = T.oppLen i ^ 2 + T.oppLen j ^ 2 - T.oppLen k ^ 2 := by
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cos_angleAt_mul T k
  · have := cos_angleAt_mul T k
    nlinarith [this]

theorem perm_adj (σ : Equiv.Perm (Fin 3)) :
    (σ 1 = σ 0 + 1 ∧ σ 2 = σ 0 + 2) ∨ (σ 1 = σ 0 + 2 ∧ σ 2 = σ 0 + 1) := by
  revert σ; decide

set_option maxHeartbeats 4000000 in
theorem rwStatement : RWStatement := by
  intro N D hN h4 h3 α β a b c r hα hrel hmod har hbr htgt
  have hN5 : 5 ≤ N := by omega
  
  obtain ⟨σ_t, ht0, ht1, ht2⟩ := htgt
  set D' := D.relabelTarget' σ_t
  have hD'_tgt_pts : ∀ k, D'.target.pts k = D.target.pts (σ_t k) := fun _ => rfl
  have hP0 : D'.target.angleAt 0 = 2 * α :=
    (Row14AnyLabel.angleAt_of_pts σ_t hD'_tgt_pts 0).trans ht0
  have hP1 : D'.target.angleAt 1 = β :=
    (Row14AnyLabel.angleAt_of_pts σ_t hD'_tgt_pts 1).trans ht1
  have hP2 : D'.target.angleAt 2 = α + β :=
    (Row14AnyLabel.angleAt_of_pts σ_t hD'_tgt_pts 2).trans ht2
  
  obtain ⟨s, S, hs0, hs1, hc, ha_sc, hb_sc, hO1, hSc, hquad⟩ :=
    Row14.setup D' hα hrel hmod hP0 hP1 hP2
  have hsr : s = (r : ℝ) := mul_right_cancel₀ hc.ne' (by rw [← ha_sc, ← har])
  set p_i := r.num
  set q_i : ℤ := (r.den : ℤ)
  have hq_pos : (0 : ℤ) < q_i := by show (0 : ℤ) < (r.den : ℤ); exact_mod_cast r.pos
  have hcop_pq : IsCoprime p_i q_i := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast r.reduced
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
  
  have hEq : (N : ℤ) * p_i ^ 2 = S ^ 2 * (2 * q_i ^ 2 - p_i ^ 2) := by
    have hq2 : (q_i : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hq_r
    have h1 := hquad; rw [hsr, hr_pq] at h1
    have h2 : (N : ℝ) * (p_i : ℝ) ^ 2 = (S : ℝ) ^ 2 * (2 * (q_i : ℝ) ^ 2 - (p_i : ℝ) ^ 2) := by
      field_simp at h1; linarith
    exact_mod_cast h2
  
  have hO2pos : 0 < D'.target.oppLen 2 := Row3.RP.oppLen_pos D'.target 2
  have hSpos : 0 < S := by
    have : (0 : ℝ) < (S : ℝ) * c := by rw [hSc]; exact mul_pos hs0 hO2pos
    have : (0 : ℝ) < (S : ℝ) := by
      exact pos_of_mul_pos_left this hc.le
    exact_mod_cast this
  
  obtain ⟨hNeq, hSeq⟩ := RWArith.w_arith hN hN5 hp_pos hp_lt_q hcop_pq hSpos hEq
  have hSR : (S : ℝ) = (p_i : ℝ) := by exact_mod_cast hSeq
  have hpR : (0 : ℝ) < (p_i : ℝ) := by exact_mod_cast hp_pos
  
  have hO2 : D'.target.oppLen 2 = (q_i : ℝ) * c := by
    have h1 := hSc; rw [hSR, hsr, hr_pq] at h1
    field_simp at h1
    linarith
  have hO1 : D'.target.oppLen 1 = ((q_i : ℝ) ^ 2 - (p_i : ℝ) ^ 2) * c / q_i := by
    rw [hO1, hO2, hsr, hr_pq]; field_simp
  
  obtain ⟨σm, hα0m, ham, hβ1m, hbm, hγ2m, hcm⟩ := hmod
  have hcosA : 2 * b * c * Real.cos α = b ^ 2 + c ^ 2 - a ^ 2 := by
    have := cos_angleAt_sym D.model (σm 0) (σm 1) (σm 2) (perm_adj σm)
    rw [hα0m, ham, hbm, hcm] at this
    exact this
  have hcosα : Real.cos α = (2 * (q_i : ℝ) ^ 2 - (p_i : ℝ) ^ 2) / (2 * (q_i : ℝ) ^ 2) := by
    have hb' : b = (1 - s ^ 2) * c := hb_sc
    have ha' : a = s * c := ha_sc
    have hs' : s = (p_i : ℝ) / q_i := by rw [hsr, hr_pq]
    have h1 : (1 - s ^ 2) ≠ 0 := by linarith only [mul_lt_mul hs1 hs1.le hs0 zero_le_one]
    rw [hb', ha'] at hcosA
    have h2 : c ^ 2 * (1 - s ^ 2) * (2 * Real.cos α - (2 - s ^ 2)) = 0 := by linear_combination hcosA
    have h3 : Real.cos α = (2 - s ^ 2) / 2 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (mul_ne_zero (pow_ne_zero 2 hc.ne') h1)
      · linarith
    rw [h3, hs']; field_simp
  
  have hO0 : D'.target.oppLen 0 = (p_i : ℝ) * (2 * (q_i : ℝ) ^ 2 - (p_i : ℝ) ^ 2) * c / (q_i : ℝ) ^ 2 := by
    have hcl := cos_angleAt_mul D'.target 0
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, hP0,
      Real.cos_two_mul, hcosα, hO1, hO2] at hcl
    have hO0pos : 0 < D'.target.oppLen 0 := Row3.RP.oppLen_pos D'.target 0
    have hsq : D'.target.oppLen 0 ^ 2
        = ((p_i : ℝ) * (2 * (q_i : ℝ) ^ 2 - (p_i : ℝ) ^ 2) * c / (q_i : ℝ) ^ 2) ^ 2 := by
      field_simp at hcl ⊢
      linarith only [hcl]
    have hrhs : 0 ≤ (p_i : ℝ) * (2 * (q_i : ℝ) ^ 2 - (p_i : ℝ) ^ 2) * c / (q_i : ℝ) ^ 2 := by
      have : (0 : ℝ) < 2 * (q_i : ℝ) ^ 2 - (p_i : ℝ) ^ 2 := by
        have : (p_i : ℝ) < q_i := by exact_mod_cast hp_lt_q
        nlinarith
      positivity
    exact RWPieces.eq_of_sq_eq hO0pos.le hrhs hsq
  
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
  
  have hhe : (0 : ℝ) < (e_n : ℝ) := by exact_mod_cast he_pos
  have hhef : (e_n : ℝ) < (f_n : ℝ) := by exact_mod_cast hef_lt
  have hD''_tpts : ∀ k, D''.target.pts k =
      homothetyEquiv (D'.model.pts 0) scale_r hscale_pos.ne' (D'.target.pts k) := fun _ => rfl
  have hd01 : dist (D''.target.pts 0) (D''.target.pts 1) = (f_n : ℝ) ^ 3 := by
    rw [hD''_tpts 0, hD''_tpts 1, homothetyEquiv_dist, abs_of_pos hscale_pos,
      show dist (D'.target.pts 0) (D'.target.pts 1) = D'.target.oppLen 2 from rfl, hO2, hscale,
      hf_cast]
    field_simp
  have hd12 : dist (D''.target.pts 1) (D''.target.pts 2)
      = (e_n : ℝ) * (2 * (f_n : ℝ) ^ 2 - (e_n : ℝ) ^ 2) := by
    rw [hD''_tpts 1, hD''_tpts 2, homothetyEquiv_dist, abs_of_pos hscale_pos,
      show dist (D'.target.pts 1) (D'.target.pts 2) = D'.target.oppLen 0 from rfl, hO0, hscale,
      hf_cast, he_cast]
    field_simp
  have hd20 : dist (D''.target.pts 2) (D''.target.pts 0)
      = (f_n : ℝ) * ((f_n : ℝ) ^ 2 - (e_n : ℝ) ^ 2) := by
    rw [hD''_tpts 2, hD''_tpts 0, homothetyEquiv_dist, abs_of_pos hscale_pos,
      show dist (D'.target.pts 2) (D'.target.pts 0) = D'.target.oppLen 1 from rfl, hO1, hscale,
      hf_cast, he_cast]
    field_simp
  have hcong : D''.target.Congruent (wTri (e := (e_n : ℝ)) (f := (f_n : ℝ)) hhe hhef) := by
    refine SssCongruent.congruent_of_dist_three ?_ ?_ ?_
    · rw [hd01]
      show (f_n : ℝ) ^ 3 = dist (mkPt (baseLen (e_n : ℝ) f_n / 2) (height (e_n : ℝ) f_n)) (mkPt 0 0)
      rw [d_AW hhe hhef]
    · rw [hd12]
      show (e_n : ℝ) * (2 * (f_n : ℝ) ^ 2 - (e_n : ℝ) ^ 2)
        = dist (mkPt 0 0) (mkPt (xP (e_n : ℝ) f_n) 0)
      rw [d_WP hhe hhef]
    · rw [hd20]
      show (f_n : ℝ) * ((f_n : ℝ) ^ 2 - (e_n : ℝ) ^ 2)
        = dist (mkPt (xP (e_n : ℝ) f_n) 0) (mkPt (baseLen (e_n : ℝ) f_n / 2) (height (e_n : ℝ) f_n))
      rw [dist_comm, d_AP hhe hhef]
  obtain ⟨N', D3, h3c, h30, h31, h32⟩ := rw_tiled e_n f_n he_pos hef_lt D'' hcong hm0 hm1 hm2
  exact ⟨e_n, f_n, he_pos, hef_lt, hcop_nat, N', D3, h3c, h30, h31, h32⟩

end Erdos634.Draft.RWStatementProof
end PackMod_56_04

section PackMod_56_05
open scoped Classical

namespace Erdos634.Geometry

open Erdos634.Draft.TheoremPConditional
open A1Field (sin_angle_pos)

private lemma sin_two_pi3_sub (α : ℝ) :
    Real.sin (2 * Real.pi / 3 - α) = Real.sin (Real.pi / 3 - α) + Real.sin α := by
  have h3 : Real.sin (2 * Real.pi / 3 - α) = Real.sin (Real.pi / 3 + α) := by
    rw [show 2 * Real.pi / 3 - α = Real.pi - (Real.pi / 3 + α) by ring, Real.sin_pi_sub]
  rw [h3, Real.sin_add (Real.pi / 3) α, Real.sin_sub (Real.pi / 3) α]
  simp only [Real.cos_pi_div_three]; ring

lemma twoPiThreeData_swap (T : Tri) {α a b c : ℝ}
    (h : T.TwoPiThreeData α a b c) :
    T.TwoPiThreeData (Real.pi / 3 - α) b a c := by
  obtain ⟨σ, h0a, h0s, h1a, h1s, h2a, h2s⟩ := h
  have sw0 : (σ * Equiv.swap (0 : Fin 3) 1) 0 = σ 1 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have sw1 : (σ * Equiv.swap (0 : Fin 3) 1) 1 = σ 0 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have sw2 : (σ * Equiv.swap (0 : Fin 3) 1) 2 = σ 2 := by
    rw [Equiv.Perm.mul_apply]; congr 1
  exact ⟨σ * Equiv.swap 0 1,
    by rw [sw0, h1a],
    by rw [sw0, h1s],
    by rw [sw1, h0a]; ring,
    by rw [sw1, h0s],
    by rw [sw2, h2a],
    by rw [sw2, h2s]⟩

theorem f1_data_of_branch1 {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : TgtAngles D α (α + (Real.pi / 3 - α)) (α + 2 * (Real.pi / 3 - α))) :
    ∃ μ > 0, D.target.F1Data α a b c μ := by
  
  have htN : TgtAngles D α (Real.pi / 3) (2 * Real.pi / 3 - α) := by
    obtain ⟨σt, h1, h2, h3⟩ := ht
    exact ⟨σt, h1, by linarith, by linarith⟩
  
  obtain ⟨_, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨σm, hα0m, ham, hβ1m, hbm, hγ2m, hcm⟩ := hm
  obtain ⟨σ, htα0, htπ31, ht2π3α2⟩ := htN
  
  have hsin_α : 0 < Real.sin α := by
    have := sin_angle_pos D.target (σ 0); rwa [htα0] at this
  have hna : a ≠ 0 := ha0.ne'
  
  have hm02 := D.model.lawSin (σm 0) (σm 2)
  rw [hα0m, hγ2m, ham, hcm] at hm02
  have hm02' : Real.sin α * c = Real.sin (Real.pi / 3) * a := by
    have : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
      rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
    rwa [this] at hm02
  
  have hm01 := D.model.lawSin (σm 0) (σm 1)
  rw [hα0m, hβ1m, ham, hbm] at hm01
  have hm01' : Real.sin α * b = Real.sin (Real.pi / 3 - α) * a := by linarith
  
  have ht01 := D.target.lawSin (σ 0) (σ 1); rw [htα0, htπ31] at ht01
  
  have ht02 := D.target.lawSin (σ 0) (σ 2); rw [htα0, ht2π3α2] at ht02
  
  
  have ht02' : Real.sin α * D.target.oppLen (σ 2) =
      (Real.sin (Real.pi / 3 - α) + Real.sin α) * D.target.oppLen (σ 0) := by
    rw [← sin_two_pi3_sub]; exact ht02
  
  have hoppL0 : 0 < D.target.oppLen (σ 0) := D.target.oppLen_pos (σ 0)
  refine ⟨D.target.oppLen (σ 0) / a, div_pos hoppL0 ha0, div_pos hoppL0 ha0, ?_⟩
  
  
  have hside0 : D.target.oppLen (σ 0) = D.target.oppLen (σ 0) / a * a :=
    (div_mul_cancel₀ _ hna).symm
  
  have hkey1 : D.target.oppLen (σ 1) * a = D.target.oppLen (σ 0) * c :=
    mul_left_cancel₀ hsin_α.ne' (by
      have h1 : Real.sin α * (D.target.oppLen (σ 1) * a) =
          Real.sin (Real.pi / 3) * (D.target.oppLen (σ 0) * a) := by
        linear_combination a * ht01
      have h2 : Real.sin α * (D.target.oppLen (σ 0) * c) =
          Real.sin (Real.pi / 3) * (D.target.oppLen (σ 0) * a) := by
        linear_combination D.target.oppLen (σ 0) * hm02'
      linarith)
  have hside1 : D.target.oppLen (σ 1) = D.target.oppLen (σ 0) / a * c := by
    field_simp [hna]; linarith [hkey1]
  
  have hkey2 : D.target.oppLen (σ 2) * a = D.target.oppLen (σ 0) * (a + b) :=
    mul_left_cancel₀ hsin_α.ne' (by
      have h1 : Real.sin α * (D.target.oppLen (σ 2) * a) =
          (Real.sin (Real.pi / 3 - α) + Real.sin α) * (D.target.oppLen (σ 0) * a) := by
        linear_combination a * ht02'
      have h2 : Real.sin α * (D.target.oppLen (σ 0) * (a + b)) =
          (Real.sin (Real.pi / 3 - α) + Real.sin α) * (D.target.oppLen (σ 0) * a) := by
        linear_combination D.target.oppLen (σ 0) * hm01'
      linarith)
  have hside2 : D.target.oppLen (σ 2) = D.target.oppLen (σ 0) / a * (a + b) := by
    field_simp [hna]; linarith [hkey2]
  
  exact ⟨σ,
    by rw [htα0]; push_cast; ring,
    hside0,
    by rw [htπ31]; push_cast; ring,
    hside1,
    by rw [ht2π3α2]; push_cast; ring,
    hside2⟩

theorem f1_data_of_branch2 {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : TgtAngles D (Real.pi / 3 - α) (α + (Real.pi / 3 - α))
          (2 * α + (Real.pi / 3 - α))) :
    ∃ μ > 0, D.target.F1Data (Real.pi / 3 - α) b a c μ := by
  
  have htβ : TgtAngles D (Real.pi / 3 - α)
      ((Real.pi / 3 - α) + (Real.pi / 3 - (Real.pi / 3 - α)))
      ((Real.pi / 3 - α) + 2 * (Real.pi / 3 - (Real.pi / 3 - α))) := by
    have h1 : (Real.pi / 3 - α) + (Real.pi / 3 - (Real.pi / 3 - α)) =
        α + (Real.pi / 3 - α) := by ring
    have h2 : (Real.pi / 3 - α) + 2 * (Real.pi / 3 - (Real.pi / 3 - α)) =
        2 * α + (Real.pi / 3 - α) := by ring
    rw [h1, h2]; exact ht
  exact f1_data_of_branch1 D (twoPiThreeData_swap D.model hm) htβ

theorem f1_data_of_f1shape {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c) (hF1 : F1Shape D α) :
    (∃ μ > 0, D.target.F1Data α a b c μ) ∨
    (∃ μ > 0, D.target.F1Data (Real.pi / 3 - α) b a c μ) := by
  rcases hF1 with h1 | h2
  · exact Or.inl (f1_data_of_branch1 D hm h1)
  · exact Or.inr (f1_data_of_branch2 D hm h2)

end Erdos634.Geometry
end PackMod_56_05
