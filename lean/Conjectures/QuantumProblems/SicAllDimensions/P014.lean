import Conjectures.QuantumProblems.SicAllDimensions.P008
import Conjectures.QuantumProblems.SicAllDimensions.P013

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
namespace AdmissibleTuple
namespace IsAssociatedStabilizerPair
variable {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
private lemma entry_aux (hp : t.IsAssociatedStabilizerPair A_t Lz) (i j : Fin 2) :
    2 * (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) i j =
      ((t.triple.towerDimension : ℤ) - 1) * (if i = j then 1 else 0) +
        (t.towerConductorRatio : ℤ) * t.Q.twiceSQ i j := by
  have h := congrFun (congrFun hp.twice_Lz_eq i) j
  simpa only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul] using h
lemma twice_Lz_lowerLeft (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    2 * (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = 2 * (t.towerConductorRatio : ℤ) * t.Q.a := by
  have h := hp.entry_aux 1 0
  simp only [BinaryQF.twiceSQ] at h
  norm_num at h
  linarith
lemma twice_Lz_lowerRight (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    2 * (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 =
      ((t.triple.towerDimension : ℤ) - 1) + (t.towerConductorRatio : ℤ) * t.Q.b := by
  have h := hp.entry_aux 1 1
  simp only [BinaryQF.twiceSQ] at h
  norm_num at h
  linarith
lemma twice_Lz_upperLeft (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    2 * (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 =
      ((t.triple.towerDimension : ℤ) - 1) - (t.towerConductorRatio : ℤ) * t.Q.b := by
  have h := hp.entry_aux 0 0
  simp only [BinaryQF.twiceSQ] at h
  norm_num at h
  linarith
lemma twice_Lz_upperRight (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    2 * (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = -(2 * (t.towerConductorRatio : ℤ) * t.Q.c) := by
  have h := hp.entry_aux 0 1
  simp only [BinaryQF.twiceSQ] at h
  norm_num at h
  linarith
lemma twice_fltDenominator_Lz_rootPlus (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    2 * fltDenominator (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) t.Q.rootPlus =
      (t.towerConductorRatio : ℝ) * Real.sqrt t.Q.disc + ((t.triple.towerDimension : ℝ) - 1) := by
  have hr10 : 2 * ((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℝ) =
      2 * (t.towerConductorRatio : ℝ) * (t.Q.a : ℝ) := by exact_mod_cast hp.twice_Lz_lowerLeft
  have hr11 : 2 * ((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℝ) =
      ((t.triple.towerDimension : ℝ) - 1) + (t.towerConductorRatio : ℝ) * (t.Q.b : ℝ) := by
    exact_mod_cast hp.twice_Lz_lowerRight
  have hroot := t.Q.two_mul_a_mul_rootPlus t.form_admissible.a_ne_zero
  rw [fltDenominator]
  linear_combination t.Q.rootPlus * hr10 + hr11 + (t.towerConductorRatio : ℝ) * hroot
lemma fltDenominator_Lz_rootPlus_pos (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    0 < fltDenominator (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) t.Q.rootPlus := by
  have hu : (0 : ℝ) < (t.towerConductorRatio : ℝ) := by exact_mod_cast t.towerConductorRatio_pos
  have hdisc : (0 : ℝ) < (t.Q.disc : ℝ) := by exact_mod_cast t.form_admissible.disc_pos
  have hsqrt : (0 : ℝ) < Real.sqrt t.Q.disc := Real.sqrt_pos.mpr hdisc
  have hdim : (3 : ℝ) < (t.triple.towerDimension : ℝ) := by
    exact_mod_cast t.triple.three_lt_towerDimension
  have h := hp.twice_fltDenominator_Lz_rootPlus
  nlinarith [mul_pos hu hsqrt]
lemma flt_Lz_rootPlus (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    flt (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) t.Q.rootPlus = t.Q.rootPlus := by
  have hden := hp.fltDenominator_Lz_rootPlus_pos
  have hr00 : 2 * ((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℝ) =
      ((t.triple.towerDimension : ℝ) - 1) - (t.towerConductorRatio : ℝ) * (t.Q.b : ℝ) := by
    exact_mod_cast hp.twice_Lz_upperLeft
  have hr01 : 2 * ((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 0 1 : ℝ) =
      -(2 * (t.towerConductorRatio : ℝ) * (t.Q.c : ℝ)) := by exact_mod_cast hp.twice_Lz_upperRight
  have hr10 : 2 * ((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℝ) =
      2 * (t.towerConductorRatio : ℝ) * (t.Q.a : ℝ) := by exact_mod_cast hp.twice_Lz_lowerLeft
  have hr11 : 2 * ((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℝ) =
      ((t.triple.towerDimension : ℝ) - 1) + (t.towerConductorRatio : ℝ) * (t.Q.b : ℝ) := by
    exact_mod_cast hp.twice_Lz_lowerRight
  have hq := t.Q.rootPlus_satisfies_quadratic t.form_admissible
  have hden' : (((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℤ) : ℝ) * t.Q.rootPlus +
      (((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℤ) : ℝ) ≠ 0 := hden.ne'
  rw [flt, div_eq_iff hden']
  linear_combination (t.Q.rootPlus / 2) * hr00 + (1 / 2) * hr01 -
    (t.Q.rootPlus ^ 2 / 2) * hr10 - (t.Q.rootPlus / 2) * hr11 - (t.towerConductorRatio : ℝ) * hq
lemma flt_A_rootPlus (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    flt (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) t.Q.rootPlus = t.Q.rootPlus := by
  rw [hp.A_eq_Lz_pow]
  exact flt_pow_of_flt_eq_self hp.fltDenominator_Lz_rootPlus_pos.ne'
    hp.flt_Lz_rootPlus _
lemma fltDenominator_A_rootPlus (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    fltDenominator (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) t.Q.rootPlus =
      fltDenominator (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) t.Q.rootPlus ^
        (2 * (t.triple.m : ℕ) + 1) := by
  rw [hp.A_eq_Lz_pow]
  exact fltDenominator_pow_of_flt_eq_self hp.fltDenominator_Lz_rootPlus_pos.ne'
    hp.flt_Lz_rootPlus _
lemma fltDenominator_A_rootPlus_pos (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    0 < fltDenominator (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) t.Q.rootPlus := by
  rw [hp.fltDenominator_A_rootPlus]
  exact pow_pos hp.fltDenominator_Lz_rootPlus_pos _
theorem ofReal_rootPlus_mem_sfDomain (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    ((t.Q.rootPlus : ℝ) : ℂ) ∈ sfDomain (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) :=
  (mem_sfDomain_ofReal_iff A_t t.Q.rootPlus).mpr hp.fltDenominator_A_rootPlus_pos
lemma fltDenominator_A_inv_rootPlus_pos (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    0 < fltDenominator ((A_t⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) t.Q.rootPlus := by
  have hpos := hp.fltDenominator_A_rootPlus_pos
  have h := fltDenominator_inv_mul_self_of_flt_eq_self hpos.ne' hp.flt_A_rootPlus
  nlinarith [h, hpos]
theorem ofReal_rootPlus_mem_sfDomain_inv (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    ((t.Q.rootPlus : ℝ) : ℂ) ∈ sfDomain ((A_t⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) :=
  (mem_sfDomain_ofReal_iff A_t⁻¹ t.Q.rootPlus).mpr hp.fltDenominator_A_inv_rootPlus_pos
lemma one_lt_fltDenominator_Lz_rootPlus (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    1 < fltDenominator (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) t.Q.rootPlus := by
  have hu : (1 : ℝ) ≤ (t.towerConductorRatio : ℝ) := by
    exact_mod_cast t.towerConductorRatio_pos
  have hdisc : (0 : ℝ) < (t.Q.disc : ℝ) := by exact_mod_cast t.form_admissible.disc_pos
  have hsqrt : (0 : ℝ) < Real.sqrt t.Q.disc := Real.sqrt_pos.mpr hdisc
  have hdim : (3 : ℝ) < (t.triple.towerDimension : ℝ) := by
    exact_mod_cast t.triple.three_lt_towerDimension
  have h := hp.twice_fltDenominator_Lz_rootPlus
  nlinarith
lemma one_lt_fltDenominator_A_rootPlus (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    1 < fltDenominator (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) t.Q.rootPlus := by
  rw [hp.fltDenominator_A_rootPlus]
  exact one_lt_pow₀ hp.one_lt_fltDenominator_Lz_rootPlus (by omega)
lemma lowerLeft_A_ne_zero (hp : t.IsAssociatedStabilizerPair A_t Lz) :
    (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 ≠ 0 := by
  intro h0
  have hone := hp.one_lt_fltDenominator_A_rootPlus
  rw [fltDenominator, h0] at hone
  push_cast at hone
  have hdet : (A_t : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := A_t.2
  rw [Matrix.det_fin_two, h0] at hdet
  have h11 : (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = 1 ∨
      (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one'
      (by linarith : (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 *
        (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = 1) with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  rcases h11 with h | h <;> rw [h] at hone <;> norm_num at hone
lemma lowerLeft_A_pos (hp : t.IsAssociatedStabilizerPair A_t Lz) (ha : 0 < t.Q.a) :
    0 < (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 := by
  have hsign : Int.sign ((A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0) = 1 := by
    rw [← BinaryQF.signMatrix_of_lowerLeft_ne (hp.lowerLeft_A_ne_zero), hp.A_sign]
    exact Int.sign_eq_one_of_pos ha
  exact Int.sign_eq_one_iff_pos.mp hsign
end IsAssociatedStabilizerPair
end AdmissibleTuple
end SIC
end
end
