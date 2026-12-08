import Mathlib
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh
import Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.PolyPoisson
import Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.SingularTail
import Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.MajorArcMain

/-
Minor-arc bound, major-arc replacement bound, and Part 1 asymptotic theorem
under GRH for polynomial shifts P(m) = a m^2 + b m + c (a >= 1), adapted from
Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrh.
-/

open scoped BigOperators
open Complex MeasureTheory Filter Topology
open Conjectures.Goldbach
open Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.PolyPoisson
open Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.SingularTail
open Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.MajorArcMain

namespace Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.CircleMethod

noncomputable section

/-! ## Section 1: Minor-arc bound for `F_poly` -/

private lemma minor_beta_lower_bound {M R₀ q' : ℕ} {r' : ℤ} {α : ℝ}
    (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M) (hq1 : 1 ≤ q') (hqR : q' ≤ R₀)
    (hcop : Int.gcd r' q' = 1)
    (hα_Icc : α ∈ Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1))
    (hα_not : α ∉ ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀,
      SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2)
    (hβ_le : |2 * α - (r' : ℝ) / (q' : ℝ)| ≤ 1 / ((q' : ℝ) * (M : ℝ))) :
    (R₀ : ℝ) / (4 * (q' : ℝ) * (M : ℝ) ^ 2) ≤ |2 * α - (r' : ℝ) / (q' : ℝ)| := by
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr hR₀
  have hqpos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq1
  set β : ℝ := 2 * α - (r' : ℝ) / (q' : ℝ)
  set t : ℤ := (r' - 1) / (2 * (q' : ℤ))
  set rem_z : ℤ := HMod.hMod (r' - 1) (2 * (q' : ℤ)) + 1
  have h2qpos : (0 : ℤ) < 2 * (q' : ℤ) := by omega
  have hdiv_eq : 2 * (q' : ℤ) * t + rem_z = r' := by
    dsimp only [t, rem_z]
    have h := Int.mul_ediv_add_emod (r' - 1) (2 * (q' : ℤ))
    linarith
  have hrem_lo : 1 ≤ rem_z := by
    dsimp only [rem_z]; linarith [Int.emod_nonneg (r' - 1) h2qpos.ne']
  have hrem_hi : rem_z ≤ 2 * (q' : ℤ) := by
    dsimp only [rem_z]; linarith [Int.emod_lt_of_pos (r' - 1) h2qpos]
  set rem : ℕ := rem_z.toNat
  have hrem_eq : (rem : ℤ) = rem_z := Int.toNat_of_nonneg (by omega)
  have hrem1 : 1 ≤ rem := by omega
  have hrem2q : rem ≤ 2 * q' := by omega
  have ha_int : r' = 2 * (q' : ℤ) * t + (rem : ℤ) := by linarith
  have ha_eq : (r' : ℝ) / (2 * (q' : ℝ)) = (t : ℝ) + (rem : ℝ) / (2 * (q' : ℝ)) := by
    have h1 : (r' : ℝ) = 2 * (q' : ℝ) * (t : ℝ) + (rem : ℝ) := by exact_mod_cast ha_int
    rw [h1]; field_simp [hqpos.ne']
  have hγ_le : |α - ((t : ℝ) + (rem : ℝ) / (2 * (q' : ℝ)))| ≤ 1 / (2 * (q' : ℝ) * (M : ℝ)) := by
    have heq : α - ((t : ℝ) + (rem : ℝ) / (2 * (q' : ℝ))) = β / 2 := by
      rw [← ha_eq]; dsimp only [β]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |β| / 2 ≤ (1 / ((q' : ℝ) * (M : ℝ))) / 2 := by linarith
      _ = 1 / (2 * (q' : ℝ) * (M : ℝ)) := by ring
  rcases Set.mem_Icc.mp hα_Icc with ⟨hα_lo, hα_hi⟩
  have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
  have hqR_real : (q' : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hqR
  by_cases ht0 : t = 0
  · have hc_exists : ∃ (k : ℕ) (j : Fin 2), (q', k, j) ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀ ∧
        SingleNSquareShiftFiveHalvesGrhAux.arcCenter q' k j = (rem : ℝ) / (2 * (q' : ℝ)) := by
      have hcop_rem : Nat.Coprime rem q' := by
        have h1 : Int.gcd (rem : ℤ) q' = 1 := by
          have h2 : r' = (rem : ℤ) + (2 * t) * (q' : ℤ) := by linarith
          rw [h2] at hcop; simpa [Int.gcd_add_mul_left_right] using hcop
        simpa [Int.gcd] using h1
      by_cases hle : rem ≤ q'
      · refine ⟨rem, 0, ?_, by simp [SingleNSquareShiftFiveHalvesGrhAux.arcCenter]⟩
        rw [SingleNSquareShiftFiveHalvesGrhAux.mem_arcIndex]; exact ⟨hq1, hqR, hrem1, hle, hcop_rem⟩
      · refine ⟨rem - q', 1, ?_, ?_⟩
        · rw [SingleNSquareShiftFiveHalvesGrhAux.mem_arcIndex]
          have hgtq : q' < rem := Nat.lt_of_not_le hle
          refine ⟨hq1, hqR, Nat.sub_pos_of_lt hgtq, Nat.sub_le_of_le_add (by linarith : rem ≤ q' + q'), ?_⟩
          have hsum : (rem - q') + q' = rem := Nat.sub_add_cancel hgtq.le
          rw [← hsum] at hcop_rem
          simpa [Nat.coprime_add_self_right] using hcop_rem
        · have h10f : (1 : Fin 2) ≠ 0 := by decide
          simp only [SingleNSquareShiftFiveHalvesGrhAux.arcCenter, h10f, ite_false]
          have : ((rem - q' : ℕ) : ℝ) + (q' : ℝ) = (rem : ℝ) := by
            rw [Nat.cast_sub (Nat.le_of_not_ge hle)]; ring
          rw [this]
    obtain ⟨k, j, hmem, hcent⟩ := hc_exists
    have hnot_arc : α ∉ SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ q' k j := fun h =>
      hα_not (Set.mem_iUnion₂.mpr ⟨(q', k, j), hmem, h⟩)
    unfold SingleNSquareShiftFiveHalvesGrhAux.arcSet at hnot_arc
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot_arc
    have hrad_pos : 0 < SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ q' := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.arcRad; positivity
    have hgt : SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ q' <
        |α - SingleNSquareShiftFiveHalvesGrhAux.arcCenter q' k j| := by
      rcases hnot_arc with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have heq : |β| = 2 * |α - SingleNSquareShiftFiveHalvesGrhAux.arcCenter q' k j| := by
      have h1 : β = 2 * (α - SingleNSquareShiftFiveHalvesGrhAux.arcCenter q' k j) := by
        rw [show (t : ℝ) = 0 from by exact_mod_cast ht0, zero_add, ← hcent] at ha_eq
        dsimp only [β]
        rw [show (r' : ℝ) / (q' : ℝ) = 2 * ((r' : ℝ) / (2 * (q' : ℝ))) by ring, ha_eq]; ring
      rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [heq]
    have h2rad : (R₀ : ℝ) / (4 * (q' : ℝ) * (M : ℝ) ^ 2) = 2 * SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ q' := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.arcRad; ring
    linarith
  · by_cases htpos : 1 ≤ t
    · exfalso
      have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast htpos
      have hremR : (1 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem1
      have hlo : (1 : ℝ) + 1 / (2 * (q' : ℝ)) ≤ (t : ℝ) + (rem : ℝ) / (2 * (q' : ℝ)) := by
        linarith [div_le_div_of_nonneg_right hremR (show (0 : ℝ) ≤ 2 * (q' : ℝ) by positivity)]
      have habs := (abs_le.mp hγ_le).1
      have hgap : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1 / (2 * (q' : ℝ) * (M : ℝ)) < 1 / (2 * (q' : ℝ)) := by
        have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        have h1 : 1 / (2 * (q' : ℝ) * (M : ℝ)) ≤ 1 / (4 * (q' : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        have h2 : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) < 1 / (4 * (q' : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hhalf : 1 / (4 * (q' : ℝ)) + 1 / (4 * (q' : ℝ)) = 1 / (2 * (q' : ℝ)) := by ring
        linarith
      linarith
    · have htneg : t ≤ -1 := by omega
      by_cases hzero : t = -1 ∧ rem = 2 * q'
      · have ha0 : r' = 0 := by
          rcases hzero with ⟨ht1, hrem2⟩
          rw [ht1, hrem2] at ha_int; push_cast at ha_int; linarith
        have hβeq : β = 2 * α := by dsimp only [β]; rw [ha0]; simp
        have hδnn : (0 : ℝ) ≤ (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) := by positivity
        rw [hβeq, abs_of_nonneg (by linarith)]
        have h1 : (R₀ : ℝ) / (4 * (q' : ℝ) * (M : ℝ) ^ 2) ≤ (R₀ : ℝ) / (2 * (M : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_left hR₀pos.le (by positivity) ?_
          have : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq1
          nlinarith
        have h2 : (R₀ : ℝ) / (2 * (M : ℝ) ^ 2) = 2 * ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) := by ring
        linarith
      · exfalso
        have hiz : 2 * (q' : ℤ) * t + (rem : ℤ) ≤ -1 := by
          by_cases ht1 : t = -1
          · have hne : rem ≠ 2 * q' := fun h => hzero ⟨ht1, h⟩
            have hlt : (rem : ℤ) < 2 * (q' : ℤ) := by omega
            rw [ht1]; linarith
          · have ht2 : t ≤ -2 := by omega
            have hq0z : (1 : ℤ) ≤ (q' : ℤ) := by exact_mod_cast hq1
            have hremz : (rem : ℤ) ≤ 2 * (q' : ℤ) := by exact_mod_cast hrem2q
            nlinarith
        have hir : 2 * (q' : ℝ) * (t : ℝ) + (rem : ℝ) ≤ -1 := by exact_mod_cast hiz
        have hnum_le : (t : ℝ) + (rem : ℝ) / (2 * (q' : ℝ)) ≤ -(1 / (2 * (q' : ℝ))) := by
          have h1 : (t : ℝ) + (rem : ℝ) / (2 * (q' : ℝ)) =
              (2 * (q' : ℝ) * (t : ℝ) + (rem : ℝ)) / (2 * (q' : ℝ)) := by field_simp [hqpos.ne']
          rw [h1]
          calc (2 * (q' : ℝ) * (t : ℝ) + (rem : ℝ)) / (2 * (q' : ℝ))
              ≤ (-1 : ℝ) / (2 * (q' : ℝ)) := div_le_div_of_nonneg_right hir (by positivity)
            _ = -(1 / (2 * (q' : ℝ))) := by ring
        have habs := (abs_le.mp hγ_le).2
        have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        have hgap : 1 / (2 * (q' : ℝ) * (M : ℝ)) < 1 / (2 * (q' : ℝ)) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
        have hδ0 : (0 : ℝ) < (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) := by positivity
        linarith

private lemma minor_F_poly_bound {a : ℕ} {b c_poly : ℤ} (ha : 1 ≤ a)
    {φ : ℝ → ℝ} {C_pois : ℝ} (hCpois : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (r : ℤ) (α : ℝ),
      max 2 (4 * (b.natAbs + 1)) ≤ M → 1 ≤ q → q ≤ M → Int.gcd r q = 1 →
      let θ : ℝ := 2 * (a : ℝ) * α
      let β : ℝ := θ - (r : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖F_poly a b c_poly φ M α‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * a * q ≤ M → |β| ≤ 1 / (10 * (a : ℝ) * (q : ℝ) * (M : ℝ)) →
        ‖F_poly a b c_poly φ M α‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {M R₀ : ℕ} (hMmin : max 2 (4 * (b.natAbs + 1)) ≤ M) (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    {α : ℝ}
    (hα_Icc : α ∈ Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1))
    (hα_not : α ∉ ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀,
      SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2) :
    ‖F_poly a b c_poly φ M α‖ ≤
      C_pois * (2 * Real.sqrt (a : ℝ) * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) := by
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hMmin
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr hR₀
  obtain ⟨q_rat, hq_approx, hq_den⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le (2 * (a : ℝ) * α) (n := M) (by omega)
  set q : ℕ := q_rat.den
  set r : ℤ := q_rat.num
  have hq1 : 1 ≤ q := q_rat.pos
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hcop : Int.gcd r q = 1 := q_rat.reduced
  have hqcast : (q_rat : ℝ) = (r : ℝ) / (q : ℝ) := Rat.cast_def q_rat
  set β : ℝ := 2 * (a : ℝ) * α - (r : ℝ) / (q : ℝ)
  have hβ_le : |β| ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
    have h1 : |β| ≤ 1 / (((M : ℝ) + 1) * (q : ℝ)) := by simpa [β, hqcast, q] using hq_approx
    have h2 : 1 / (((M : ℝ) + 1) * (q : ℝ)) ≤ 1 / ((q : ℝ) * (M : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    exact h1.trans h2
  have hP1 := (hPois M q r α hMmin hq1 hq_den hcop).1 hβ_le
  -- Reduce r / (a * q) = r' / q'
  set g : ℕ := Int.gcd r (a * q)
  have haq_pos : 0 < a * q := Nat.mul_pos ha hq1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r.natAbs haq_pos
  have hg_dvd_aq : g ∣ a * q := Nat.gcd_dvd_right r.natAbs (a * q)
  have hg_dvd_r : (g : ℤ) ∣ r := by
    simpa [g] using Int.gcd_dvd_left r ((a * q : ℕ) : ℤ)
  set q' : ℕ := (a * q) / g
  set r' : ℤ := r / (g : ℤ)
  have hq'1 : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd haq_pos hg_dvd_aq) hg_pos
  have hq'pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'1
  have hq'_le_aq : q' ≤ a * q := Nat.div_le_self (a * q) g
  have hmul_q' : g * q' = a * q := Nat.mul_div_cancel' hg_dvd_aq
  have hmul_r' : (g : ℤ) * r' = r := Int.mul_ediv_cancel' hg_dvd_r
  have hcop' : Int.gcd r' q' = 1 := by
    have hnat : r.natAbs = g * r'.natAbs := by
      have := congrArg Int.natAbs hmul_r'
      simpa [Int.natAbs_mul] using this.symm
    have hr'nat : r'.natAbs = r.natAbs / g := by
      rw [hnat, Nat.mul_div_right _ hg_pos]
    show Nat.gcd r'.natAbs q' = 1
    rw [hr'nat]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac_eq : (r' : ℝ) / (q' : ℝ) = (r : ℝ) / ((a : ℝ) * (q : ℝ)) := by
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hr_R : (g : ℝ) * (r' : ℝ) = (r : ℝ) := by exact_mod_cast hmul_r'
    have hq_R : (g : ℝ) * (q' : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast hmul_q'
    rw [← hr_R, ← hq_R]
    field_simp [hg_ne, hq'pos.ne']
  have hβ'_eq : 2 * α - (r' : ℝ) / (q' : ℝ) = β / (a : ℝ) := by
    rw [hfrac_eq]; dsimp only [β]; field_simp [hapos.ne']
  have hβ'_le : |2 * α - (r' : ℝ) / (q' : ℝ)| ≤ 1 / ((q' : ℝ) * (M : ℝ)) := by
    rw [hβ'_eq, abs_div, abs_of_pos hapos]
    calc |β| / (a : ℝ) ≤ (1 / ((q : ℝ) * (M : ℝ))) / (a : ℝ) :=
          div_le_div_of_nonneg_right hβ_le hapos.le
      _ = 1 / (((a : ℝ) * (q : ℝ)) * (M : ℝ)) := by ring
      _ ≤ 1 / ((q' : ℝ) * (M : ℝ)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have haq_ge : (q' : ℝ) ≤ (a : ℝ) * (q : ℝ) := by exact_mod_cast hq'_le_aq
          exact mul_le_mul_of_nonneg_right haq_ge hMpos.le
  have hden_ge : (R₀ : ℝ) / (4 * (a : ℝ)) ≤ (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) := by
    by_cases hqR : R₀ < q'
    · have hqR' : (R₀ : ℝ) ≤ (a : ℝ) * (q : ℝ) := by exact_mod_cast (hqR.le.trans hq'_le_aq)
      have h1 : (R₀ : ℝ) / (4 * (a : ℝ)) ≤ (q : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 * |β| := by positivity
      nlinarith
    · push Not at hqR
      have hβ'_ge := minor_beta_lower_bound hR₀ h10 hq'1 hqR hcop' hα_Icc hα_not hβ'_le
      rw [hβ'_eq, abs_div, abs_of_pos hapos] at hβ'_ge
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hq'R : (q' : ℝ) ≤ (a : ℝ) * (q : ℝ) := by exact_mod_cast hq'_le_aq
      have h1 : (R₀ : ℝ) / 4 ≤ (q : ℝ) * ((M : ℝ) ^ 2 * |β|) := by
        have hstep : (R₀ : ℝ) / 4 = (q' : ℝ) * ((M : ℝ) ^ 2 * ((R₀ : ℝ) / (4 * (q' : ℝ) * (M : ℝ) ^ 2))) := by
          field_simp [hq'pos.ne', hMpos.ne']
        rw [hstep]
        calc (q' : ℝ) * ((M : ℝ) ^ 2 * ((R₀ : ℝ) / (4 * (q' : ℝ) * (M : ℝ) ^ 2)))
            ≤ (q' : ℝ) * ((M : ℝ) ^ 2 * (|β| / (a : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ'_ge (sq_nonneg _)) hq'pos.le
          _ ≤ ((a : ℝ) * (q : ℝ)) * ((M : ℝ) ^ 2 * (|β| / (a : ℝ))) :=
              mul_le_mul_of_nonneg_right hq'R (by positivity)
          _ = (q : ℝ) * ((M : ℝ) ^ 2 * |β|) := by field_simp [hapos.ne']
      have h2 : (R₀ : ℝ) / (4 * (a : ℝ)) ≤ (R₀ : ℝ) / 4 := by
        exact div_le_div_of_nonneg_left hR₀pos.le (by norm_num) (by linarith)
      nlinarith
  have hsqrt_ge : Real.sqrt (R₀ : ℝ) / (2 * Real.sqrt (a : ℝ)) ≤
      Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) := by
    have h1 : Real.sqrt ((R₀ : ℝ) / (4 * (a : ℝ))) = Real.sqrt (R₀ : ℝ) / (2 * Real.sqrt (a : ℝ)) := by
      rw [Real.sqrt_div hR₀pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [← h1]; exact Real.sqrt_le_sqrt hden_ge
  have hdiv_le : (M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) ≤
      2 * Real.sqrt (a : ℝ) * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by
    have h1 := div_le_div_of_nonneg_left hMpos.le
      (by positivity : (0 : ℝ) < Real.sqrt (R₀ : ℝ) / (2 * Real.sqrt (a : ℝ))) hsqrt_ge
    calc (M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|))
        ≤ (M : ℝ) / (Real.sqrt (R₀ : ℝ) / (2 * Real.sqrt (a : ℝ))) := h1
      _ = 2 * Real.sqrt (a : ℝ) * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by
          field_simp [(Real.sqrt_pos.mpr hR₀pos).ne', (Real.sqrt_pos.mpr hapos).ne']
  calc ‖F_poly a b c_poly φ M α‖
      ≤ C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ)) := hP1
    _ ≤ C_pois * (2 * Real.sqrt (a : ℝ) * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) := by nlinarith

private lemma minor_integral_bound_poly {a : ℕ} {b c_poly : ℤ} (ha : 1 ≤ a)
    {W φ : ℝ → ℝ} {KW0 C_pois : ℝ}
    (hKW0 : 0 ≤ KW0) (hWbdd : ∀ x : ℝ, |W x| ≤ KW0) (hCpois : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (r : ℤ) (α : ℝ),
      max 2 (4 * (b.natAbs + 1)) ≤ M → 1 ≤ q → q ≤ M → Int.gcd r q = 1 →
      let θ : ℝ := 2 * (a : ℝ) * α
      let β : ℝ := θ - (r : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖F_poly a b c_poly φ M α‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * a * q ≤ M → |β| ≤ 1 / (10 * (a : ℝ) * (q : ℝ) * (M : ℝ)) →
        ‖F_poly a b c_poly φ M α‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {N M R₀ : ℕ} (hN : 2 ≤ N) (hMmin : max 2 (4 * (b.natAbs + 1)) ≤ M)
    (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M) :
    let δ₀ : ℝ := (R₀ : ℝ) / (4 * (M : ℝ) ^ 2)
    let majorSet : Set ℝ := ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀,
      SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2
    let minorSet : Set ℝ := Set.Icc δ₀ (δ₀ + 1) \ majorSet
    ‖∫ α in minorSet, SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * F_poly a b c_poly φ M α *
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)‖ ≤
      C_pois * (2 * Real.sqrt (a : ℝ) * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) *
        (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) := by
  intro δ₀ majorSet minorSet
  set B : ℝ := C_pois * (2 * Real.sqrt (a : ℝ) * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ))
  have hBnn : 0 ≤ B := by dsimp only [B]; positivity
  have hPcont : Continuous (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) :=
    (continuous_norm.comp (SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N)).pow 2
  have hFcont : Continuous (fun α : ℝ =>
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * F_poly a b c_poly φ M α *
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)) :=
    (((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).pow 2).mul
      (F_poly_continuous a b c_poly φ M)).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul continuous_id))
  have hminor_sub : minorSet ⊆ Set.Icc δ₀ (δ₀ + 1) := Set.diff_subset
  have hminor_meas : MeasurableSet minorSet :=
    measurableSet_Icc.diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurableSet_Icc)
  have hint_P_Icc : IntegrableOn (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2)
      (Set.Icc δ₀ (δ₀ + 1)) volume :=
    hPcont.continuousOn.integrableOn_Icc
  have hint_P_minor : IntegrableOn (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2)
      minorSet volume :=
    hint_P_Icc.mono_set hminor_sub
  have hint_F_minor : IntegrableOn (fun α : ℝ =>
      ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * F_poly a b c_poly φ M α *
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)‖) minorSet volume :=
    (continuous_norm.comp hFcont).continuousOn.integrableOn_Icc.mono_set hminor_sub
  have hpt : ∀ α ∈ minorSet,
      ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * F_poly a b c_poly φ M α *
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)‖ ≤
      B * ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 := by
    intro α hα
    rw [norm_mul, norm_mul, norm_pow, SingleNSquareShiftFiveHalvesGrhAux.norm_e, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (minor_F_poly_bound ha hCpois hPois hMmin hR₀ h10 hα.1 hα.2) (sq_nonneg _)
  have hPper : Function.Periodic (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) 1 := by
    intro α; dsimp only; rw [SingleNSquareShiftFiveHalvesGrhAux.P_sum_periodic W N α]
  have hIcc_eq : ∫ α in Set.Icc δ₀ (δ₀ + 1), ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 =
      intervalIntegral (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) 0 1 volume := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : δ₀ ≤ δ₀ + 1),
      hPper.intervalIntegral_add_eq δ₀ 0, zero_add]
  calc ‖∫ α in minorSet, SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * F_poly a b c_poly φ M α *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)‖
      ≤ ∫ α in minorSet, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * F_poly a b c_poly φ M α *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in minorSet, B * ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 :=
        setIntegral_mono_on hint_F_minor (hint_P_minor.const_mul B) hminor_meas hpt
    _ = B * ∫ α in minorSet, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 :=
        MeasureTheory.integral_const_mul B _
    _ ≤ B * ∫ α in Set.Icc δ₀ (δ₀ + 1), ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hint_P_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (MeasureTheory.ae_of_all volume fun _ hx => hminor_sub hx)) hBnn
    _ = B * intervalIntegral (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) 0 1 volume := by
        rw [hIcc_eq]
    _ ≤ B * (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (parseval_P_W_le hKW0 hWbdd N hN) hBnn

/-! ## Section 2: Major-arc replacement bound with single cut at `Δ₁ = M / N` -/

private lemma integral_inv_pow4_le {x₀ x₁ : ℝ} (ha : 0 < x₀) (hab : x₀ ≤ x₁) :
    intervalIntegral (fun β : ℝ => (1 : ℝ) / β ^ 4) x₀ x₁ volume ≤ 1 / (3 * x₀ ^ 3) := by
  have hderiv : ∀ x ∈ Set.uIcc x₀ x₁,
      HasDerivAt (fun t : ℝ => -(1 : ℝ) / (3 * t ^ 3)) ((1 : ℝ) / x ^ 4) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun t : ℝ => t ^ (3 : ℕ)) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 3) (9 * x ^ 2) x := by
      convert h1.const_mul (3 : ℝ) using 1; ring
    have h3 := (hasDerivAt_const x (-1 : ℝ)).div h2 (by positivity : 3 * x ^ 3 ≠ 0)
    convert h3 using 1
    field_simp [hxpos.ne']; ring
  have hcont : ContinuousOn (fun β : ℝ => (1 : ℝ) / β ^ 4) (Set.uIcc x₀ x₁) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact (continuousAt_const.div (continuousAt_id.pow 4) (pow_pos hxpos 4).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hbpos : 0 < x₁ := lt_of_lt_of_le ha hab
  have hnn : 0 ≤ 1 / (3 * x₁ ^ 3) := by positivity
  have hsub : -(1 : ℝ) / (3 * x₁ ^ 3) - -(1 : ℝ) / (3 * x₀ ^ 3) =
      1 / (3 * x₀ ^ 3) - 1 / (3 * x₁ ^ 3) := by ring
  linarith

private lemma outer_Marc_sq_integral_le {W : ℝ → ℝ} {KW2 : ℝ} (hKW2 : 0 ≤ KW2)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    {N q : ℕ} (hN : 20 ≤ N) (hq : 1 ≤ q) {x₀ x₁ : ℝ} (ha : 0 < x₀) (hab : x₀ ≤ x₁) (hb : x₁ ≤ 1 / 2) :
    intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) x₀ x₁ volume ≤
      KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * x₀ ^ 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hmu_le : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree q
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  have hpt : ∀ β ∈ Set.Icc x₀ x₁,
      ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2 ≤ (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * ((1 : ℝ) / β ^ 4) := by
    intro β hβ
    have hβpos : 0 < β := lt_of_lt_of_le ha hβ.1
    have hβabs : |β| ≤ 1 / 2 := by rw [abs_of_pos hβpos]; exact le_trans hβ.2 hb
    have hV := SingleNMajorMainAndSieveL2Aux.norm_V_le hKW2 hWsupp hW2nd hN hβpos.ne' hβabs
    have hM_le : ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ≤ KW2 / (16 * (N : ℝ) * β ^ 2) := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hphi_pos]
      have hcoef : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| / (Nat.totient q : ℝ) ≤ 1 := by
        rw [div_le_one hphi_pos]; linarith
      calc |((ArithmeticFunction.moebius q : ℤ) : ℝ)| / (Nat.totient q : ℝ) *
              ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖
          ≤ 1 * (KW2 / (16 * (N : ℝ) * β ^ 2)) :=
            mul_le_mul hcoef hV (norm_nonneg _) zero_le_one
        _ = KW2 / (16 * (N : ℝ) * β ^ 2) := one_mul _
    calc ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2
        ≤ (KW2 / (16 * (N : ℝ) * β ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM_le 2
      _ = (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * ((1 : ℝ) / β ^ 4) := by ring
  have hMcont : Continuous (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) :=
    (continuous_norm.comp (SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q)).pow 2
  have hRcont : ContinuousOn (fun β : ℝ => (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * ((1 : ℝ) / β ^ 4))
      (Set.uIcc x₀ x₁) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 4) (pow_pos hxpos 4).ne')).continuousWithinAt
  calc intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) x₀ x₁ volume
      ≤ intervalIntegral (fun β : ℝ => (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * ((1 : ℝ) / β ^ 4)) x₀ x₁ volume :=
        intervalIntegral.integral_mono_on hab (hMcont.intervalIntegrable _ _)
          hRcont.intervalIntegrable hpt
    _ = (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * intervalIntegral (fun β : ℝ => (1 : ℝ) / β ^ 4) x₀ x₁ volume :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * (1 / (3 * x₀ ^ 3)) :=
        mul_le_mul_of_nonneg_left (integral_inv_pow4_le ha hab) (by positivity)
    _ = KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * x₀ ^ 3) := by ring

private lemma outer_Marc_sq_neg_le {W : ℝ → ℝ} {KW2 : ℝ} (hKW2 : 0 ≤ KW2)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    {N q : ℕ} (hN : 20 ≤ N) (hq : 1 ≤ q) {x₀ x₁ : ℝ} (ha : 0 < x₀) (hab : x₀ ≤ x₁) (hb : x₁ ≤ 1 / 2) :
    intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-x₁) (-x₀) volume ≤
      KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * x₀ ^ 3) := by
  have heven : ∀ β : ℝ, ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q (-β)‖ =
      ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ := by
    intro β
    have hconj : SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q (-β) =
        starRingEnd ℂ (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β) := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn
      rw [map_mul, Complex.conj_ofReal, map_sum]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun n _ => ?_)
      rw [map_mul, Complex.conj_ofReal, SingleNSquareShiftFiveHalvesGrhAux.conj_e]
      exact congrArg (_ * ·) (congrArg SingleNSquareShiftFiveHalvesGrhAux.e (by ring))
    rw [hconj, Complex.norm_conj]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (a := x₀) (b := x₁)
  have heq : intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-x₁) (-x₀) volume =
      intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) x₀ x₁ volume := by
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun β _ => congrArg (· ^ 2) (heven β)
  rw [heq]
  exact outer_Marc_sq_integral_le hKW2 hWsupp hW2nd hN hq ha hab hb

private lemma sum_inv_sqrt_le (L : ℕ) :
    ∑ q ∈ Finset.Icc 1 L, (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
  induction L with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hk1 : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
        push_cast at h1 ⊢; nlinarith
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        linarith
      rw [div_le_iff₀ hk1]; nlinarith
    linarith

private lemma per_q_replacement_cut_bound {W : ℝ → ℝ} {KW0 KW2 C_gal : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW2 : 0 ≤ KW2) (hCgal : 0 < C_gal)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x : ℝ, |W x| ≤ KW0)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    {N M R₀ q : ℕ} (hN20 : 20 ≤ N) (hM1 : 1 ≤ M) (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    (hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ)) (hq1 : 1 ≤ q) (hq2R : q ≤ 2 * R₀)
    (hGalN : ∀ (q' : ℕ) (Δ : ℝ), 1 ≤ q' → q' ≤ 2 * R₀ → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q' : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        ∑ k ∈ (Finset.Icc 1 q').filter (fun k => Nat.Coprime k q'),
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q' : ℝ) + β) -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q' β‖ ^ 2)
        (-Δ) Δ volume ≤
      C_gal * (q' : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :
    let Δ_q : ℝ := (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)
    intervalIntegral (fun β : ℝ =>
      ∑ k ∈ (Finset.Icc 1 q).filter (fun k => Nat.Coprime k q),
        ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
      (-Δ_q) Δ_q volume ≤
    C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) +
    2 * Real.sqrt C_gal * KW0 * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
    (Real.sqrt C_gal * KW2 / 8) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
      ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by
  intro Δ_q
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
  have hq2Rr : (q : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hq2R
  have hΔq_pos : 0 < Δ_q := by dsimp only [Δ_q]; positivity
  have hΔq_lo : 1 / (N : ℝ) ≤ Δ_q := by
    dsimp only [Δ_q]
    rw [div_le_div_iff₀ hNpos (by positivity)]
    have hqM : 4 * (q : ℝ) * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith
    have hM34 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 := by
      have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith [pow_nonneg hMpos.le 3]
    have hR1 : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
    nlinarith
  have hΔq_hi : Δ_q ≤ 1 / (2 * (q : ℝ)) := by
    dsimp only [Δ_q]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hRleM2 : (R₀ : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_pos hqpos hMpos]
  have hΔq_half : Δ_q ≤ 1 / 2 := le_trans hΔq_hi (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith)
  let A_q := (Finset.Icc 1 q).filter (fun k => Nat.Coprime k q)
  have hAcard : (A_q.card : ℝ) = (Nat.totient q : ℝ) := by exact_mod_cast SingleNSquareShiftFiveHalvesGrhAux.card_coprime_Icc q hq1
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hphi_le_q : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  let D2 : ℝ → ℝ := fun β => ∑ k ∈ A_q,
    ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2
  let M2 : ℝ → ℝ := fun β => (Nat.totient q : ℝ) * ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2
  have hD2_cont : Continuous D2 := SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun k _ =>
    (continuous_norm.comp (((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp
      (continuous_const.add continuous_id)).sub (SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q))).pow 2
  have hM2_cont : Continuous M2 :=
    continuous_const.mul ((continuous_norm.comp (SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q)).pow 2)
  have hLHS_cont : Continuous (fun β : ℝ =>
      ∑ k ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) ^ 2 -
        SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖) :=
    SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun k _ =>
      continuous_norm.comp ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp
        (continuous_const.add continuous_id)).pow 2).sub ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q).pow 2))
  have hpw : ∀ β : ℝ,
      (∑ k ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) ^ 2 -
        SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖) ≤
      D2 β + 2 * (Real.sqrt (D2 β) * Real.sqrt (M2 β)) := by
    intro β
    have hterm : ∀ k ∈ A_q,
        ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖ ≤
        ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2 +
        2 * (‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ *
          ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖) := by
      intro k _
      set u := SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β
      set v := SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β
      have hiden : SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) ^ 2 - v ^ 2 = u ^ 2 + 2 * (u * v) := by
        dsimp only [u]; ring
      rw [hiden]
      calc ‖u ^ 2 + 2 * (u * v)‖
          ≤ ‖u ^ 2‖ + ‖(2 : ℂ) * (u * v)‖ := norm_add_le _ _
        _ = ‖u‖ ^ 2 + 2 * (‖u‖ * ‖v‖) := by rw [norm_pow, norm_mul, norm_mul]; norm_num
    have hcs : ∑ k ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ *
        ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ≤ Real.sqrt (D2 β) * Real.sqrt (M2 β) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq A_q
        (fun k => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖)
        (fun _ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖)
      have hsumM : ∑ _k ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2 = M2 β := by
        rw [Finset.sum_const, nsmul_eq_mul, hAcard]
      rw [hsumM] at hsq
      have hsqrt := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsqrt
    calc ∑ k ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) ^ 2 -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖
        ≤ ∑ k ∈ A_q, (‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2 +
            2 * (‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ *
              ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖)) := Finset.sum_le_sum hterm
      _ = D2 β + 2 * ∑ k ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ *
            ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ D2 β + 2 * (Real.sqrt (D2 β) * Real.sqrt (M2 β)) := by linarith
  have hsq_int : intervalIntegral D2 (-Δ_q) Δ_q volume ≤
      C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) := by
    have hg := hGalN q Δ_q hq1 hq2R hΔq_lo hΔq_hi
    have heq : C_gal * (q : ℝ) * Δ_q * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 =
        C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) := by
      dsimp only [Δ_q]; field_simp [hqpos.ne', hMpos.ne']
    linarith
  set Δ₁ : ℝ := min Δ_q ((M : ℝ) / (N : ℝ))
  have hΔ₁_pos : 0 < Δ₁ := lt_min hΔq_pos (div_pos hMpos hNpos)
  have hΔ₁_lo : 1 / (N : ℝ) ≤ Δ₁ := le_min hΔq_lo (div_le_div_of_nonneg_right (by exact_mod_cast hM1) hNpos.le)
  have hΔ₁_le_Δq : Δ₁ ≤ Δ_q := min_le_left _ _
  have hΔ₁_le_MN : Δ₁ ≤ (M : ℝ) / (N : ℝ) := min_le_right _ _
  have hΔ₁_hi : Δ₁ ≤ 1 / (2 * (q : ℝ)) := le_trans hΔ₁_le_Δq hΔq_hi
  have hΔ₁_half : Δ₁ ≤ 1 / 2 := le_trans hΔ₁_le_Δq hΔq_half
  have hinner_cross :
      intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ₁) Δ₁ volume ≤
      Real.sqrt C_gal * KW0 * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have hcs := SingleNSquareShiftFiveHalvesGrhAux.integral_mul_le_sqrt_mul_sqrt (by linarith : -Δ₁ ≤ Δ₁)
      (fun β => Real.sqrt (D2 β)) (fun β => Real.sqrt (M2 β))
      (Real.continuous_sqrt.comp hD2_cont) (Real.continuous_sqrt.comp hM2_cont)
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    have hD_sq : intervalIntegral (fun β => Real.sqrt (D2 β) ^ 2) (-Δ₁) Δ₁ volume ≤
        C_gal * (q : ℝ) * (M : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have heq : (fun β => Real.sqrt (D2 β) ^ 2) = D2 := by
        ext β; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [heq]
      have hg := hGalN q Δ₁ hq1 hq2R hΔ₁_lo hΔ₁_hi
      calc intervalIntegral D2 (-Δ₁) Δ₁ volume
          ≤ C_gal * (q : ℝ) * Δ₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hg
        _ ≤ C_gal * (q : ℝ) * ((M : ℝ) / (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by gcongr
        _ = C_gal * (q : ℝ) * (M : ℝ) * (Real.log (N : ℝ)) ^ 2 := by field_simp [hNpos.ne']
    have hM_sq : intervalIntegral (fun β => Real.sqrt (M2 β) ^ 2) (-Δ₁) Δ₁ volume ≤
        KW0 ^ 2 * (N : ℝ) := by
      have heq : (fun β => Real.sqrt (M2 β) ^ 2) = M2 := by
        ext β; exact Real.sq_sqrt (by dsimp only [M2]; positivity)
      rw [heq]
      have hpm := parseval_Marc_W_le hKW0 hWbdd N q hq1 Δ₁ hΔ₁_pos.le hΔ₁_half
      have h1 : intervalIntegral M2 (-Δ₁) Δ₁ volume =
          (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ₁) Δ₁ volume :=
        intervalIntegral.integral_const_mul _ _
      rw [h1]
      calc (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ₁) Δ₁ volume
          ≤ (Nat.totient q : ℝ) * (KW0 ^ 2 * (N : ℝ) / (Nat.totient q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hpm (by positivity)
        _ = KW0 ^ 2 * (N : ℝ) / (Nat.totient q : ℝ) := by field_simp [(by linarith : (Nat.totient q : ℝ) ≠ 0)]
        _ ≤ KW0 ^ 2 * (N : ℝ) := div_le_self (by positivity) hphi_ge1
    have hsq1 : Real.sqrt (intervalIntegral (fun β => Real.sqrt (D2 β) ^ 2) (-Δ₁) Δ₁ volume) ≤
        Real.sqrt C_gal * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by
      calc Real.sqrt _
          ≤ Real.sqrt (C_gal * (q : ℝ) * (M : ℝ) * (Real.log (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hD_sq
        _ = Real.sqrt C_gal * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity), Real.sqrt_sq hlogN]
    have hsq2 : Real.sqrt (intervalIntegral (fun β => Real.sqrt (M2 β) ^ 2) (-Δ₁) Δ₁ volume) ≤
        KW0 * Real.sqrt (N : ℝ) := by
      calc Real.sqrt _
          ≤ Real.sqrt (KW0 ^ 2 * (N : ℝ)) := Real.sqrt_le_sqrt hM_sq
        _ = KW0 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKW0]
    calc intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ₁) Δ₁ volume
        ≤ Real.sqrt (intervalIntegral (fun β => Real.sqrt (D2 β) ^ 2) (-Δ₁) Δ₁ volume) *
          Real.sqrt (intervalIntegral (fun β => Real.sqrt (M2 β) ^ 2) (-Δ₁) Δ₁ volume) := hcs
      _ ≤ (Real.sqrt C_gal * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) *
          (KW0 * Real.sqrt (N : ℝ)) := mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt C_gal * KW0 * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
  have houter_cross :
      intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ_q) (-Δ₁) volume +
      intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) Δ₁ Δ_q volume ≤
      (Real.sqrt C_gal * KW2 / 16) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
        ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by
    by_cases hcut : Δ_q ≤ (M : ℝ) / (N : ℝ)
    · have hΔeq : Δ₁ = Δ_q := min_eq_left hcut
      rw [hΔeq, intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero]
      positivity
    · push Not at hcut
      have hΔeq : Δ₁ = (M : ℝ) / (N : ℝ) := min_eq_right hcut.le
      have hD_pos_sub : intervalIntegral D2 Δ₁ Δ_q volume ≤
          C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hD2_cont.intervalIntegrable (-Δ_q) Δ₁ (μ := volume))
          (hD2_cont.intervalIntegrable Δ₁ Δ_q (μ := volume))
        have h2 : 0 ≤ intervalIntegral D2 (-Δ_q) Δ₁ volume :=
          intervalIntegral.integral_nonneg (by linarith only [hΔ₁_pos, hΔq_pos]) fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [h1, h2, hsq_int]
      have hD_neg_sub : intervalIntegral D2 (-Δ_q) (-Δ₁) volume ≤
          C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hD2_cont.intervalIntegrable (-Δ_q) (-Δ₁) (μ := volume))
          (hD2_cont.intervalIntegrable (-Δ₁) Δ_q (μ := volume))
        have h2 : 0 ≤ intervalIntegral D2 (-Δ₁) Δ_q volume :=
          intervalIntegral.integral_nonneg (by linarith only [hΔ₁_pos, hΔq_pos]) fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [h1, h2, hsq_int]
      have hM_pos_sub : intervalIntegral M2 Δ₁ Δ_q volume ≤
          (q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3) := by
        have h1 : intervalIntegral M2 Δ₁ Δ_q volume =
            (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) Δ₁ Δ_q volume :=
          intervalIntegral.integral_const_mul _ _
        rw [h1]
        have hout : intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) Δ₁ Δ_q volume ≤
            KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * ((M : ℝ) / (N : ℝ)) ^ 3) := by
          have ho := outer_Marc_sq_integral_le hKW2 hWsupp hW2nd hN20 hq1 hΔ₁_pos hΔ₁_le_Δq hΔq_half
          rwa [← hΔeq]
        calc (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) Δ₁ Δ_q volume
            ≤ (q : ℝ) * (KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * ((M : ℝ) / (N : ℝ)) ^ 3)) :=
              mul_le_mul hphi_le_q hout (intervalIntegral.integral_nonneg hΔ₁_le_Δq fun _ _ => sq_nonneg _) hqpos.le
          _ = (q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3) := by field_simp [hNpos.ne', hMpos.ne']
      have hM_neg_sub : intervalIntegral M2 (-Δ_q) (-Δ₁) volume ≤
          (q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3) := by
        have h1 : intervalIntegral M2 (-Δ_q) (-Δ₁) volume =
            (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ_q) (-Δ₁) volume :=
          intervalIntegral.integral_const_mul _ _
        rw [h1]
        have hout : intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ_q) (-Δ₁) volume ≤
            KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * ((M : ℝ) / (N : ℝ)) ^ 3) := by
          have ho := outer_Marc_sq_neg_le hKW2 hWsupp hW2nd hN20 hq1 hΔ₁_pos hΔ₁_le_Δq hΔq_half
          rwa [← hΔeq]
        calc (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ_q) (-Δ₁) volume
            ≤ (q : ℝ) * (KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * ((M : ℝ) / (N : ℝ)) ^ 3)) :=
              mul_le_mul hphi_le_q hout (intervalIntegral.integral_nonneg (by linarith only [hΔ₁_le_Δq]) fun _ _ => sq_nonneg _) hqpos.le
          _ = (q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3) := by field_simp [hNpos.ne', hMpos.ne']
      have hone_side : ∀ {u v : ℝ}, u ≤ v →
          intervalIntegral D2 u v volume ≤ C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) →
          intervalIntegral M2 u v volume ≤ (q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3) →
          intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) u v volume ≤
            (Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
              ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by
        intro u v huv hDu hMu
        have hcs := SingleNSquareShiftFiveHalvesGrhAux.integral_mul_le_sqrt_mul_sqrt huv
          (fun β => Real.sqrt (D2 β)) (fun β => Real.sqrt (M2 β))
          (Real.continuous_sqrt.comp hD2_cont) (Real.continuous_sqrt.comp hM2_cont)
          (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
        have hDsq : (fun β => Real.sqrt (D2 β) ^ 2) = D2 := by
          ext β; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hMsq : (fun β => Real.sqrt (M2 β) ^ 2) = M2 := by
          ext β; exact Real.sq_sqrt (by dsimp only [M2]; positivity)
        rw [hDsq, hMsq] at hcs
        have hprod :
            (C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2)) *
            ((q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3)) ≤
            ((Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
              ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ))) ^ 2 := by
          have hrhs :
              ((Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
                ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ))) ^ 2 =
              (C_gal * KW2 ^ 2 * (q : ℝ) * (R₀ : ℝ) * (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2) /
                (1024 * (M : ℝ) ^ 5) := by
            rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_pow, mul_pow,
              Real.sq_sqrt hCgal.le, Real.sq_sqrt hqpos.le, Real.sq_sqrt hR₀pos.le, Real.sq_sqrt hMpos.le]
            ring
          have hlhs :
              (C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2)) *
              ((q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3)) =
              (C_gal * KW2 ^ 2 * (q : ℝ) * (R₀ : ℝ) * (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2) /
                (3072 * (M : ℝ) ^ 5) := by ring
          rw [hlhs, hrhs]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [pow_pos hMpos 5])
        exact le_trans hcs (by
          rw [← Real.sqrt_mul (intervalIntegral.integral_nonneg huv fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          calc Real.sqrt (intervalIntegral D2 u v volume * intervalIntegral M2 u v volume)
              ≤ Real.sqrt (((Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) *
                  (N : ℝ) * Real.log (N : ℝ) / ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ))) ^ 2) :=
                Real.sqrt_le_sqrt ((mul_le_mul hDu hMu
                  (intervalIntegral.integral_nonneg huv fun _ _ => mul_nonneg (by positivity) (sq_nonneg _))
                  (by positivity)).trans hprod)
            _ = _ := Real.sqrt_sq (by positivity))
      have hp1 := hone_side hΔ₁_le_Δq hD_pos_sub hM_pos_sub
      have hp2 := hone_side (by linarith only [hΔ₁_le_Δq] : -Δ_q ≤ -Δ₁) hD_neg_sub hM_neg_sub
      have hsum2 : (Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
          ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) +
        (Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
          ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) =
        (Real.sqrt C_gal * KW2 / 16) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
          ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by ring
      linarith only [hp1, hp2, hsum2]
  have hcross_tot :
      intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ_q) Δ_q volume ≤
      Real.sqrt C_gal * KW0 * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
      (Real.sqrt C_gal * KW2 / 16) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
        ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by
    have hcontC : Continuous (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) :=
      (Real.continuous_sqrt.comp hD2_cont).mul (Real.continuous_sqrt.comp hM2_cont)
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hcontC.intervalIntegrable (-Δ_q) (-Δ₁) (μ := volume)) (hcontC.intervalIntegrable (-Δ₁) Δ₁ (μ := volume))
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hcontC.intervalIntegrable (-Δ_q) Δ₁ (μ := volume)) (hcontC.intervalIntegrable Δ₁ Δ_q (μ := volume))
    linarith only [hs1, hs2, hinner_cross, houter_cross]
  have hcontRHS : Continuous (fun β => D2 β + 2 * (Real.sqrt (D2 β) * Real.sqrt (M2 β))) :=
    hD2_cont.add (continuous_const.mul ((Real.continuous_sqrt.comp hD2_cont).mul (Real.continuous_sqrt.comp hM2_cont)))
  have hint_mono :
      intervalIntegral (fun β : ℝ =>
        ∑ k ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
        (-Δ_q) Δ_q volume ≤
      intervalIntegral D2 (-Δ_q) Δ_q volume +
      2 * intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ_q) Δ_q volume := by
    calc intervalIntegral _ (-Δ_q) Δ_q volume
        ≤ intervalIntegral (fun β => D2 β + 2 * (Real.sqrt (D2 β) * Real.sqrt (M2 β))) (-Δ_q) Δ_q volume :=
          intervalIntegral.integral_mono_on (by linarith) (hLHS_cont.intervalIntegrable _ _)
            (hcontRHS.intervalIntegrable _ _) fun β _ => hpw β
      _ = intervalIntegral D2 (-Δ_q) Δ_q volume +
          2 * intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ_q) Δ_q volume := by
          have h2cont : Continuous (fun β => (2 : ℝ) * (Real.sqrt (D2 β) * Real.sqrt (M2 β))) :=
            continuous_const.mul ((Real.continuous_sqrt.comp hD2_cont).mul (Real.continuous_sqrt.comp hM2_cont))
          rw [intervalIntegral.integral_add (hD2_cont.intervalIntegrable (-Δ_q) Δ_q (μ := volume))
            (h2cont.intervalIntegrable (-Δ_q) Δ_q (μ := volume)),
            intervalIntegral.integral_const_mul]
  have h2x : 2 * ((Real.sqrt C_gal * KW2 / 16) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
      ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ))) =
      (Real.sqrt C_gal * KW2 / 8) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
      ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by ring
  linarith only [hint_mono, hsq_int, hcross_tot, h2x]

private lemma major_F_poly_arc_bound {a : ℕ} {b c_poly : ℤ} (ha : 1 ≤ a)
    {φ : ℝ → ℝ} {C_pois : ℝ} (hCpois : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (r : ℤ) (α : ℝ),
      max 2 (4 * (b.natAbs + 1)) ≤ M → 1 ≤ q → q ≤ M → Int.gcd r q = 1 →
      let θ : ℝ := 2 * (a : ℝ) * α
      let β : ℝ := θ - (r : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖F_poly a b c_poly φ M α‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * a * q ≤ M → |β| ≤ 1 / (10 * (a : ℝ) * (q : ℝ) * (M : ℝ)) →
        ‖F_poly a b c_poly φ M α‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {M R₀ r k q : ℕ} (hMmin : max 2 (4 * (b.natAbs + 1)) ≤ M) (hR₀ : 1 ≤ R₀)
    (h10a2 : 10 * a ^ 2 * R₀ ≤ M) (hr1 : 1 ≤ r) (hrR : r ≤ R₀) (hcop : Nat.Coprime k r)
    (hq1 : 1 ≤ q) (hq2r : q ≤ 2 * r)
    {β : ℝ} (hβ : |β| ≤ SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) :
    ‖F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β)‖ ≤
      Real.sqrt 2 * (C_pois * Real.sqrt (a : ℝ)) * (M : ℝ) / Real.sqrt (q : ℝ) := by
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set g : ℕ := Nat.gcd a r
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r ha
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a r
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_right a r
  set q_red : ℕ := r / g
  set r_num : ℤ := (((a / g) * k : ℕ) : ℤ)
  have hq_red1 : 1 ≤ q_red := Nat.div_pos (Nat.le_of_dvd hr1 hg_dvd_r) hg_pos
  have hq_red_pos : (0 : ℝ) < (q_red : ℝ) := Nat.cast_pos.mpr hq_red1
  have hq_red_le_r : q_red ≤ r := Nat.div_le_self r g
  have hq_red_le_M : q_red ≤ M := by
    have : 1 ≤ a ^ 2 := by nlinarith
    have : R₀ ≤ M := by nlinarith
    omega
  have hr_le_aq : r ≤ a * q_red := by
    have h1 : g * q_red = r := Nat.mul_div_cancel' hg_dvd_r
    have h2 : g ≤ a := Nat.le_of_dvd ha hg_dvd_a
    nlinarith
  have hcop_red : Int.gcd r_num q_red = 1 := by
    have h1 : Nat.Coprime (a / g) q_red := Nat.coprime_div_gcd_div_gcd hg_pos
    have h2 : Nat.Coprime k q_red := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hg_dvd_r)
    have h3 : Nat.Coprime ((a / g) * k) q_red := h1.mul_left h2
    show Nat.gcd r_num.natAbs q_red = 1
    dsimp only [r_num]
    rw [Int.natAbs_natCast]
    exact h3
  have hθ_diff : 2 * (a : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β) - (r_num : ℝ) / (q_red : ℝ) =
      2 * (a : ℝ) * β := by
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have ha_eq : (g : ℝ) * ((a / g : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hg_dvd_a
    have hr_eq : (g : ℝ) * (q_red : ℝ) = (r : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hg_dvd_r
    have hrn_eq : (r_num : ℝ) = ((a / g : ℕ) : ℝ) * (k : ℝ) := by
      dsimp only [r_num]; rw [Int.cast_natCast, Nat.cast_mul]
    rw [hrn_eq]
    have hfrac : ((a / g : ℕ) : ℝ) * (k : ℝ) / (q_red : ℝ) = (a : ℝ) * (k : ℝ) / (r : ℝ) := by
      rw [← ha_eq, ← hr_eq]; field_simp [hg_ne, hq_red_pos.ne']
    rw [hfrac]; field_simp [hrpos.ne']; ring
  have h10aq : 10 * a * q_red ≤ M := by
    have ha1 : 1 ≤ a := ha
    nlinarith
  have hβ2_le : |2 * (a : ℝ) * β| ≤ 1 / (10 * (a : ℝ) * (q_red : ℝ) * (M : ℝ)) := by
    have h2a : |2 * (a : ℝ) * β| = 2 * (a : ℝ) * |β| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (a : ℝ))]
    rw [h2a]
    calc 2 * (a : ℝ) * |β|
        ≤ 2 * (a : ℝ) * SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r :=
          mul_le_mul_of_nonneg_left hβ (by positivity)
      _ = (a : ℝ) * (R₀ : ℝ) / (4 * (r : ℝ) * (M : ℝ) ^ 2) := by
          unfold SingleNSquareShiftFiveHalvesGrhAux.arcRad; ring
      _ ≤ 1 / (10 * (a : ℝ) * (q_red : ℝ) * (M : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h10a2R : 10 * (a : ℝ) ^ 2 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10a2
          have hqrR : (q_red : ℝ) ≤ (r : ℝ) := by exact_mod_cast hq_red_le_r
          have h1 : 10 * (a : ℝ) ^ 2 * (R₀ : ℝ) * (q_red : ℝ) ≤ (M : ℝ) * (r : ℝ) :=
            mul_le_mul h10a2R hqrR hq_red_pos.le hMpos.le
          have h2 : ((a : ℝ) * (R₀ : ℝ)) * (10 * (a : ℝ) * (q_red : ℝ) * (M : ℝ)) =
              (10 * (a : ℝ) ^ 2 * (R₀ : ℝ) * (q_red : ℝ)) * (M : ℝ) := by ring
          have h3 : 1 * (4 * (r : ℝ) * (M : ℝ) ^ 2) = 4 * ((M : ℝ) * (r : ℝ)) * (M : ℝ) := by ring
          nlinarith [mul_pos hMpos hrpos]
  have hS := (hPois M q_red r_num ((k : ℝ) / (2 * (r : ℝ)) + β) hMmin hq_red1 hq_red_le_M hcop_red).2
    h10aq (by rwa [hθ_diff])
  have hden_ge : 1 ≤ (1 + (M : ℝ) ^ 2 * |2 * (a : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β) - (r_num : ℝ) / (q_red : ℝ)|) ^ 2 := by
    have : 0 ≤ (M : ℝ) ^ 2 * |2 * (a : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β) - (r_num : ℝ) / (q_red : ℝ)| := by positivity
    nlinarith
  have hsqrt_red : 1 / Real.sqrt (q_red : ℝ) ≤ Real.sqrt 2 * Real.sqrt (a : ℝ) / Real.sqrt (q : ℝ) := by
    have hq_le : (q : ℝ) ≤ 2 * (a : ℝ) * (q_red : ℝ) := by
      have : q ≤ 2 * (a * q_red) := by nlinarith
      exact_mod_cast (by simpa [mul_assoc] using this)
    have h1 : Real.sqrt (q : ℝ) ≤ Real.sqrt 2 * Real.sqrt (a : ℝ) * Real.sqrt (q_red : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hq_le
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hq_red_pos) (Real.sqrt_pos.mpr hqpos)]; linarith
  calc ‖F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β)‖
      ≤ C_pois * ((M : ℝ) / (Real.sqrt (q_red : ℝ) *
          (1 + (M : ℝ) ^ 2 * |2 * (a : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β) - (r_num : ℝ) / (q_red : ℝ)|) ^ 2)) := hS
    _ ≤ C_pois * ((M : ℝ) / (Real.sqrt (q_red : ℝ) * 1)) := by gcongr
    _ = C_pois * (M : ℝ) * (1 / Real.sqrt (q_red : ℝ)) := by ring
    _ ≤ C_pois * (M : ℝ) * (Real.sqrt 2 * Real.sqrt (a : ℝ) / Real.sqrt (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_red (by positivity)
    _ = Real.sqrt 2 * (C_pois * Real.sqrt (a : ℝ)) * (M : ℝ) / Real.sqrt (q : ℝ) := by ring

private lemma major_arc_replacement_bound_poly {a : ℕ} {b c_poly : ℤ} (ha : 1 ≤ a)
    {W φ : ℝ → ℝ} {KW0 KW2 C_pois C_gal : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW2 : 0 ≤ KW2) (hCpois : 0 < C_pois) (hCgal : 0 < C_gal)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x : ℝ, |W x| ≤ KW0)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hPois : ∀ (M q : ℕ) (r : ℤ) (α : ℝ),
      max 2 (4 * (b.natAbs + 1)) ≤ M → 1 ≤ q → q ≤ M → Int.gcd r q = 1 →
      let θ : ℝ := 2 * (a : ℝ) * α
      let β : ℝ := θ - (r : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖F_poly a b c_poly φ M α‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * a * q ≤ M → |β| ≤ 1 / (10 * (a : ℝ) * (q : ℝ) * (M : ℝ)) →
        ‖F_poly a b c_poly φ M α‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {N M R₀ : ℕ} (hN20 : 20 ≤ N) (hM1 : 1 ≤ M) (hMmin : max 2 (4 * (b.natAbs + 1)) ≤ M)
    (hR₀ : 1 ≤ R₀) (h10a2 : 10 * a ^ 2 * R₀ ≤ M) (hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ))
    (hGalN : ∀ (q' : ℕ) (Δ : ℝ), 1 ≤ q' → q' ≤ 2 * R₀ → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q' : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        ∑ k ∈ (Finset.Icc 1 q').filter (fun k => Nat.Coprime k q'),
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q' : ℝ) + β) -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q' β‖ ^ 2)
        (-Δ) Δ volume ≤
      C_gal * (q' : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :
    let Cp : ℝ := C_pois * Real.sqrt (a : ℝ)
    ‖∑ r ∈ Finset.Icc 1 R₀,
      ∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
        let q₁ : ℕ := (2 * r) / Nat.gcd k (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (k + r) (2 * r)
        let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          ((SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
          (-rad) rad volume‖ ≤
      Cp * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
      4 * Real.sqrt 2 * Cp * Real.sqrt C_gal * KW0 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
      (Real.sqrt 2 / 4) * Cp * Real.sqrt C_gal * KW2 * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
        Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) := by
  intro Cp
  have h10 : 10 * R₀ ≤ M := by
    have : 1 ≤ a ^ 2 := by nlinarith
    nlinarith
  have hCp_pos : 0 < Cp := mul_pos hCpois (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha))
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let arcTerm : ℕ × ℕ × Fin 2 → ℂ := fun x =>
    let r := x.1
    let k := x.2.1
    let j := x.2.2
    let q := (SingleNSquareShiftFiveHalvesGrhAux.arcRed x).1
    intervalIntegral (fun β : ℝ =>
      (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r k j + β) ^ 2 -
        SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2) *
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r k j + β)) *
        F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
      (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume
  have hrew : (∑ r ∈ Finset.Icc 1 R₀,
      ∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
        let q₁ : ℕ := (2 * r) / Nat.gcd k (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (k + r) (2 * r)
        let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          ((SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
          (-rad) rad volume) = ∑ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, arcTerm x := by
    unfold SingleNSquareShiftFiveHalvesGrhAux.arcIndex
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image (by intro u _ v _ h; simpa using h)]
        rw [Fin.sum_univ_two]
        dsimp only [arcTerm, SingleNSquareShiftFiveHalvesGrhAux.arcCenter, SingleNSquareShiftFiveHalvesGrhAux.arcRed]
        simp only [Fin.isValue, ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]
        have hcont0 : Continuous (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd k (2 * r)) β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) *
              F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β)) :=
          ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2).sub
            ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2)).mul
            (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))) |>.mul
            ((F_poly_continuous a b c_poly φ M).comp (continuous_const.add continuous_id))
        have hcont1 : Continuous (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (k + r) (2 * r)) β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β)) *
              F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β)) :=
          ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2).sub
            ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2)).mul
            (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))) |>.mul
            ((F_poly_continuous a b c_poly φ M).comp (continuous_const.add continuous_id))
        rw [← intervalIntegral.integral_add (hcont0.intervalIntegrable _ _) (hcont1.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun β _ => by ring
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx₁ hx₂; rw [Finset.mem_image] at hx₁ hx₂
        rcases hx₁ with ⟨j₁, _, rfl⟩; rcases hx₂ with ⟨j₂, _, h2⟩
        exact hne (by simpa using (congrArg (fun t => t.2.1) h2).symm)
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx₁ hx₂; rw [Finset.mem_biUnion] at hx₁ hx₂
      rcases hx₁ with ⟨k₁, _, h1⟩; rcases hx₂ with ⟨k₂, _, h2⟩
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨j₁, _, rfl⟩; rcases h2 with ⟨j₂, _, he⟩
      exact hne (by simpa using (congrArg Prod.fst he).symm)
  let qaBound : ℕ × ℕ → ℝ := fun p =>
    let Δ_q := (R₀ : ℝ) / (4 * (p.1 : ℝ) * (M : ℝ) ^ 2)
    (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (p.1 : ℝ)) *
      intervalIntegral (fun β : ℝ =>
        ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((p.2 : ℝ) / (p.1 : ℝ) + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N p.1 β ^ 2‖)
        (-Δ_q) Δ_q volume
  have hsingle : ∀ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀,
      ‖arcTerm x‖ ≤ qaBound (SingleNSquareShiftFiveHalvesGrhAux.arcRed x) := by
    intro x hx
    rcases x with ⟨r, k, j⟩
    have hx' := SingleNSquareShiftFiveHalvesGrhAux.mem_arcIndex.mp hx
    have hrp := SingleNSquareShiftFiveHalvesGrhAux.arcRed_props hx
    dsimp only [arcTerm, qaBound] at hx' hrp ⊢
    set q := (SingleNSquareShiftFiveHalvesGrhAux.arcRed (r, k, j)).1
    set ka := (SingleNSquareShiftFiveHalvesGrhAux.arcRed (r, k, j)).2
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hx'.1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hrp.1
    have hrad0 : 0 ≤ SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r := by unfold SingleNSquareShiftFiveHalvesGrhAux.arcRad; positivity
    have hrad_le : SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r ≤ (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.arcRad
      have hq2r : (q : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hrp.2.2.2.2.2.1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 < (R₀ : ℝ) * (M : ℝ) ^ 2 := by positivity
      nlinarith
    have hpt : ∀ β ∈ Set.Icc (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r),
        ‖(SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r k j + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r k j + β)) *
          F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β)‖ ≤
        (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) *
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖ := by
      intro β hβ
      rw [norm_mul, norm_mul, SingleNSquareShiftFiveHalvesGrhAux.norm_e, mul_one, hrp.2.2.2.2.2.2.2.1]
      have hS_le := major_F_poly_arc_bound ha hCpois hPois hMmin hR₀ h10a2 hx'.1 hx'.2.1 hx'.2.2.2.2
        hrp.1 hrp.2.2.2.2.2.1 (abs_le.mpr hβ)
      calc ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖ *
              ‖F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β)‖
          ≤ ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖ *
              (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hS_le (norm_nonneg _)
        _ = (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) *
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖ := mul_comm _ _
    have hFcont : Continuous (fun β : ℝ =>
        (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r k j + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r k j + β)) *
          F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β)) :=
      ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2).sub
        ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q).pow 2)).mul
        (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))) |>.mul
        ((F_poly_continuous a b c_poly φ M).comp (continuous_const.add continuous_id))
    have hDcont : Continuous (fun β : ℝ =>
        ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖) :=
      continuous_norm.comp ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp
        (continuous_const.add continuous_id)).pow 2).sub
        ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q).pow 2))
    have hmono_int :
        intervalIntegral (fun β : ℝ =>
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
          (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume ≤
        intervalIntegral (fun β : ℝ =>
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
          (-((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) volume := by
      set r1 := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
      set r2 := (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hDcont.intervalIntegrable (-r2) (-r1) (μ := volume)) (hDcont.intervalIntegrable (-r1) r1 (μ := volume))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hDcont.intervalIntegrable (-r2) r1 (μ := volume)) (hDcont.intervalIntegrable r1 r2 (μ := volume))
      have hn1 : 0 ≤ intervalIntegral (fun β =>
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖) (-r2) (-r1) volume :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
      have hn2 : 0 ≤ intervalIntegral (fun β =>
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖) r1 r2 volume :=
        intervalIntegral.integral_nonneg hrad_le fun _ _ => norm_nonneg _
      linarith
    calc ‖intervalIntegral (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r k j + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r k j + β)) *
              F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
            (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume‖
        ≤ intervalIntegral (fun β : ℝ =>
            ‖(SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r k j + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r k j + β)) *
              F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β)‖)
            (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ intervalIntegral (fun β : ℝ =>
            (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) *
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
            (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume :=
          intervalIntegral.integral_mono_on (by linarith)
            ((continuous_norm.comp hFcont).intervalIntegrable _ _)
            ((continuous_const.mul hDcont).intervalIntegrable _ _) hpt
      _ = (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) *
            intervalIntegral (fun β : ℝ =>
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
              (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) *
            intervalIntegral (fun β : ℝ =>
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((ka : ℝ) / (q : ℝ) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
              (-((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) volume :=
          mul_le_mul_of_nonneg_left hmono_int (by positivity)
  let qaAll : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (2 * R₀)).biUnion fun q =>
      ((Finset.Icc 1 q).filter (fun k => Nat.Coprime k q)).image (fun k => (q, k))
  have himg_sub : (SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀).image SingleNSquareShiftFiveHalvesGrhAux.arcRed ⊆ qaAll := by
    intro p hp; rw [Finset.mem_image] at hp; rcases hp with ⟨x, hx, rfl⟩
    have hrp := SingleNSquareShiftFiveHalvesGrhAux.arcRed_props hx
    dsimp only [qaAll]; rw [Finset.mem_biUnion]
    refine ⟨(SingleNSquareShiftFiveHalvesGrhAux.arcRed x).1, Finset.mem_Icc.mpr ⟨hrp.1, hrp.2.1⟩, ?_⟩
    rw [Finset.mem_image]
    exact ⟨(SingleNSquareShiftFiveHalvesGrhAux.arcRed x).2,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.2.2.1, hrp.2.2.2.1⟩, hrp.2.2.2.2.1⟩, rfl⟩
  have hqa_nn : ∀ p ∈ qaAll, 0 ≤ qaBound p := by
    intro p hp; dsimp only [qaAll] at hp; rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨q, hq, hk⟩; rw [Finset.mem_image] at hk; rcases hk with ⟨k, _, rfl⟩
    dsimp only [qaBound]
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hΔnn : 0 ≤ (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) := by positivity
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _)
  have hsum_qaAll : ∑ p ∈ qaAll, qaBound p =
      ∑ q ∈ Finset.Icc 1 (2 * R₀),
        (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) *
          intervalIntegral (fun β : ℝ =>
            ∑ k ∈ (Finset.Icc 1 q).filter (fun k => Nat.Coprime k q),
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
            (-((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) volume := by
    dsimp only [qaAll]; rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_image (by intro u _ v _ h; simpa using h)]
      dsimp only [qaBound]; rw [← Finset.mul_sum]; congr 1
      rw [← SingleNSquareShiftFiveHalvesGrhAux.int_finset_sum]
      intro k _
      exact (continuous_norm.comp ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp
        (continuous_const.add continuous_id)).pow 2).sub
        ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q).pow 2))).intervalIntegrable _ _
    · intro q₁ _ q₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2; rw [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨k₁, _, rfl⟩; rcases hp2 with ⟨k₂, _, h2⟩
      exact hne (by simpa using (congrArg Prod.fst h2).symm)
  have hper_q_sum :
      ∑ q ∈ Finset.Icc 1 (2 * R₀),
        (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) *
          intervalIntegral (fun β : ℝ =>
            ∑ k ∈ (Finset.Icc 1 q).filter (fun k => Nat.Coprime k q),
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
            (-((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) volume ≤
      Cp * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
      4 * Real.sqrt 2 * Cp * Real.sqrt C_gal * KW0 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
      (Real.sqrt 2 / 4) * Cp * Real.sqrt C_gal * KW2 * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
        Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) := by
    have hstep : ∀ q ∈ Finset.Icc 1 (2 * R₀),
        (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) *
          intervalIntegral (fun β : ℝ =>
            ∑ k ∈ (Finset.Icc 1 q).filter (fun k => Nat.Coprime k q),
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q : ℝ) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
            (-((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) volume ≤
        (Real.sqrt 2 * Cp * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
          (1 / Real.sqrt (q : ℝ)) +
        (2 * Real.sqrt 2 * Cp * Real.sqrt C_gal * KW0 * (M : ℝ) * Real.sqrt (M : ℝ) *
          Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
        ((Real.sqrt 2 / 8) * Cp * Real.sqrt C_gal * KW2 * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
          Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq2R : q ≤ 2 * R₀ := (Finset.mem_Icc.mp hq).2
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hsqq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      have hcut := per_q_replacement_cut_bound hKW0 hKW2 hCgal hWsupp hWbdd hW2nd hN20 hM1 hR₀ h10 hM4 hq1 hq2R hGalN
      dsimp only at hcut
      calc (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) * _
          ≤ (Real.sqrt 2 * Cp * (M : ℝ) / Real.sqrt (q : ℝ)) *
              (C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) +
               2 * Real.sqrt C_gal * KW0 * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
               (Real.sqrt C_gal * KW2 / 8) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
                 ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hcut (by positivity)
        _ = (Real.sqrt 2 * Cp * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
              (1 / Real.sqrt (q : ℝ)) +
            (2 * Real.sqrt 2 * Cp * Real.sqrt C_gal * KW0 * (M : ℝ) * Real.sqrt (M : ℝ) *
              Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
            ((Real.sqrt 2 / 8) * Cp * Real.sqrt C_gal * KW2 * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
              Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) := by
            have hMsq : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
            field_simp [hsqq, hMpos.ne', hMsq]
    calc ∑ q ∈ Finset.Icc 1 (2 * R₀), _
        ≤ ∑ q ∈ Finset.Icc 1 (2 * R₀),
            ((Real.sqrt 2 * Cp * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
              (1 / Real.sqrt (q : ℝ)) +
            (2 * Real.sqrt 2 * Cp * Real.sqrt C_gal * KW0 * (M : ℝ) * Real.sqrt (M : ℝ) *
              Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
            ((Real.sqrt 2 / 8) * Cp * Real.sqrt C_gal * KW2 * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
              Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)))) := Finset.sum_le_sum hstep
      _ = (Real.sqrt 2 * Cp * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
            (∑ q ∈ Finset.Icc 1 (2 * R₀), (1 : ℝ) / Real.sqrt (q : ℝ)) +
          ((2 * R₀ : ℕ) : ℝ) * (2 * Real.sqrt 2 * Cp * Real.sqrt C_gal * KW0 * (M : ℝ) * Real.sqrt (M : ℝ) *
            Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
          ((2 * R₀ : ℕ) : ℝ) * ((Real.sqrt 2 / 8) * Cp * Real.sqrt C_gal * KW2 * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
            Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (Real.sqrt 2 * Cp * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
            (2 * Real.sqrt ((2 * R₀ : ℕ) : ℝ)) +
          (2 * (R₀ : ℝ)) * (2 * Real.sqrt 2 * Cp * Real.sqrt C_gal * KW0 * (M : ℝ) * Real.sqrt (M : ℝ) *
            Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
          (2 * (R₀ : ℝ)) * ((Real.sqrt 2 / 8) * Cp * Real.sqrt C_gal * KW2 * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
            Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) := by
          have hinv := sum_inv_sqrt_le (2 * R₀)
          have h1 := mul_le_mul_of_nonneg_left hinv (by positivity :
            0 ≤ Real.sqrt 2 * Cp * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ)))
          have hcast : ((2 * R₀ : ℕ) : ℝ) = 2 * (R₀ : ℝ) := by push_cast; ring
          rw [hcast] at h1 ⊢; linarith only [h1]
      _ = Cp * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
          4 * Real.sqrt 2 * Cp * Real.sqrt C_gal * KW0 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
            Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
          (Real.sqrt 2 / 4) * Cp * Real.sqrt C_gal * KW2 * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
            Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) := by
          have h2R : Real.sqrt ((2 * R₀ : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (R₀ : ℝ) := by
            push_cast; exact Real.sqrt_mul (by norm_num) (R₀ : ℝ)
          rw [h2R]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hterm1 : (Real.sqrt 2 * Cp * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
              (2 * (Real.sqrt 2 * Real.sqrt (R₀ : ℝ))) =
              Cp * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by
            have : Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (R₀ : ℝ)) = 2 * Real.sqrt (R₀ : ℝ) := by
              rw [← mul_assoc, hsq2]
            calc (Real.sqrt 2 * Cp * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
                  (2 * (Real.sqrt 2 * Real.sqrt (R₀ : ℝ)))
                = (Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (R₀ : ℝ))) *
                    (2 * Cp * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) := by ring
              _ = (2 * Real.sqrt (R₀ : ℝ)) *
                    (2 * Cp * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) := by rw [this]
              _ = Cp * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by ring
          rw [hterm1]; ring
  rw [hrew]
  calc ‖∑ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, arcTerm x‖
      ≤ ∑ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, ‖arcTerm x‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, qaBound (SingleNSquareShiftFiveHalvesGrhAux.arcRed x) :=
        Finset.sum_le_sum hsingle
    _ = ∑ p ∈ (SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀).image SingleNSquareShiftFiveHalvesGrhAux.arcRed, qaBound p :=
        (Finset.sum_image (fun x hx y hy h => SingleNSquareShiftFiveHalvesGrhAux.arcRed_injOn hx hy h)).symm
    _ ≤ ∑ p ∈ qaAll, qaBound p := Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ => hqa_nn p hp
    _ = _ := hsum_qaAll
    _ ≤ _ := hper_q_sum

/-! ## Section 3: Assembly helpers and Part 1 theorem (`poly_shift_asymptotic_grh`) -/

private lemma repl_terms_le_err {Cp C_gal KW0 KW2 : ℝ}
    (hCp : 0 < Cp) (hCgal : 0 < C_gal) (hKW0 : 0 ≤ KW0) (hKW2 : 0 ≤ KW2)
    {N M R₀ : ℕ} (hNpos : (0 : ℝ) < (N : ℝ)) (hMpos : (0 : ℝ) < (M : ℝ))
    (hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ)) (hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ))
    (hM2_le_sqrtN : (M : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ)) (hR₀leM : R₀ ≤ M)
    (hR₀_le_X : (R₀ : ℝ) ≤ (M : ℝ) / (10 * Real.sqrt (Real.log (N : ℝ)))) :
    let Err : ℝ := (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)
    Cp * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
    4 * Real.sqrt 2 * Cp * Real.sqrt C_gal * KW0 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
    (Real.sqrt 2 / 4) * Cp * Real.sqrt C_gal * KW2 * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
      Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) ≤
    (Cp * C_gal + 8 * Cp * Real.sqrt C_gal * KW0 + Cp * Real.sqrt C_gal * KW2) * Err := by
  intro Err
  set L14 : ℝ := Real.sqrt (Real.sqrt (Real.log (N : ℝ)))
  have hL14_pos : 0 < L14 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hlog1]))
  have hL14_ge1 : 1 ≤ L14 := by
    have h1 : 1 ≤ Real.sqrt (Real.log (N : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog1
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.sqrt (Real.log (N : ℝ))) := Real.sqrt_le_sqrt h1
  have hL54_eq : (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) = Real.log (N : ℝ) * L14 := by
    have hL14_rpow : L14 = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
      dsimp only [L14]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith only [hlog1])]; norm_num
    rw [hL14_rpow]
    conv_rhs => arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
    rw [← Real.rpow_add (by linarith only [hlog1])]; norm_num
  have hRleM : (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hR₀leM
  have hlog_le : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) := by
    rw [hL54_eq]; exact le_mul_of_one_le_right (by linarith only [hlog1]) hL14_ge1
  have hT1 : (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) ≤ Err := by
    have hRle : (R₀ : ℝ) ≤ (M : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
      have hXle : (M : ℝ) / (10 * Real.sqrt (Real.log (N : ℝ))) ≤ (M : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos := mul_pos hMpos (Real.sqrt_pos.mpr (by linarith only [hlog1] : 0 < Real.log (N : ℝ)))
        linarith only [hpos]
      linarith only [hR₀_le_X, hXle]
    have hsrR : Real.sqrt (R₀ : ℝ) ≤ Real.sqrt (M : ℝ) / L14 := by
      have h := Real.sqrt_le_sqrt hRle
      rwa [Real.sqrt_div hMpos.le] at h
    have hR32 : (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) ≤ (M : ℝ) * Real.sqrt (M : ℝ) / (Real.sqrt (Real.log (N : ℝ)) * L14) := by
      calc (R₀ : ℝ) * Real.sqrt (R₀ : ℝ)
          ≤ ((M : ℝ) / Real.sqrt (Real.log (N : ℝ))) * (Real.sqrt (M : ℝ) / L14) :=
            mul_le_mul hRle hsrR (Real.sqrt_nonneg _) (by positivity)
        _ = (M : ℝ) * Real.sqrt (M : ℝ) / (Real.sqrt (Real.log (N : ℝ)) * L14) := by ring
    have hlog_id : Real.log (N : ℝ) ^ 2 / (Real.sqrt (Real.log (N : ℝ)) * L14) = Real.log (N : ℝ) * L14 := by
      have hsq1 : Real.sqrt (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (by linarith only [hlog1])
      have hsq2 : L14 ^ 2 = Real.sqrt (Real.log (N : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hne1 : Real.sqrt (Real.log (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith only [hlog1])).ne'
      have hne2 : L14 ≠ 0 := hL14_pos.ne'
      field_simp [hne1, hne2]
      nlinarith only [hsq1, hsq2]
    calc (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)
        ≤ ((M : ℝ) * Real.sqrt (M : ℝ) / (Real.sqrt (Real.log (N : ℝ)) * L14)) *
            (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by gcongr
      _ = (N : ℝ) * (Real.log (N : ℝ) ^ 2 / (Real.sqrt (Real.log (N : ℝ)) * L14)) * Real.sqrt (M : ℝ) := by
          field_simp [hMpos.ne']
      _ = Err := by rw [hlog_id]; dsimp only [Err]; rw [hL54_eq]
  have hT2 : 4 * Real.sqrt 2 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
      8 * Err := by
    have hRMN : (R₀ : ℝ) * (M : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (R₀ : ℝ) * (M : ℝ) ≤ (M : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hRleM hMpos.le
      have h2 : (M : ℝ) ^ 2 * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        calc (M : ℝ) ^ 2 * Real.sqrt (N : ℝ)
            ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_right hM2_le_sqrtN (Real.sqrt_nonneg _)
          _ = (N : ℝ) := hsq
      exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) h2
    have h4s2 : 4 * Real.sqrt 2 ≤ 8 := by
      have h2s : Real.sqrt 2 ≤ 2 := by rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith only [h2s]
    calc 4 * Real.sqrt 2 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
        = (4 * Real.sqrt 2) * ((R₀ : ℝ) * (M : ℝ) * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) * Real.sqrt (M : ℝ) := by ring
      _ ≤ 8 * (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
          have h1 : (4 * Real.sqrt 2) * ((R₀ : ℝ) * (M : ℝ) * Real.sqrt (N : ℝ)) ≤ 8 * (N : ℝ) :=
            mul_le_mul h4s2 hRMN (by positivity) (by norm_num)
          have h2 := mul_le_mul h1 hlog_le (by linarith only [hlog1]) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = 8 * Err := by dsimp only [Err]; ring
  have hT3 : (Real.sqrt 2 / 4) * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
      ((M : ℝ) * Real.sqrt (M : ℝ)) ≤ Err := by
    have hratio : (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact mul_le_mul hRleM (Real.sqrt_le_sqrt hRleM) (Real.sqrt_nonneg _) hMpos.le
    have hs24 : Real.sqrt 2 / 4 ≤ 1 := by
      have h2s : Real.sqrt 2 ≤ 2 := by rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith only [h2s]
    calc (Real.sqrt 2 / 4) * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))
        = (Real.sqrt 2 / 4) * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) *
            ((N : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ 1 * 1 * ((N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4)) := by
          have h1 : (Real.sqrt 2 / 4) * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) ≤ 1 * 1 :=
            mul_le_mul hs24 hratio (by positivity) zero_le_one
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hlog_le hNpos.le) (by positivity) (by norm_num)
      _ ≤ Err := by
          dsimp only [Err]
          have hnn : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) := by rw [hL54_eq]; positivity
          simpa only [one_mul] using le_mul_of_one_le_right hnn hsqrtM_ge1
  have hA1 := mul_le_mul_of_nonneg_left hT1 (by positivity : 0 ≤ Cp * C_gal)
  have hA2 := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ Cp * Real.sqrt C_gal * KW0)
  have hA3 := mul_le_mul_of_nonneg_left hT3 (by positivity : 0 ≤ Cp * Real.sqrt C_gal * KW2)
  have hrew1 : Cp * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) =
      (Cp * C_gal) * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) := by ring
  have hrew2 : 4 * Real.sqrt 2 * Cp * Real.sqrt C_gal * KW0 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) =
      (Cp * Real.sqrt C_gal * KW0) * (4 * Real.sqrt 2 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
        Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by ring
  have hrew3 : (Real.sqrt 2 / 4) * Cp * Real.sqrt C_gal * KW2 * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
      Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) =
      (Cp * Real.sqrt C_gal * KW2) * ((Real.sqrt 2 / 4) * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
        Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) := by ring
  linarith only [hA1, hA2, hA3, hrew1, hrew2, hrew3]

private lemma poly_trunc_tail_cW_bound (a : ℕ) (b c_poly : ℤ) (ha : 1 ≤ a)
    {W φ : ℝ → ℝ} {KW0 KW1 KW2 Kφ0 : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2) (hKφ0 : 0 ≤ Kφ0)
    (hWcont : Continuous W) (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    {N M R₀ K : ℕ} (hN100 : 100 ≤ N) (hKeq : N = 2 * K) (hM1 : 1 ≤ M)
    (hR₀1 : 1 ≤ R₀) (h10R₀ : 10 * R₀ ≤ M) (hMlo : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ))
    (hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ))
    (h10P : ∀ m ∈ Finset.Icc 1 M, 10 * |2 * polyVal a b c_poly m| < (N : ℤ))
    (hP_bd : ∀ m ∈ Finset.Icc 1 M, |polyVal a b c_poly m| ≤ ((a + b.natAbs + c_poly.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) ^ 2)
    (hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ))
    (hM_div_sqrtR₀ : (M : ℝ) / Real.sqrt (R₀ : ℝ) ≤ 5 * Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (Real.log (N : ℝ)))) :
    let B_P : ℕ := a + b.natAbs + c_poly.natAbs + 1
    let mainArcSum : ℂ :=
      ∑ r ∈ Finset.Icc 1 R₀,
        ∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
          let q₁ : ℕ := (2 * r) / Nat.gcd k (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (k + r) (2 * r)
          let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2 *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2 *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
            (-rad) rad volume
    let c_W : ℝ := intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 volume
    let Err : ℝ := (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)
    |mainArcSum.re - c_W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)| ≤
      (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2 +
       (a : ℝ) * KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) +
       12 * KW0 * KW1 * Kφ0) * Err := by
  intro B_P mainArcSum c_W Err
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hMge1
  have hU : ∀ m ∈ Finset.Icc 1 M, 1 ≤ (K : ℤ) - polyVal a b c_poly m ∧ (K : ℤ) - polyVal a b c_poly m ≤ (N : ℤ) := by
    intro m hm
    have h1 : 2 * polyVal a b c_poly m ≤ |2 * polyVal a b c_poly m| := le_abs_self _
    have h2 : -(2 * polyVal a b c_poly m) ≤ |2 * polyVal a b c_poly m| := neg_le_abs _
    have h3 := h10P m hm
    omega
  have hM_le_N14 : (M : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (M : ℝ) = ((M : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
    rw [h1]; exact Real.rpow_le_rpow (by positivity) hM4 (by norm_num)
  set L14 : ℝ := Real.sqrt (Real.sqrt (Real.log (N : ℝ)))
  have hL14_pos : 0 < L14 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hlog1]))
  have hL14_ge1 : 1 ≤ L14 := by
    have h1 : 1 ≤ Real.sqrt (Real.log (N : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog1
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.sqrt (Real.log (N : ℝ))) := Real.sqrt_le_sqrt h1
  have hL54_eq : (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) = Real.log (N : ℝ) * L14 := by
    have hL14_rpow : L14 = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
      dsimp only [L14]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith only [hlog1])]; norm_num
    rw [hL14_rpow]
    conv_rhs => arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
    rw [← Real.rpow_add (by linarith only [hlog1])]; norm_num
  have hlog_le_54 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) := by
    rw [hL54_eq]; exact le_mul_of_one_le_right (by linarith only [hlog1]) hL14_ge1
  have hL14_le_54 : L14 ≤ (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) := by
    rw [hL54_eq]; exact le_mul_of_one_le_left hL14_pos.le hlog1
  set J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))
  have hmain_trunc : |mainArcSum.re - J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r| ≤
      (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2) * Err := by
    have hm := poly_major_arc_main_to_trunc a b c_poly hKW0 hKW1 hKW2 hKφ0 hWsupp hWbdd hWlip hW2nd hφbdd
      hN100 hKeq hM1 hR₀1 h10R₀ hM4 h10P hP_bd
    have hMN34 : (N : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
      have h1 : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc (N : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ)
          ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hM_le_N14 (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) := h1
    have hMNm14 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ) ≤ 1 := by
      have h1 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc (N : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ)
          ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hM_le_N14 (Real.rpow_nonneg hNpos.le _)
        _ = 1 := h1
    have hN_le_Err : (N : ℝ) ≤ Err := by
      dsimp only [Err]; rw [hL54_eq]
      have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) * L14 :=
        le_trans hlog1 (le_mul_of_one_le_right (by linarith only [hlog1]) hL14_ge1)
      have h2 : (1 : ℝ) ≤ Real.log (N : ℝ) * L14 * Real.sqrt (M : ℝ) :=
        le_trans h1 (le_mul_of_one_le_right (by linarith only [h1]) hsqrtM_ge1)
      have h3 : (N : ℝ) * (Real.log (N : ℝ) * L14) * Real.sqrt (M : ℝ) =
          (N : ℝ) * (Real.log (N : ℝ) * L14 * Real.sqrt (M : ℝ)) := by ring
      rw [h3]; exact le_mul_of_one_le_right hNpos.le h2
    have h1_le_Err : (1 : ℝ) ≤ Err := le_trans (by exact_mod_cast (by omega : 1 ≤ N)) hN_le_Err
    calc |mainArcSum.re - J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
            ∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r|
        ≤ (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
            (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (M : ℝ) := hm
      _ = (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0) * ((N : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ)) +
          (8 / 3 * Kφ0 * KW2 ^ 2) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ)) := by ring
      _ ≤ (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0) * Err + (3 * Kφ0 * KW2 ^ 2) * Err := by
          have h1 : (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0) * ((N : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ)) ≤
              (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0) * Err :=
            mul_le_mul_of_nonneg_left (hMN34.trans hN_le_Err) (by positivity)
          have h2 : (8 / 3 * Kφ0 * KW2 ^ 2) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ)) ≤ (3 * Kφ0 * KW2 ^ 2) * Err := by
            have hnn : 0 ≤ Kφ0 * KW2 ^ 2 := mul_nonneg hKφ0 (sq_nonneg KW2)
            have h3 : (8 / 3 * Kφ0 * KW2 ^ 2) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ)) ≤ (8 / 3 * Kφ0 * KW2 ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hMNm14 (by positivity)
            have h4 : 8 / 3 * Kφ0 * KW2 ^ 2 ≤ 3 * Kφ0 * KW2 ^ 2 := by linarith only [hnn]
            have h5 : 3 * Kφ0 * KW2 ^ 2 ≤ (3 * Kφ0 * KW2 ^ 2) * Err :=
              le_mul_of_one_le_right (by linarith only [hnn]) h1_le_Err
            linarith only [h3, h4, h5]
          linarith only [h1, h2]
      _ = (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2) * Err := by ring
  have hJ0_abs : |J0| ≤ KW0 ^ 2 * (N : ℝ) := by
    dsimp only [J0]
    calc |∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 1 N, |W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, KW0 ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul, sq]
          exact mul_le_mul (hWbdd _) (hWbdd _) (abs_nonneg _) hKW0
      _ = KW0 ^ 2 * (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have htail_J0 : |J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r) -
          S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat))| ≤
      ((a : ℝ) * KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12)) * Err := by
    have ht := poly_singular_tail_bound ha hKφ0 hφbdd (by omega : 10 ≤ N) hKeq hM1 hR₀1 hU
    have hlog_sq_le : (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ Real.sqrt (M : ℝ) := by
        have h := Real.sqrt_le_sqrt hMlo
        rwa [Real.sqrt_sq (by linarith only [hlog1])] at h
      rw [sq]; exact mul_le_mul_of_nonneg_right h1 (by linarith only [hlog1])
    have ht_simp : 4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) +
        12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
        48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
        12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) ≤
        (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) *
          (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
      have h1 : 4 * Real.exp 8 * ((M : ℝ) / Real.sqrt (R₀ : ℝ)) ≤
          20 * Real.exp 8 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) := by
        calc 4 * Real.exp 8 * ((M : ℝ) / Real.sqrt (R₀ : ℝ))
            ≤ 4 * Real.exp 8 * (5 * Real.sqrt (M : ℝ) * L14) :=
              mul_le_mul_of_nonneg_left hM_div_sqrtR₀ (by positivity)
          _ = 20 * Real.exp 8 * (L14 * Real.sqrt (M : ℝ)) := by ring
          _ ≤ 20 * Real.exp 8 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL14_le_54 (Real.sqrt_nonneg _)) (by positivity)
      have h2 : 12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
          48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) ≤
          60 * Real.exp 4 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) := by
        have h2a : 12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 ≤ 12 * Real.exp 4 * (Real.sqrt (M : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
        have h2b : Real.sqrt (M : ℝ) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hlog_le_54 (Real.sqrt_nonneg _)
        have h2c : 60 * Real.exp 4 * (Real.sqrt (M : ℝ) * Real.log (N : ℝ)) ≤
            60 * Real.exp 4 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left h2b (by positivity)
        have h2d : 12 * Real.exp 4 * (Real.sqrt (M : ℝ) * Real.log (N : ℝ)) +
            48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) =
            60 * Real.exp 4 * (Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by ring
        linarith only [h2a, h2c, h2d]
      have h3 : 12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) ≤
          12 * Real.exp 12 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) := by
        have h3a : Real.sqrt (M : ℝ) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hlog_le_54 (Real.sqrt_nonneg _)
        calc 12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)
            = 12 * Real.exp 12 * (Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by ring
          _ ≤ 12 * Real.exp 12 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) :=
              mul_le_mul_of_nonneg_left h3a (by positivity)
      have h4 : 4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) =
          4 * Real.exp 8 * ((M : ℝ) / Real.sqrt (R₀ : ℝ)) := by ring
      have h5 : 20 * Real.exp 8 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) +
          60 * Real.exp 4 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) +
          12 * Real.exp 12 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) =
          (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) *
            (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by ring
      linarith only [h1, h2, h3, h4, h5]
    rw [abs_mul]
    calc |J0| * |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
            ((∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r) -
              S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat))|
        ≤ (KW0 ^ 2 * (N : ℝ)) *
            ((a : ℝ) * Kφ0 * ((20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) *
              (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ))) :=
          mul_le_mul hJ0_abs (ht.trans (mul_le_mul_of_nonneg_left ht_simp (by positivity))) (abs_nonneg _) (by positivity)
      _ = ((a : ℝ) * KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12)) * Err := by
          dsimp only [Err]; ring
  have hJ0_cW : |(J0 - c_W * (N : ℝ)) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)| ≤
      (12 * KW0 * KW1 * Kφ0) * Err := by
    have hJd := J0_diff_cW_le hKW0 hKW1 hWcont hWbdd hWlip (by omega : 1 ≤ N)
    have hSsum : |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
          S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)| ≤
        6 * Kφ0 * (M : ℝ) * Real.log (N : ℝ) := by
      calc |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
              S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)|
          ≤ ∑ m ∈ Finset.Icc 1 M, |φ ((m : ℝ) / (M : ℝ)) *
              S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 M, Kφ0 * (6 * Real.log (N : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hUm := hU m hm
            have hu1 : 1 ≤ polyShiftK a b c_poly K m := by dsimp only [polyShiftK]; omega
            have huN : polyShiftK a b c_poly K m ≤ N := by dsimp only [polyShiftK]; omega
            have h2u : 2 * polyShiftK a b c_poly K m = ((N : ℤ) - 2 * polyVal a b c_poly m).toNat := by
              dsimp only [polyShiftK]; omega
            have hSg := S_gold_fn_le hu1 huN (by omega : 10 ≤ N)
            rw [h2u] at hSg
            rw [abs_mul, abs_of_nonneg hSg.1]
            exact mul_le_mul (hφbdd _) hSg.2 hSg.1 hKφ0
        _ = 6 * Kφ0 * (M : ℝ) * Real.log (N : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    have hMlog_le : (M : ℝ) * Real.log (N : ℝ) ≤ Err := by
      have hMN : (M : ℝ) ≤ (N : ℝ) := by
        have h1 : (M : ℝ) ≤ (M : ℝ) ^ 4 := by
          have h2 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ hMge1
          have h3 : (M : ℝ) ^ 4 = (M : ℝ) * (M : ℝ) ^ 3 := by ring
          rw [h3]; exact le_mul_of_one_le_right hMpos.le h2
        linarith only [h1, hM4]
      dsimp only [Err]
      have h1 : (M : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) :=
        mul_le_mul hMN hlog_le_54 (by linarith only [hlog1]) hNpos.le
      have hnn : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) := by rw [hL54_eq]; positivity
      exact h1.trans (le_mul_of_one_le_right hnn hsqrtM_ge1)
    rw [abs_mul]
    calc |J0 - c_W * (N : ℝ)| * |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
            S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)|
        ≤ (2 * KW0 * KW1) * (6 * Kφ0 * (M : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul hJd hSsum (abs_nonneg _) (by positivity)
      _ = (12 * KW0 * KW1 * Kφ0) * ((M : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ (12 * KW0 * KW1 * Kφ0) * Err := mul_le_mul_of_nonneg_left hMlog_le (by positivity)
  have hdiff_id :
      mainArcSum.re - c_W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat) =
      (mainArcSum.re - J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
          ∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r) +
      J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
          ((∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r) -
            S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)) +
      (J0 - c_W * (N : ℝ)) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat) := by
    have hsub_sum : ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r) -
          S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)) =
        (∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * ∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r) -
        (∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsub_sum]; ring
  rw [hdiff_id]
  have htri3 : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z =>
    (abs_add_le (x + y) z).trans (by linarith only [abs_add_le x y])
  refine (htri3 _ _ _).trans ?_
  have hrhs : (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2 +
       (a : ℝ) * KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) +
       12 * KW0 * KW1 * Kφ0) * Err =
      (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2) * Err +
      ((a : ℝ) * KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12)) * Err +
      (12 * KW0 * KW1 * Kφ0) * Err := by ring
  linarith only [hmain_trunc, htail_J0, hJ0_cW, hrhs]

private lemma poly_val_abs_bound (a : ℕ) (b c_poly : ℤ) {M : ℕ} (hM1 : 1 ≤ M) :
    ∀ m ∈ Finset.Icc 1 M,
      |polyVal a b c_poly m| ≤ ((a + b.natAbs + c_poly.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) ^ 2 := by
  intro m hm
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  unfold polyVal
  have hab1 := abs_add_le ((a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ)) c_poly
  have hab2 := abs_add_le ((a : ℤ) * (m : ℤ) ^ 2) (b * (m : ℤ))
  have hab : |(a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ) + c_poly| ≤
      |(a : ℤ) * (m : ℤ) ^ 2| + |b * (m : ℤ)| + |c_poly| := by linarith
  have ha_abs : |(a : ℤ) * (m : ℤ) ^ 2| = (a : ℤ) * (m : ℤ) ^ 2 := abs_of_nonneg (by positivity)
  have hb_abs : |b * (m : ℤ)| = (b.natAbs : ℤ) * (m : ℤ) := by
    rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (Int.natCast_nonneg m)]
  have hc_abs : |c_poly| = (c_poly.natAbs : ℤ) := Int.abs_eq_natAbs c_poly
  have hm_le : (m : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmM
  have hM1z : (1 : ℤ) ≤ (M : ℤ) := by omega
  have hm2_le : (m : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith
  have hm_le_M2 : (m : ℤ) ≤ (M : ℤ) ^ 2 := by nlinarith
  have h1_le_M2 : (1 : ℤ) ≤ (M : ℤ) ^ 2 := by nlinarith
  have ha_t : (a : ℤ) * (m : ℤ) ^ 2 ≤ (a : ℤ) * (M : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_left hm2_le (Int.natCast_nonneg a)
  have hb_t : (b.natAbs : ℤ) * (m : ℤ) ≤ (b.natAbs : ℤ) * (M : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_left hm_le_M2 (Int.natCast_nonneg b.natAbs)
  have hc_t : (c_poly.natAbs : ℤ) ≤ (c_poly.natAbs : ℤ) * (M : ℤ) ^ 2 :=
    le_mul_of_one_le_right (Int.natCast_nonneg c_poly.natAbs) h1_le_M2
  have hM2_nn : (0 : ℤ) ≤ (M : ℤ) ^ 2 := sq_nonneg _
  have hcast : ((a + b.natAbs + c_poly.natAbs + 1 : ℕ) : ℤ) =
      (a : ℤ) + (b.natAbs : ℤ) + (c_poly.natAbs : ℤ) + 1 := by push_cast; ring
  rw [hcast]
  linarith [hab, ha_abs, hb_abs, hc_abs, ha_t, hb_t, hc_t, hM2_nn]

theorem poly_shift_asymptotic_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (a : ℕ) (b c_poly : ℤ) (ha : 1 ≤ a) :
    let P : ℕ → ℤ := fun m => (a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ) + c_poly
    ∀ W φ : ℝ → ℝ,
      (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, 0 ≤ W x) → Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) →
      (∀ j : ℕ, ContDiff ℝ j φ) → (∀ x : ℝ, 0 ≤ φ x) → Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N M : ℕ, N₀ ≤ N → Even N →
        (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) →
        let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
        let R_W : ℕ → ℝ := fun v => Finset.sum (Finset.range (v + 1)) (fun p =>
          (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p)))
        let c_W : ℝ := intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 MeasureTheory.volume
        let C₂ : ℝ := tprod (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)
        let S_gold : ℕ → ℝ := fun v => 2 * C₂ * Finset.prod (v.primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))
        |Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * R_W (((N : ℤ) - 2 * P m).toNat)) -
          c_W * (N : ℝ) * Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * S_gold (((N : ℤ) - 2 * P m).toNat))| ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
  intro P W φ hWsm hWnn hWsupp hφsm hφnn hφsupp
  have hWsupp01 : Function.support W ⊆ Set.Icc (0 : ℝ) 1 :=
    hWsupp.trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hφsupp01 : Function.support φ ⊆ Set.Icc (0 : ℝ) 1 :=
    hφsupp.trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨KW0, KW1, KW2, hKW0, hKW1, hKW2, hWbdd, hWlip, hW2nd⟩ :=
    SingleNMajorMainAndSieveL2Aux.bump_bounds hWsm hWsupp01
  obtain ⟨Kφ0, _, _, hKφ0, _, _, hφbdd, _, _⟩ :=
    SingleNMajorMainAndSieveL2Aux.bump_bounds hφsm hφsupp01
  obtain ⟨C_pois, hCpois, hPois_raw⟩ :=
    poly_poisson_bound a b c_poly ha φ hφsm hφnn hφsupp
  obtain ⟨C_gal, hCgal, N_gal, _, hGal_raw⟩ :=
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh hGRH W hWsm hWnn hWsupp
  let B_P : ℕ := a + b.natAbs + c_poly.natAbs + 1
  set Cp : ℝ := C_pois * Real.sqrt (a : ℝ)
  have hCp_pos : 0 < Cp := mul_pos hCpois (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha))
  set C : ℝ := 1 +
    22 * Cp * KW0 ^ 2 +
    (Cp * C_gal + 8 * Cp * Real.sqrt C_gal * KW0 + Cp * Real.sqrt C_gal * KW2) +
    (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2 +
     (a : ℝ) * KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) +
     12 * KW0 * KW1 * Kφ0)
  set log_thr : ℝ := max 25 (max ((a : ℝ) ^ 4) (4 * (b.natAbs + 1 : ℝ)))
  refine ⟨C, by dsimp only [C]; positivity,
    max N_gal (max 10000 (max ((40 * B_P) ^ 2) ⌈Real.exp log_thr⌉₊)), ?_⟩
  intro N M hN0 hNeven hMlo hM4
  have hN_gal : N_gal ≤ N := le_trans (le_max_left _ _) hN0
  have hN10000 : 10000 ≤ N := le_trans (le_max_left _ _) ((le_max_right _ _).trans hN0)
  have hN_BP : (40 * B_P) ^ 2 ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hN0))
  have hNexp : Real.exp log_thr ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by
      exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hN0)))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_thr : log_thr ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos log_thr) hNexp
    rwa [Real.log_exp] at h
  have hlog25 : (25 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlog_thr
  have hlog_a4 : (a : ℝ) ^ 4 ≤ Real.log (N : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog_thr)
  have hlog_b : 4 * (b.natAbs + 1 : ℝ) ≤ Real.log (N : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_thr)
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlog25]
  have hsqrt_log5 : (5 : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) := by
    rw [show (5 : ℝ) = Real.sqrt 25 by norm_num]; exact Real.sqrt_le_sqrt hlog25
  have hsqrt_log_a2 : (a : ℝ) ^ 2 ≤ Real.sqrt (Real.log (N : ℝ)) := by
    have h1 : Real.sqrt ((a : ℝ) ^ 4) = (a : ℝ) ^ 2 := by
      have : (a : ℝ) ^ 4 = ((a : ℝ) ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (sq_nonneg _)]
    rw [← h1]; exact Real.sqrt_le_sqrt hlog_a4
  have hM625 : (625 : ℝ) ≤ (M : ℝ) := by nlinarith only [hlog25, hMlo]
  have hM1 : 1 ≤ M := by
    by_contra h0; push Not at h0
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hM625; linarith only [hM625]
  have hMmin : max 2 (4 * (b.natAbs + 1)) ≤ M := by
    have hM2 : 2 ≤ M := by
      by_contra hlt; push Not at hlt
      have : (M : ℝ) ≤ 1 := by exact_mod_cast (by omega : M ≤ 1)
      linarith only [this, hM625]
    have hMb : 4 * (b.natAbs + 1) ≤ M := by
      have h1 : (4 * (b.natAbs + 1) : ℝ) ≤ (M : ℝ) := by
        have hsq : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlog1]
        push_cast; linarith only [hlog_b, hsq, hMlo]
      exact_mod_cast h1
    exact max_le hM2 hMb
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hMge1
  obtain ⟨K, hKeq'⟩ := hNeven
  have hKeq : N = 2 * K := by omega
  have hM2_le_sqrtN : (M : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
    have h1 : ((M : ℝ) ^ 2) ^ 2 = (M : ℝ) ^ 4 := by ring
    have h2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    nlinarith only [h1, h2, hM4, Real.sqrt_nonneg (N : ℝ)]
  have hP_bd : ∀ m ∈ Finset.Icc 1 M,
      |polyVal a b c_poly m| ≤ (B_P : ℤ) * (M : ℤ) ^ 2 :=
    poly_val_abs_bound a b c_poly hM1
  have h10P : ∀ m ∈ Finset.Icc 1 M, 10 * |2 * polyVal a b c_poly m| < (N : ℤ) := by
    intro m hm
    have hBP_sq : 40 * (B_P : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : (40 * (B_P : ℝ)) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN_BP
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have h40 : 40 * (B_P : ℝ) * (M : ℝ) ^ 2 ≤ (N : ℝ) := by
      have hmul := mul_le_mul hBP_sq hM2_le_sqrtN (by positivity) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hNpos.le] at hmul
      linarith only [hmul]
    have h40z : 40 * (B_P : ℤ) * (M : ℤ) ^ 2 ≤ (N : ℤ) := by exact_mod_cast h40
    have h20 : 10 * |2 * polyVal a b c_poly m| = 20 * |polyVal a b c_poly m| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; ring
    have hpm := hP_bd m hm
    have hpos_BM : (0 : ℤ) < (B_P : ℤ) * (M : ℤ) ^ 2 := by
      have : 1 ≤ B_P := by omega
      positivity
    linarith only [h20, hpm, h40z, hpos_BM]
  set X : ℝ := (M : ℝ) / (10 * Real.sqrt (Real.log (N : ℝ)))
  have hX_ge2 : 2 ≤ X := by
    dsimp only [X]
    rw [le_div_iff₀ (by positivity)]
    have hsqlog : Real.sqrt (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (by linarith only [hlog1])
    nlinarith only [hMlo, hlog25, hsqrt_log5, hsqlog]
  set R₀ : ℕ := ⌊X⌋₊
  have hR₀_le_X : (R₀ : ℝ) ≤ X := Nat.floor_le (by linarith only [hX_ge2])
  have hX_lt_R₀1 : X < (R₀ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hR₀_ge2 : 2 ≤ R₀ := Nat.le_floor hX_ge2
  have hR₀1 : 1 ≤ R₀ := by omega
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀1
  have hX_half_le_R₀ : X / 2 ≤ (R₀ : ℝ) := by linarith only [hX_ge2, hX_lt_R₀1]
  have h10a2R₀ : 10 * a ^ 2 * R₀ ≤ M := by
    have h1 : 10 * (a : ℝ) ^ 2 * (R₀ : ℝ) ≤ (M : ℝ) := by
      have h2 : (R₀ : ℝ) * (10 * Real.sqrt (Real.log (N : ℝ))) ≤ (M : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hR₀_le_X
      nlinarith only [h2, hsqrt_log_a2, hR₀pos]
    exact_mod_cast h1
  have h10R₀ : 10 * R₀ ≤ M := by
    have : 1 ≤ a ^ 2 := by nlinarith
    nlinarith
  set L14 : ℝ := Real.sqrt (Real.sqrt (Real.log (N : ℝ)))
  have hL14_pos : 0 < L14 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hlog1]))
  have hL14_ge1 : 1 ≤ L14 := by
    have h1 : 1 ≤ Real.sqrt (Real.log (N : ℝ)) := by linarith only [hsqrt_log5]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.sqrt (Real.log (N : ℝ))) := Real.sqrt_le_sqrt h1
  have hL54_eq : (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) = Real.log (N : ℝ) * L14 := by
    have hL14_rpow : L14 = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
      dsimp only [L14]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith only [hlog1])]; norm_num
    rw [hL14_rpow]
    conv_rhs => arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
    rw [← Real.rpow_add (by linarith only [hlog1])]; norm_num
  set Err : ℝ := (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)
  have hErr_pos : 0 < Err := by dsimp only [Err]; rw [hL54_eq]; positivity
  have hM_div_sqrtR₀ : (M : ℝ) / Real.sqrt (R₀ : ℝ) ≤ 5 * Real.sqrt (M : ℝ) * L14 := by
    have hR₀_lb : (M : ℝ) / (20 * Real.sqrt (Real.log (N : ℝ))) ≤ (R₀ : ℝ) := by
      have hx2 : X / 2 = (M : ℝ) / (20 * Real.sqrt (Real.log (N : ℝ))) := by dsimp only [X]; ring
      linarith only [hX_half_le_R₀, hx2]
    have hsr : Real.sqrt (M : ℝ) / (Real.sqrt 20 * L14) ≤ Real.sqrt (R₀ : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hR₀_lb
      rw [Real.sqrt_div hMpos.le, Real.sqrt_mul (by norm_num)] at h1
      exact h1
    have hsr20 : Real.sqrt 20 ≤ 5 := by
      rw [show (5 : ℝ) = Real.sqrt 25 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hR₀pos)]
    calc (M : ℝ)
        = (Real.sqrt (M : ℝ) * L14) * (Real.sqrt (M : ℝ) / L14) := by
          have hLne : L14 ≠ 0 := hL14_pos.ne'
          field_simp [hLne]; exact (Real.sq_sqrt hMpos.le).symm
      _ ≤ (5 * Real.sqrt (M : ℝ) * L14) * (Real.sqrt (M : ℝ) / (Real.sqrt 20 * L14)) := by
          have h1 : Real.sqrt (M : ℝ) / L14 ≤ 5 * (Real.sqrt (M : ℝ) / (Real.sqrt 20 * L14)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hL14_pos (by positivity)]
            have hpos := mul_pos (Real.sqrt_pos.mpr hMpos) hL14_pos
            nlinarith only [hsr20, hpos]
          calc (Real.sqrt (M : ℝ) * L14) * (Real.sqrt (M : ℝ) / L14)
              ≤ (Real.sqrt (M : ℝ) * L14) * (5 * (Real.sqrt (M : ℝ) / (Real.sqrt 20 * L14))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (5 * Real.sqrt (M : ℝ) * L14) * (Real.sqrt (M : ℝ) / (Real.sqrt 20 * L14)) := by ring
      _ ≤ (5 * Real.sqrt (M : ℝ) * L14) * Real.sqrt (R₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hsr (by positivity)
  have hGalN : ∀ (q' : ℕ) (Δ : ℝ), 1 ≤ q' → q' ≤ 2 * R₀ → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q' : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        ∑ k ∈ (Finset.Icc 1 q').filter (fun k => Nat.Coprime k q'),
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (q' : ℝ) + β) -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q' β‖ ^ 2)
        (-Δ) Δ volume ≤
      C_gal * (q' : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    intro q' Δ hq1 hq2R hΔlo hΔhi
    have hq4N : q' ^ 4 ≤ N := by
      have hqM : q' ≤ M := by omega
      have h1 : (q' : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hqM) 4
      exact_mod_cast le_trans h1 hM4
    exact hGal_raw N q' Δ hN_gal hq1 hq4N hΔlo hΔhi
  have hcirc := circle_identity_poly a b c_poly W φ hWsupp N M (by omega : 10 ≤ N) h10P
  have hsplit := circle_split_poly a b c_poly W φ (N := N) (M := M) (R₀ := R₀) hR₀1 h10R₀
  have hminor :
      |(∫ α in (Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1) \
          ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀,
            SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2),
          SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 *
            F_poly a b c_poly φ M α *
            SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)).re| ≤
      (22 * Cp * KW0 ^ 2) * Err := by
    have hm1 := (Complex.abs_re_le_norm _).trans
      (minor_integral_bound_poly ha hKW0 hWbdd hCpois hPois_raw (by omega : 2 ≤ N) hMmin hR₀1 h10R₀)
    have hsqrta_ge1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast ha)
    have hinner : 2 * Real.sqrt (a : ℝ) * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ) ≤
        11 * Real.sqrt (a : ℝ) * Real.sqrt (M : ℝ) * L14 := by
      have h1 : 2 * Real.sqrt (a : ℝ) * ((M : ℝ) / Real.sqrt (R₀ : ℝ)) ≤
          10 * Real.sqrt (a : ℝ) * Real.sqrt (M : ℝ) * L14 := by
        have := mul_le_mul_of_nonneg_left hM_div_sqrtR₀ (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (a : ℝ))
        linarith only [this]
      have h2 : Real.sqrt (M : ℝ) ≤ Real.sqrt (a : ℝ) * Real.sqrt (M : ℝ) * L14 := by
        have h2a : Real.sqrt (M : ℝ) ≤ Real.sqrt (a : ℝ) * Real.sqrt (M : ℝ) :=
          le_mul_of_one_le_left (Real.sqrt_nonneg _) hsqrta_ge1
        exact h2a.trans (le_mul_of_one_le_right (by positivity) hL14_ge1)
      have h3 : 2 * Real.sqrt (a : ℝ) * (M : ℝ) / Real.sqrt (R₀ : ℝ) =
          2 * Real.sqrt (a : ℝ) * ((M : ℝ) / Real.sqrt (R₀ : ℝ)) := by ring
      linarith only [h1, h2, h3]
    calc _
        ≤ C_pois * (2 * Real.sqrt (a : ℝ) * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) *
            (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) := hm1
      _ ≤ C_pois * (11 * Real.sqrt (a : ℝ) * Real.sqrt (M : ℝ) * L14) *
            (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hCpois.le) (by positivity)
      _ = (22 * Cp * KW0 ^ 2) * Err := by dsimp only [Cp, Err]; rw [hL54_eq]; ring
  have hrepl := ((Complex.abs_re_le_norm _).trans
    (major_arc_replacement_bound_poly ha hKW0 hKW2 hCpois hCgal hWsupp hWbdd hW2nd hPois_raw
      (by omega : 20 ≤ N) hM1 hMmin hR₀1 h10a2R₀ hM4 hGalN)).trans
    (repl_terms_le_err hCp_pos hCgal hKW0 hKW2 hNpos hMpos hlog1 hsqrtM_ge1 hM2_le_sqrtN (by omega) hR₀_le_X)
  have hmain := poly_trunc_tail_cW_bound a b c_poly ha hKW0 hKW1 hKW2 hKφ0 (hWsm 0).continuous
    hWsupp hWbdd hWlip hW2nd hφbdd (by omega : 100 ≤ N) hKeq hM1 hR₀1 h10R₀ hMlo hM4 h10P hP_bd
    hlog1 hM_div_sqrtR₀
  dsimp only at hmain hrepl ⊢
  have hLHS_eq :
      Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) *
        SingleNSquareShiftFiveHalvesGrhAux.R_W_fn W N (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)) -
      (intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 volume) * (N : ℝ) *
        Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) *
          S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)) =
      ((∑ r ∈ Finset.Icc 1 R₀, ∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
          let q₁ : ℕ := (2 * r) / Nat.gcd k (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (k + r) (2 * r)
          let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2 *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2 *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
            (-rad) rad volume).re -
        (intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 volume) * (N : ℝ) *
          ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
            S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)) +
      (∑ r ∈ Finset.Icc 1 R₀, ∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
          let q₁ : ℕ := (2 * r) / Nat.gcd k (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (k + r) (2 * r)
          let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            ((SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2) *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
              (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2) *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
            (-rad) rad volume).re +
      (∫ α in (Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1) \
          ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀,
            SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2),
          SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 *
            F_poly a b c_poly φ M α *
            SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)).re := by
    rw [← hcirc, hsplit, Complex.add_re, Complex.add_re]; ring
  have hgoal_eq :
      |Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) *
          SingleNSquareShiftFiveHalvesGrhAux.R_W_fn W N (((N : ℤ) - 2 * polyVal a b c_poly m).toNat)) -
        (intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 volume) * (N : ℝ) *
          Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) *
            S_gold_fn (((N : ℤ) - 2 * polyVal a b c_poly m).toNat))| ≤
      C * Err := by
    rw [hLHS_eq]
    have htri3 : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z =>
      (abs_add_le (x + y) z).trans (by linarith only [abs_add_le x y])
    refine (htri3 _ _ _).trans ?_
    have hC_eq : C * Err = Err + (22 * Cp * KW0 ^ 2) * Err +
        (Cp * C_gal + 8 * Cp * Real.sqrt C_gal * KW0 + Cp * Real.sqrt C_gal * KW2) * Err +
        (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2 +
         (a : ℝ) * KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) +
         12 * KW0 * KW1 * Kφ0) * Err := by dsimp only [C]; ring
    linarith only [hmain, hrepl, hminor, hC_eq, hErr_pos]
  exact hgoal_eq.trans_eq (by dsimp only [Err]; ring)

end

end Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.CircleMethod
