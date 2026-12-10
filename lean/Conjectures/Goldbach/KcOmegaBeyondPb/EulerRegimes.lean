import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift
import Conjectures.Goldbach.KcOmegaBeyondPbClt.Common
import Conjectures.Goldbach.KcOmegaBeyondPbClt.SliceMainPeak
import Conjectures.Goldbach.KcOmegaBeyondPb.SrBounds

/-!
# Euler product helpers, subcritical regime, and band main-term approximation

Provides:
1. `euler_at_props`: convergence and Lipschitz regularity of the frozen Euler product `Fdag b ξ`
   on `[0, P_b]` via `bShift b = b * P_b`.
2. `regime_subcritical`: Theorem 1.14 in the subcritical band `L2 / C ≤ r ≤ (P_b - η₀) * L2`.
3. `main_term_approx_band`: uniform conversion `Afun * (Hstar / P^h) ≈ sliceMain` on
   `|(i : ℝ) - P_b * L2| ≤ 2 * η₀ * L2`.
-/

namespace KcBeyondPb

noncomputable section

open Finset Real Filter KcBeyondPbClt
open scoped BigOperators Classical

/-! ### 1. Euler product `GpartAt`, `GAt`, and `Fdag` for `ξ ∈ [0, P_b]` -/

def GpartAt (b : ℤ) (ξ : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ KcSatheShift.Pb b),
    Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * PhiFrozen b ξ p

def GAt (b : ℤ) (ξ : ℝ) : ℝ :=
  KcSatheShift.Glim false (bShift b) ξ /
    Real.exp (ξ * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ)))

def Fdag (b : ℤ) (ξ : ℝ) : ℝ :=
  KcSatheShift.Sb b / Real.Gamma (1 + ξ) *
    Real.exp (ξ * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) * GAt b ξ

lemma Gpart_bShift_eq_at {b : ℤ} (hb : b ≠ 0) (heven : Even b) (ξ : ℝ) {y : ℕ}
    (hy : KcSatheShift.Pb b < y) :
    KcSatheShift.Gpart (bShift b) ξ y =
      Real.exp (ξ * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) * GpartAt b ξ y := by
  unfold KcSatheShift.Gpart GpartAt
  have hsplit : (Finset.range y).filter Nat.Prime =
      insert (KcSatheShift.Pb b) ((Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ KcSatheShift.Pb b)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hpr⟩
      by_cases hpeq : p = KcSatheShift.Pb b
      · exact Or.inl hpeq
      · exact Or.inr ⟨hlt, hpr, hpeq⟩
    · rintro (rfl | ⟨hlt, hpr, _⟩)
      · exact ⟨hy, Pb_prime hb⟩
      · exact ⟨hlt, hpr⟩
  have hnotmem : KcSatheShift.Pb b ∉ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ KcSatheShift.Pb b) := by simp
  rw [hsplit, Finset.prod_insert hnotmem]
  have hPhi_at_P : KcSatheShift.Phi (bShift b) ξ (KcSatheShift.Pb b) = 1 := by
    unfold KcSatheShift.Phi
    have hdvd : (KcSatheShift.Pb b : ℤ) ∣ bShift b := dvd_mul_left (KcSatheShift.Pb b : ℤ) b
    have hgt2 : KcSatheShift.Pb b ≠ 2 := by have := Pb_gt_two hb heven; omega
    simp [hdvd, hgt2]
  rw [hPhi_at_P, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := Finset.mem_filter.mp hp
  have hpr : Nat.Prime p := hp'.2.1
  have hne : p ≠ KcSatheShift.Pb b := hp'.2.2
  congr 1
  unfold KcSatheShift.Phi PhiFrozen
  have hdvd_iff : (p : ℤ) ∣ bShift b ↔ (p : ℤ) ∣ b := by
    rw [prime_dvd_bShift_iff hb hpr]; exact ⟨fun h => h.resolve_right hne, Or.inl⟩
  by_cases hgt2 : 2 < p
  · have hpne2 : p ≠ 2 := by omega
    simp [hpr, hgt2, hdvd_iff, hpne2]
  · have heven' := bShift_even heven
    by_cases hp2 : p = 2
    · simp [hp2, heven']
    · simp [hgt2, hp2]

lemma Gpart_base_eq_at {b : ℤ} (hb : b ≠ 0) (heven : Even b) (ξ : ℝ) {y : ℕ}
    (hy : KcSatheShift.Pb b < y) :
    KcSatheShift.Gpart b ξ y =
      Real.exp (ξ * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) *
        PhiFrozen b ξ (KcSatheShift.Pb b) * GpartAt b ξ y := by
  unfold KcSatheShift.Gpart GpartAt
  have hsplit : (Finset.range y).filter Nat.Prime =
      insert (KcSatheShift.Pb b) ((Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ KcSatheShift.Pb b)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hpr⟩
      by_cases hpeq : p = KcSatheShift.Pb b
      · exact Or.inl hpeq
      · exact Or.inr ⟨hlt, hpr, hpeq⟩
    · rintro (rfl | ⟨hlt, hpr, _⟩)
      · exact ⟨hy, Pb_prime hb⟩
      · exact ⟨hlt, hpr⟩
  have hnotmem : KcSatheShift.Pb b ∉ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ KcSatheShift.Pb b) := by simp
  rw [hsplit, Finset.prod_insert hnotmem]
  have hPhiP : KcSatheShift.Phi b ξ (KcSatheShift.Pb b) = PhiFrozen b ξ (KcSatheShift.Pb b) := by
    unfold KcSatheShift.Phi PhiFrozen
    have hgt2 : 2 < KcSatheShift.Pb b := Pb_gt_two hb heven
    have hnd : ¬ ((KcSatheShift.Pb b : ℤ) ∣ b) := Pb_not_dvd hb
    simp [Pb_prime hb, hgt2, hnd]
  rw [hPhiP]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := Finset.mem_filter.mp hp
  congr 1
  unfold KcSatheShift.Phi PhiFrozen
  by_cases hgt2 : 2 < p
  · have hpne2 : p ≠ 2 := by omega
    simp [hp'.2.1, hgt2, hpne2]
  · by_cases hp2 : p = 2
    · simp [hp2, heven]
    · simp [hgt2, hp2]

lemma Fdag_eq_Sb_exp_Afun {b : ℤ} (ξ : ℝ) :
    Fdag b ξ = KcSatheShift.Sb b * Real.exp (-(KcSatheShift.sb (bShift b) * ξ)) *
      KcSatheShift.Afun false (bShift b) ξ := by
  unfold Fdag GAt KcSatheShift.Afun
  have hexp : Real.exp (ξ * Real.log (1 - 1 / (KcSatheShift.Pb b : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
  rw [mul_assoc (KcSatheShift.Sb b / Real.Gamma (1 + ξ)), mul_div_cancel₀ _ hexp]
  have hcancel : Real.exp (-(KcSatheShift.sb (bShift b) * ξ)) *
      Real.exp (KcSatheShift.sb (bShift b) * ξ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc KcSatheShift.Sb b / Real.Gamma (1 + ξ) * KcSatheShift.Glim false (bShift b) ξ
      = KcSatheShift.Sb b * 1 * KcSatheShift.Glim false (bShift b) ξ / Real.Gamma (1 + ξ) := by ring
    _ = KcSatheShift.Sb b * (Real.exp (-(KcSatheShift.sb (bShift b) * ξ)) *
          Real.exp (KcSatheShift.sb (bShift b) * ξ)) *
          KcSatheShift.Glim false (bShift b) ξ / Real.Gamma (1 + ξ) := by rw [hcancel]
    _ = _ := by ring

lemma mainCoeff_eq_gP_Fdag {b : ℤ} : mainCoeff b = gP b * Fdag b (KcSatheShift.Pb b : ℝ) := by
  unfold mainCoeff Fdag GAt Gfrozen; rfl

lemma abs_exp_neg_sub_le {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-(s * x)) - Real.exp (-(s * y))| ≤ s * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · have h := this hy hx (le_of_not_ge hxy)
    rwa [abs_sub_comm, abs_sub_comm y x] at h
  have h1 : Real.exp (-(s * y)) ≤ Real.exp (-(s * x)) := Real.exp_le_exp.mpr (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  have h2 : Real.exp (-(s * x)) - Real.exp (-(s * y)) =
      Real.exp (-(s * x)) * (1 - Real.exp (-(s * (y - x)))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [h2]
  have he1 : Real.exp (-(s * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h3 : 1 - Real.exp (-(s * (y - x))) ≤ s * (y - x) := by
    linarith [Real.add_one_le_exp (-(s * (y - x)))]
  have hnn : 0 ≤ 1 - Real.exp (-(s * (y - x))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  exact (mul_le_of_le_one_left hnn he1).trans h3

lemma euler_at_props {b : ℤ} (hb : b ≠ 0) (heven : Even b) :
    (∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ (KcSatheShift.Pb b : ℝ) →
      Tendsto (GpartAt b ξ) atTop (nhds (GAt b ξ))) ∧
    ∃ M_F L_F : ℝ, 0 < M_F ∧ 0 < L_F ∧
      (∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ (KcSatheShift.Pb b : ℝ) → 0 < Fdag b ξ ∧ Fdag b ξ ≤ M_F) ∧
      (∀ ξ ξ' : ℝ, 0 ≤ ξ → ξ ≤ (KcSatheShift.Pb b : ℝ) →
        0 ≤ ξ' → ξ' ≤ (KcSatheShift.Pb b : ℝ) → |Fdag b ξ - Fdag b ξ'| ≤ L_F * |ξ - ξ'|) := by
  set P := KcSatheShift.Pb b
  set b' := bShift b
  have hb' : b' ≠ 0 := bShift_ne_zero hb
  have hR : 0 < MainPeak.R_of b := MainPeak.R_of_pos b
  have hRC : KcSatheShift.RCond false b' (MainPeak.R_of b) := MainPeak.RCond_mul_Pb hb heven
  obtain ⟨K1, hK1, hblk⟩ := KcSatheShift.blkEuler_proof (MainPeak.R_of b) hR
  have hEul := hblk false b' hb' hRC
  have hPRq : (P : ℝ) ≤ KcSatheShift.Rq false (MainPeak.R_of b) := by
    have h1 : (P : ℝ) ≤ MainPeak.R_of b := by unfold MainPeak.R_of; linarith
    exact h1.trans ((KcSatheShift.R_lt_Qr _).le.trans (KcSatheShift.Qr_le_Rq false _))
  have hSb_pos : 0 < KcSatheShift.Sb b := by
    have hm := mainCoeff_pos hb heven
    have h1 := mainCoeff_eq_Sb_mul_Afun hb heven
    have hSb' : KcSatheShift.Sb b' = gP b * KcSatheShift.Sb b := Sb_bShift_eq hb heven
    have hg := gP_pos hb heven
    have hAP : 0 < KcSatheShift.Afun false b' (P : ℝ) :=
      lt_of_lt_of_le (by positivity) (hEul.1 (P : ℝ) (Nat.cast_nonneg _) hPRq).2.1
    have hexp : 0 < Real.exp (-(KcSatheShift.sb b' * (P : ℝ))) := Real.exp_pos _
    rw [h1, hSb'] at hm
    by_contra hle; push Not at hle
    have : gP b * KcSatheShift.Sb b * KcSatheShift.Afun false b' (P : ℝ) *
        Real.exp (-(KcSatheShift.sb b' * (P : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hg.le hle) hAP.le) hexp.le
    linarith
  have htend : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ (P : ℝ) → Tendsto (GpartAt b ξ) atTop (nhds (GAt b ξ)) := by
    intro ξ hξ0 hξP
    have h1 := (hEul.1 ξ hξ0 (hξP.trans hPRq)).1
    have hexp_pos : 0 < Real.exp (ξ * Real.log (1 - 1 / (P : ℝ))) := Real.exp_pos _
    refine (h1.div_const (Real.exp (ξ * Real.log (1 - 1 / (P : ℝ))))).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop P] with y hy
    change KcSatheShift.Gpart b' ξ y / _ = GpartAt b ξ y
    rw [Gpart_bShift_eq_at hb heven ξ hy, mul_div_cancel_left₀ _ hexp_pos.ne']
  set s := KcSatheShift.sb b'
  have hs0 : 0 ≤ s := KcSatheShift.sb_nonneg b'
  refine ⟨htend, KcSatheShift.Sb b * K1, KcSatheShift.Sb b * (K1 + K1 * s) + 1,
    by positivity, by positivity, ?_, ?_⟩
  · intro ξ hξ0 hξP
    obtain ⟨_, hAlo, hAhi⟩ := hEul.1 ξ hξ0 (hξP.trans hPRq)
    rw [Fdag_eq_Sb_exp_Afun]
    have hexp_pos : 0 < Real.exp (-(s * ξ)) := Real.exp_pos _
    have hexp_le1 : Real.exp (-(s * ξ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hApos : 0 < KcSatheShift.Afun false b' ξ := lt_of_lt_of_le (by positivity) hAlo
    refine ⟨by positivity, ?_⟩
    calc KcSatheShift.Sb b * Real.exp (-(s * ξ)) * KcSatheShift.Afun false b' ξ
        ≤ KcSatheShift.Sb b * 1 * K1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le1 hSb_pos.le) hAhi hApos.le (by positivity)
      _ = KcSatheShift.Sb b * K1 := by ring
  · intro ξ ξ' hξ0 hξP hξ'0 hξ'P
    obtain ⟨_, hAlo, hAhi⟩ := hEul.1 ξ hξ0 (hξP.trans hPRq)
    obtain ⟨_, hA'lo, hA'hi⟩ := hEul.1 ξ' hξ'0 (hξ'P.trans hPRq)
    have hLip := hEul.2 ξ ξ' hξ0 (hξP.trans hPRq) hξ'0 (hξ'P.trans hPRq)
    rw [Fdag_eq_Sb_exp_Afun, Fdag_eq_Sb_exp_Afun]
    have hrew : KcSatheShift.Sb b * Real.exp (-(s * ξ)) * KcSatheShift.Afun false b' ξ -
        KcSatheShift.Sb b * Real.exp (-(s * ξ')) * KcSatheShift.Afun false b' ξ' =
        KcSatheShift.Sb b * (Real.exp (-(s * ξ)) * (KcSatheShift.Afun false b' ξ - KcSatheShift.Afun false b' ξ') +
          (Real.exp (-(s * ξ)) - Real.exp (-(s * ξ'))) * KcSatheShift.Afun false b' ξ') := by ring
    rw [hrew, abs_mul, abs_of_pos hSb_pos]
    have hexp1 : |Real.exp (-(s * ξ))| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hA'abs : |KcSatheShift.Afun false b' ξ'| ≤ K1 := by
      rw [abs_of_pos (lt_of_lt_of_le (by positivity) hA'lo)]; exact hA'hi
    have h1 : |Real.exp (-(s * ξ)) * (KcSatheShift.Afun false b' ξ - KcSatheShift.Afun false b' ξ')| ≤
        K1 * |ξ - ξ'| := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hexp1).trans hLip
    have h2 : |(Real.exp (-(s * ξ)) - Real.exp (-(s * ξ'))) * KcSatheShift.Afun false b' ξ'| ≤
        K1 * s * |ξ - ξ'| := by
      rw [abs_mul]
      have := mul_le_mul (abs_exp_neg_sub_le hs0 hξ0 hξ'0) hA'abs (abs_nonneg _) (by positivity)
      linarith
    have h3 : |Real.exp (-(s * ξ)) * (KcSatheShift.Afun false b' ξ - KcSatheShift.Afun false b' ξ') +
          (Real.exp (-(s * ξ)) - Real.exp (-(s * ξ'))) * KcSatheShift.Afun false b' ξ'| ≤
        (K1 + K1 * s) * |ξ - ξ'| :=
      (abs_add_le _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 hSb_pos.le
    have hnn : 0 ≤ |ξ - ξ'| := abs_nonneg _
    nlinarith

/-! ### 2. Subcritical regime `L2 / C ≤ r ≤ (P_b - η₀) * L2` -/

theorem regime_subcritical {b : ℤ} (hb : b ≠ 0) (heven : Even b) {C η₀ ε : ℝ}
    (hC : 1 ≤ C) (hη₀ : 0 < η₀) (hη14 : η₀ ≤ 1 / 4) (hε : 0 < ε) :
    ∃ x₀ : ℕ, 16 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j →
      let L2 : ℝ := Real.log (Real.log (x : ℝ))
      let r : ℕ := j - 1
      L2 / C ≤ (r : ℝ) → (r : ℝ) ≤ ((KcSatheShift.Pb b : ℝ) - η₀) * L2 →
      |(KcSatheShift.pib b j x : ℝ) -
        Fdag b ((r : ℝ) / L2) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
          Sr (KcSatheShift.Pb b) L2 r| ≤
        ε * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * Sr (KcSatheShift.Pb b) L2 r := by
  set P := KcSatheShift.Pb b
  have hP3 : 3 ≤ P := by have := Pb_gt_two hb heven; omega
  have hP3r : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
  obtain ⟨htend_at, M_F, _, hMF_pos, _, hF_bd, _⟩ := euler_at_props hb heven
  have hSathe := (Conjectures.Goldbach.KcOmegaSatheShift b hb).1 ((P : ℝ) - η₀) (by linarith)
    (by change (P : ℝ) - η₀ < (P : ℝ); linarith)
  obtain ⟨c_s, hc_s, K_s, hK_s, hS_eps⟩ := hSathe
  obtain ⟨x_s, hx_s⟩ := hS_eps (ε / 4) (by positivity)
  set δ_sr : ℝ := ε / (2 * M_F)
  obtain ⟨L2_sr, hL2sr4, hSr_rat⟩ := subcritical_Sr_ratio P hP3 hC hη₀ (by linarith) (show 0 < δ_sr by positivity)
  set L2_exp : ℝ := max (max L2_sr (2 * C)) (C / c_s * Real.log (4 * K_s / ε + 1))
  set x_L2 : ℕ := Nat.ceil (Real.exp (Real.exp L2_exp)) + 16
  refine ⟨max x_s x_L2, by omega, ?_⟩
  intro x hx j hj L2 r hrlo hrhi
  have hxs' : x_s ≤ x := le_trans (le_max_left _ _) hx
  have hxL' : x_L2 ≤ x := le_trans (le_max_right _ _) hx
  have hx_ee : Real.exp (Real.exp L2_exp) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (Real.exp (Real.exp L2_exp)) ≤ x by omega))
  have hxpos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hx_ee
  have hL_ge : Real.exp L2_exp ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hx_ee; rwa [Real.log_exp] at this
  have hL2_ge : L2_exp ≤ L2 := by
    have := Real.log_le_log (Real.exp_pos _) hL_ge; rwa [Real.log_exp] at this
  have hL2_sr : L2_sr ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL2_ge
  have hL2_2C : 2 * C ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL2_ge
  have hL2_c : C / c_s * Real.log (4 * K_s / ε + 1) ≤ L2 := le_trans (le_max_right _ _) hL2_ge
  have hL2pos : 0 < L2 := by linarith
  have hLpos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hL_ge
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by
    have : (2 : ℝ) ≤ L2 / C := (le_div_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hr1 : 1 ≤ r := by exact_mod_cast (show (1 : ℝ) ≤ (r : ℝ) by linarith)
  have hr_cast : ((j : ℝ) - 1 - 0) = (r : ℝ) := by
    dsimp only [r]; rw [sub_zero, Nat.cast_sub hj, Nat.cast_one]
  have hS := hx_s x hxs' j (by simpa [heven] using hr1) (by simpa [heven, hr_cast] using hrhi)
  simp only [heven, ↓reduceIte, Nat.sub_zero] at hS
  obtain ⟨G_s, hGs_tend, hGs_bd⟩ := hS
  set ξ : ℝ := (r : ℝ) / L2
  have hξ0 : 0 ≤ ξ := div_nonneg (Nat.cast_nonneg r) hL2pos.le
  have hξP : ξ ≤ (P : ℝ) := by
    dsimp only [ξ]; rw [div_le_iff₀ hL2pos]; nlinarith
  have hG_prod : Tendsto (KcSatheShift.Gpart b ξ) atTop
      (nhds (Real.exp (ξ * Real.log (1 - 1 / (P : ℝ))) * PhiFrozen b ξ P * GAt b ξ)) := by
    have h1 := (htend_at ξ hξ0 hξP).const_mul
      (Real.exp (ξ * Real.log (1 - 1 / (P : ℝ))) * PhiFrozen b ξ P)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop P] with y hy
    exact (Gpart_base_eq_at hb heven ξ hy).symm
  have hGs_tend' : Tendsto (KcSatheShift.Gpart b ξ) atTop (nhds G_s) := by
    refine hGs_tend.congr fun y => ?_
    unfold KcSatheShift.Gpart KcSatheShift.Phi
    refine Finset.prod_congr rfl fun p _ => by simp [heven]
  have hGs_eq : G_s = Real.exp (ξ * Real.log (1 - 1 / (P : ℝ))) * PhiFrozen b ξ P * GAt b ξ :=
    tendsto_nhds_unique hGs_tend' hG_prod
  have hPhiP : PhiFrozen b ξ P = 1 + ((P : ℝ) - 1) * ξ / (((P : ℝ) - 2) * ((P : ℝ) - ξ)) := by
    unfold PhiFrozen; exact if_pos ⟨Pb_prime hb, Pb_gt_two hb heven, Pb_not_dvd hb⟩
  set M0 : ℝ := L2 ^ r / (r.factorial : ℝ)
  have hM0_nn : 0 ≤ M0 := by positivity
  have hSr_ge_M0 : M0 ≤ Sr P L2 r := by
    rw [Sr_eq]
    have h0 := Finset.single_le_sum (fun h _ => tS_nonneg P hP3 L2 hL2pos.le r h)
      (Finset.mem_range.mpr (Nat.succ_pos r))
    have h00 : tS P L2 r 0 = M0 := by unfold tS; simp [M0]
    rwa [h00] at h0
  have hKexp : K_s * Real.exp (-c_s * (r : ℝ)) ≤ ε / 4 := by
    have h1 : Real.log (4 * K_s / ε + 1) ≤ c_s * (r : ℝ) := by
      have ha : (1 / c_s) * Real.log (4 * K_s / ε + 1) ≤ L2 / C := by
        rw [le_div_iff₀ (by linarith)]
        have : 1 / c_s * Real.log (4 * K_s / ε + 1) * C = C / c_s * Real.log (4 * K_s / ε + 1) := by ring
        linarith
      have hb' := mul_le_mul_of_nonneg_left (ha.trans hrlo) hc_s.le
      have he : c_s * (1 / c_s * Real.log (4 * K_s / ε + 1)) = Real.log (4 * K_s / ε + 1) := by field_simp
      linarith
    have h2 : Real.exp (-c_s * (r : ℝ)) ≤ (4 * K_s / ε + 1)⁻¹ := by
      rw [show -c_s * (r : ℝ) = -(c_s * (r : ℝ)) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) ((Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr h1))
    have h3 : (4 * K_s / ε + 1)⁻¹ ≤ ε / (4 * K_s) := by
      rw [show ε / (4 * K_s) = (4 * K_s / ε)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by linarith)
    calc K_s * Real.exp (-c_s * (r : ℝ)) ≤ K_s * (ε / (4 * K_s)) := mul_le_mul_of_nonneg_left (h2.trans h3) hK_s.le
      _ = ε / 4 := by field_simp
  have hmain_eq : KcSatheShift.Sb b / Real.Gamma (1 + ξ) * G_s *
      ((x : ℝ) * L2 ^ r / ((r.factorial : ℝ) * Real.log (x : ℝ) ^ 2)) =
      Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * (PhiFrozen b ξ P * M0) := by
    rw [hGs_eq]; unfold Fdag; dsimp only [M0]; ring
  have hM_eq : (x : ℝ) * L2 ^ r / ((r.factorial : ℝ) * Real.log (x : ℝ) ^ 2) =
      ((x : ℝ) / Real.log (x : ℝ) ^ 2) * M0 := by dsimp only [M0]; ring
  have h1 : |(KcSatheShift.pib b j x : ℝ) -
      Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * (PhiFrozen b ξ P * M0)| ≤
      (ε / 2) * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * M0 := by
    have hGs_bd' : |(KcSatheShift.pib b j x : ℝ) -
        Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * (PhiFrozen b ξ P * M0)| ≤
        (K_s * Real.exp (-c_s * (r : ℝ)) + ε / 4) * (((x : ℝ) / Real.log (x : ℝ) ^ 2) * M0) := by
      rw [← hmain_eq, ← hM_eq]; exact hGs_bd
    exact hGs_bd'.trans (by
      have := mul_le_mul_of_nonneg_right (show K_s * Real.exp (-c_s * (r : ℝ)) + ε / 4 ≤ ε / 2 by linarith)
        (show 0 ≤ ((x : ℝ) / Real.log (x : ℝ) ^ 2) * M0 by positivity)
      linarith only [this])
  have h2 : |Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * (PhiFrozen b ξ P * M0) -
      Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * Sr P L2 r| ≤
      (ε / 2) * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * M0 := by
    have hrew : Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * (PhiFrozen b ξ P * M0) -
        Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * Sr P L2 r =
        Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * (PhiFrozen b ξ P * M0 - Sr P L2 r) := by ring
    rw [hrew, abs_mul, abs_sub_comm]
    have hFpos := (hF_bd ξ hξ0 hξP).1
    have hFle := (hF_bd ξ hξ0 hξP).2
    rw [abs_of_nonneg (mul_nonneg hFpos.le (by positivity))]
    have hrat := hSr_rat L2 hL2_sr r hrlo hrhi
    dsimp only at hrat
    change |Sr P L2 r - (1 + ((P : ℝ) - 1) * ξ / (((P : ℝ) - 2) * ((P : ℝ) - ξ))) * M0| ≤ δ_sr * M0 at hrat
    rw [← hPhiP] at hrat
    have h3 : Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * |Sr P L2 r - PhiFrozen b ξ P * M0| ≤
        M_F * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * (δ_sr * M0) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hFle (by positivity)) hrat (abs_nonneg _) (by positivity)
    have h4 : M_F * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * (δ_sr * M0) =
        (ε / 2) * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * M0 := by dsimp only [δ_sr]; field_simp
    linarith
  have htri : |(KcSatheShift.pib b j x : ℝ) -
      Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * Sr P L2 r| ≤
      ε * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * M0 := by
    have := abs_sub_le (KcSatheShift.pib b j x : ℝ)
      (Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * (PhiFrozen b ξ P * M0))
      (Fdag b ξ * ((x : ℝ) / Real.log (x : ℝ) ^ 2) * Sr P L2 r)
    linarith
  exact htri.trans (mul_le_mul_of_nonneg_left hSr_ge_M0 (by positivity))

/-! ### 3. Main-term conversion on the band `|i - P_b * L2| ≤ 2 * η₀ * L2` -/

private lemma main_term_approx_band_finish {b : ℤ} (hb : b ≠ 0) (heven : Even b)
    {θ τ u z : ℝ} (hθ12 : θ ≤ 1 / 2) (hτ_def : τ = θ / 4) (hτ0 : 0 < τ)
    {x h i : ℕ} (hx16 : 16 ≤ x)
    (hL2pos : 0 < Real.log (Real.log (x : ℝ)))
    (h1mt_pos : 0 < 1 - KcSatheShift.sb (bShift b) / Real.log (Real.log (x : ℝ)))
    (hAP_pos : 0 < KcSatheShift.Afun false (bShift b) (KcSatheShift.Pb b : ℝ))
    (hu_def : u = KcSatheShift.Afun false (bShift b) ((i : ℝ) / KcSatheShift.mb (bShift b) x) /
      KcSatheShift.Afun false (bShift b) (KcSatheShift.Pb b : ℝ))
    (hz_def : z = (i : ℝ) * Real.log (1 - KcSatheShift.sb (bShift b) / Real.log (Real.log (x : ℝ))) +
      KcSatheShift.sb (bShift b) * (KcSatheShift.Pb b : ℝ))
    (hu_err : |u - 1| ≤ τ) (hz_abs : |z| ≤ τ / 2) :
    |KcSatheShift.Afun false (bShift b) ((i : ℝ) / KcSatheShift.mb (bShift b) x) *
        (KcSatheShift.Hstar (bShift b) x i / (KcSatheShift.Pb b : ℝ) ^ h) -
      sliceMain b h i x| ≤ θ * sliceMain b h i x := by
  set P := KcSatheShift.Pb b
  set b' := bShift b
  set L := Real.log (x : ℝ)
  set L2 := Real.log L
  set s := KcSatheShift.sb b'
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Pb_prime hb).pos
  have hv_err : |Real.exp z - 1| ≤ τ := by
    have hz12 : |z| ≤ 1 / 2 := hz_abs.trans (by linarith only [hτ_def, hθ12])
    exact (abs_exp_sub_one_le hz12).trans (by linarith only [hz_abs])
  have hprod_err : |u * Real.exp z - 1| ≤ θ := by
    have hrew : u * Real.exp z - 1 = (u - 1) * (Real.exp z - 1) + (u - 1) + (Real.exp z - 1) := by ring
    rw [hrew]
    have h1 : |(u - 1) * (Real.exp z - 1)| ≤ τ * τ := by
      rw [abs_mul]; exact mul_le_mul hu_err hv_err (abs_nonneg _) hτ0.le
    have hτ1 : τ ≤ 1 := by linarith only [hτ_def, hθ12]
    have hτsq : τ * τ ≤ τ := by nlinarith only [hτ0, hτ1]
    have htri1 := abs_add_le ((u - 1) * (Real.exp z - 1) + (u - 1)) (Real.exp z - 1)
    have htri2 := abs_add_le ((u - 1) * (Real.exp z - 1)) (u - 1)
    linarith only [htri1, htri2, h1, hτsq, hu_err, hv_err, hτ_def, hτ0]
  have h1mt_eq : (L2 - s) / L2 = 1 - s / L2 := by field_simp [hL2pos.ne']
  have hratio : KcSatheShift.Afun false b' ((i : ℝ) / KcSatheShift.mb b' x) *
      (KcSatheShift.Hstar b' x i / (P : ℝ) ^ h) = (u * Real.exp z) * sliceMain b h i x := by
    have hmc := mainCoeff_eq_Sb_mul_Afun hb heven
    have hexpz : Real.exp z = ((L2 - s) / L2) ^ i * Real.exp (s * (P : ℝ)) := by
      rw [hz_def, Real.exp_add, ← h1mt_eq, Real.exp_nat_mul, Real.exp_log (by rw [h1mt_eq]; exact h1mt_pos)]
    have hL2i : L2 ^ i ≠ 0 := pow_ne_zero i hL2pos.ne'
    have h1 : KcSatheShift.Afun false b' ((i : ℝ) / KcSatheShift.mb b' x) =
        u * KcSatheShift.Afun false b' (P : ℝ) := by rw [hu_def, div_mul_cancel₀ _ hAP_pos.ne']
    have h2 : (KcSatheShift.mb b' x) ^ i = Real.exp z * (L2 ^ i * Real.exp (-(s * (P : ℝ)))) := by
      have hm_eq : KcSatheShift.mb b' x = L2 - s := rfl
      rw [hm_eq, hexpz, div_pow]
      have hexp_c : Real.exp (s * (P : ℝ)) * Real.exp (-(s * (P : ℝ))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (L2 - s) ^ i = ((L2 - s) ^ i / L2 ^ i * L2 ^ i) * (Real.exp (s * (P : ℝ)) * Real.exp (-(s * (P : ℝ)))) := by
            rw [div_mul_cancel₀ _ hL2i, hexp_c, mul_one]
        _ = _ := by ring
    unfold sliceMain KcSatheShift.Hstar
    rw [hmc, h1, h2]
    dsimp only [L, L2, s, b', P]
    ring
  have hsm_pos : 0 < sliceMain b h i x := sliceMain_pos hb heven hx16
  rw [hratio, show (u * Real.exp z) * sliceMain b h i x - sliceMain b h i x =
    (u * Real.exp z - 1) * sliceMain b h i x by ring, abs_mul, abs_of_pos hsm_pos]
  exact mul_le_mul_of_nonneg_right hprod_err hsm_pos.le

lemma main_term_approx_band {b : ℤ} (hb : b ≠ 0) (heven : Even b) {θ : ℝ}
    (hθ : 0 < θ) (hθ12 : θ ≤ 1 / 2) :
    ∃ η_b : ℝ, 0 < η_b ∧ η_b ≤ 1 / 8 ∧
    ∀ η₀ : ℝ, 0 < η₀ → η₀ ≤ η_b →
      ∃ x₀ : ℕ, 16 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x →
        ∀ h i : ℕ, |(i : ℝ) - (KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))| ≤
          2 * η₀ * Real.log (Real.log (x : ℝ)) →
          |KcSatheShift.Afun false (bShift b) ((i : ℝ) / KcSatheShift.mb (bShift b) x) *
              (KcSatheShift.Hstar (bShift b) x i / (KcSatheShift.Pb b : ℝ) ^ h) -
            sliceMain b h i x| ≤ θ * sliceMain b h i x := by
  set P := KcSatheShift.Pb b
  set b' := bShift b
  have hb' : b' ≠ 0 := bShift_ne_zero hb
  have hP3 : 3 ≤ P := by have := Pb_gt_two hb heven; omega
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  set R : ℝ := MainPeak.R_of b
  have hR : 0 < R := MainPeak.R_of_pos b
  have hRC : KcSatheShift.RCond false b' R := MainPeak.RCond_mul_Pb hb heven
  obtain ⟨K1, hK1, hE'⟩ := KcSatheShift.blkEuler_proof R hR
  have hK1pos : 0 < K1 := by linarith
  have hEul := hE' false b' hb' hRC
  set s : ℝ := KcSatheShift.sb b'
  have hs0 : 0 ≤ s := KcSatheShift.sb_nonneg b'
  set τ : ℝ := θ / 4
  have hτ0 : 0 < τ := by positivity
  set η_b : ℝ := min (1 / 8) (min (τ / (8 * K1 ^ 2)) (τ / (8 * (s + 1))))
  refine ⟨η_b, lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_⟩
  intro η₀ hη₀ hη_le
  set L2_min : ℝ := max (max 4 (2 * s + 1))
    (max (4 * K1 ^ 2 * (P : ℝ) * s / τ + 1) (16 * (P : ℝ) * s ^ 2 / τ + 1))
  obtain ⟨x1, hx1⟩ := KcSatheShift.ev_log2_ge L2_min
  obtain ⟨x2, hx2⟩ := KcSatheShift.sb_small b' ((KcSatheShift.Qr R - R) / KcSatheShift.Qr R) (by
    have := KcSatheShift.R_lt_Qr R; exact div_pos (by linarith) (by linarith))
  refine ⟨max (max x1 x2) 16, le_max_right _ _, fun x hx h i hi_box => ?_⟩
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hL2_big : L2_min ≤ Real.log (Real.log (x : ℝ)) := hx1 x hx1'
  obtain ⟨_, hsb_qr⟩ := hx2 x hx2'
  set L : ℝ := Real.log (x : ℝ)
  set L2 : ℝ := Real.log L
  have hL2_4 : 4 ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL2_big
  have hL2_2s : 2 * s + 1 ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL2_big
  have hL2_A : 4 * K1 ^ 2 * (P : ℝ) * s / τ + 1 ≤ L2 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_big
  have hL2_E : 16 * (P : ℝ) * s ^ 2 / τ + 1 ≤ L2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2_big
  have hL2pos : 0 < L2 := by linarith
  have hη18 : η₀ ≤ 1 / 8 := hη_le.trans (min_le_left _ _)
  have hi_hi : (i : ℝ) ≤ R * L2 := by
    have h1 := (abs_le.mp hi_box).2
    have hR_eq : R = (P : ℝ) + 1 / 2 := rfl
    rw [hR_eq]; nlinarith
  have hi_le_2P : (i : ℝ) ≤ 2 * (P : ℝ) * L2 := by
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
    have hR_eq : R = (P : ℝ) + 1 / 2 := rfl
    rw [hR_eq] at hi_hi; nlinarith
  set m : ℝ := KcSatheShift.mb b' x
  have hm_eq : m = L2 - s := rfl
  have hm_ge : L2 / 2 ≤ m := by rw [hm_eq]; linarith
  have hm_pos : 0 < m := by linarith
  have hαR : (i : ℝ) / m ≤ KcSatheShift.Rq false R :=
    (KcSatheShift.alpha_le_Rq b' R hR false (by linarith) hsb_qr hi_hi).2
  have hPR : (P : ℝ) ≤ KcSatheShift.Rq false R := by
    have h1 : (P : ℝ) ≤ R := by dsimp only [R]; unfold MainPeak.R_of; linarith
    exact h1.trans ((KcSatheShift.R_lt_Qr R).le.trans (KcSatheShift.Qr_le_Rq false R))
  obtain ⟨_, hAP_lo, _⟩ := hEul.1 (P : ℝ) hPpos.le hPR
  have hAP_pos : 0 < KcSatheShift.Afun false b' (P : ℝ) := lt_of_lt_of_le (by positivity) hAP_lo
  set α : ℝ := (i : ℝ) / m
  have hα_diff : |α - (P : ℝ)| ≤ 4 * η₀ + 2 * (P : ℝ) * s / L2 := by
    have heq : α - (P : ℝ) = (((i : ℝ) - (P : ℝ) * L2) + (P : ℝ) * s) / m := by
      dsimp only [α]; field_simp [hm_pos.ne']; rw [hm_eq]; ring
    rw [heq, abs_div, abs_of_pos hm_pos]
    have hnum : |((i : ℝ) - (P : ℝ) * L2) + (P : ℝ) * s| ≤ 2 * η₀ * L2 + (P : ℝ) * s := by
      calc |((i : ℝ) - (P : ℝ) * L2) + (P : ℝ) * s|
          ≤ |(i : ℝ) - (P : ℝ) * L2| + |(P : ℝ) * s| := abs_add_le _ _
        _ ≤ 2 * η₀ * L2 + (P : ℝ) * s := by rw [abs_of_nonneg (mul_nonneg hPpos.le hs0)]; linarith
    calc |((i : ℝ) - (P : ℝ) * L2) + (P : ℝ) * s| / m
        ≤ (2 * η₀ * L2 + (P : ℝ) * s) / (L2 / 2) := div_le_div₀ (by positivity) hnum (by positivity) hm_ge
      _ = 4 * η₀ + 2 * (P : ℝ) * s / L2 := by field_simp [hL2pos.ne']; ring
  set u : ℝ := KcSatheShift.Afun false b' α / KcSatheShift.Afun false b' (P : ℝ)
  have hu_err : |u - 1| ≤ τ := by
    have heq : u - 1 = (KcSatheShift.Afun false b' α - KcSatheShift.Afun false b' (P : ℝ)) /
        KcSatheShift.Afun false b' (P : ℝ) := by dsimp only [u]; field_simp [hAP_pos.ne']
    rw [heq, abs_div, abs_of_pos hAP_pos]
    have hLip := hEul.2 α (P : ℝ) (div_nonneg (Nat.cast_nonneg i) hm_pos.le) hαR hPpos.le hPR
    have hdiv : |KcSatheShift.Afun false b' α - KcSatheShift.Afun false b' (P : ℝ)| /
        KcSatheShift.Afun false b' (P : ℝ) ≤ K1 ^ 2 * |α - (P : ℝ)| := by
      calc |KcSatheShift.Afun false b' α - KcSatheShift.Afun false b' (P : ℝ)| /
              KcSatheShift.Afun false b' (P : ℝ)
          ≤ (K1 * |α - (P : ℝ)|) / (1 / K1) := div_le_div₀ (by positivity) hLip (by positivity) hAP_lo
        _ = K1 ^ 2 * |α - (P : ℝ)| := by field_simp [hK1pos.ne']
    have h1 : K1 ^ 2 * (4 * η₀) ≤ τ / 2 := by
      have hηA : η₀ ≤ τ / (8 * K1 ^ 2) := hη_le.trans (le_trans (min_le_right _ _) (min_le_left _ _))
      have := (le_div_iff₀ (show 0 < 8 * K1 ^ 2 by positivity)).mp hηA; linarith
    have h2 : K1 ^ 2 * (2 * (P : ℝ) * s / L2) ≤ τ / 2 := by
      have hA : 4 * K1 ^ 2 * (P : ℝ) * s / τ ≤ L2 := by linarith
      have := (div_le_iff₀ hτ0).mp hA
      rw [← mul_div_assoc, div_le_iff₀ hL2pos]; linarith
    have h3 := mul_le_mul_of_nonneg_left hα_diff (sq_nonneg K1)
    linarith
  set t : ℝ := s / L2
  have ht12 : t ≤ 1 / 2 := by dsimp only [t]; rw [div_le_iff₀ hL2pos]; linarith
  have h1mt_eq : (L2 - s) / L2 = 1 - t := by dsimp only [t]; field_simp [hL2pos.ne']
  have h1mt_pos : 0 < 1 - t := by linarith
  set z : ℝ := (i : ℝ) * Real.log (1 - t) + s * (P : ℝ)
  have hz_abs : |z| ≤ τ / 2 := by
    have hrew : z = (i : ℝ) * (Real.log (1 - t) + t) - ((i : ℝ) - (P : ℝ) * L2) * t := by
      dsimp only [z, t]; field_simp [hL2pos.ne']; ring
    rw [hrew]
    have hlog := abs_log_one_sub_add_le ht12
    have h1 : |(i : ℝ) * (Real.log (1 - t) + t)| ≤ 4 * (P : ℝ) * s ^ 2 / L2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
      have ha : (i : ℝ) * |Real.log (1 - t) + t| ≤ (2 * (P : ℝ) * L2) * (2 * t ^ 2) :=
        mul_le_mul hi_le_2P hlog (abs_nonneg _) (by positivity)
      have hb' : (2 * (P : ℝ) * L2) * (2 * t ^ 2) = 4 * (P : ℝ) * s ^ 2 / L2 := by
        dsimp only [t]; field_simp [hL2pos.ne']; ring
      linarith
    have h2 : |((i : ℝ) - (P : ℝ) * L2) * t| ≤ 2 * s * η₀ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hs0 hL2pos.le)]
      have ha : |(i : ℝ) - (P : ℝ) * L2| * t ≤ (2 * η₀ * L2) * (s / L2) :=
        mul_le_mul_of_nonneg_right hi_box (div_nonneg hs0 hL2pos.le)
      have hb' : (2 * η₀ * L2) * (s / L2) = 2 * s * η₀ := by field_simp [hL2pos.ne']
      linarith
    have hE1 : 4 * (P : ℝ) * s ^ 2 / L2 ≤ τ / 4 := by
      have := (div_le_iff₀ hτ0).mp (show 16 * (P : ℝ) * s ^ 2 / τ ≤ L2 by linarith)
      rw [div_le_iff₀ hL2pos]; linarith
    have hE2 : 2 * s * η₀ ≤ τ / 4 := by
      have hηE : η₀ ≤ τ / (8 * (s + 1)) := hη_le.trans (le_trans (min_le_right _ _) (min_le_right _ _))
      have := (le_div_iff₀ (show 0 < 8 * (s + 1) by positivity)).mp hηE
      nlinarith
    exact (abs_sub _ _).trans (by linarith)
  exact main_term_approx_band_finish hb heven hθ12 rfl hτ0 hx16 hL2pos h1mt_pos hAP_pos rfl rfl hu_err hz_abs

end

end KcBeyondPb
