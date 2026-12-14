import Conjectures.Erdos.EllipticArtinLaguerreCohnElkiesM6Cert.LaguerreM6Part1
import Conjectures.Erdos.EllipticArtinLaguerreCohnElkiesM6Cert.LaguerreM6Part3Poisson
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace LaguerreM6Part3Bound

open MeasureTheory Set Filter Topology Real
open LaguerreM6Part3Poisson

-- Section 1: Numerical constants and 5-squaring exponential upper bound

private lemma b_gt_lo : (1200936955 : ℝ) / 1000000000 < b := by
  by_contra hle
  push Not at hle
  have h6 : b ^ 6 ≤ ((1200936955 : ℝ) / 1000000000) ^ 6 := pow_le_pow_left₀ b_pos.le hle 6
  rw [b_pow_six] at h6
  norm_num at h6

private lemma b_lt_hi : b < (1200936956 : ℝ) / 1000000000 := by
  by_contra hle
  push Not at hle
  have h6 : ((1200936956 : ℝ) / 1000000000) ^ 6 ≤ b ^ 6 :=
    pow_le_pow_left₀ (by norm_num) hle 6
  rw [b_pow_six] at h6
  norm_num at h6

private lemma pi_gt_lo : (3141592653 : ℝ) / 1000000000 < Real.pi := by
  linarith [Real.pi_gt_d20]

private lemma pi_lt_hi : Real.pi < (3141592654 : ℝ) / 1000000000 := by
  linarith [Real.pi_lt_d20]

private lemma taylor10_le_exp {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
    u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 10
  have hsum : (∑ i ∈ Finset.range 10, u ^ i / (Nat.factorial i : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
      u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  linarith

private lemma exp_neg_le_pow32 {c s0 s1 s2 s3 s4 s5 e : ℝ}
    (hc : 0 ≤ c) (hs0_nn : 0 ≤ s0) (hs1_nn : 0 ≤ s1) (hs2_nn : 0 ≤ s2)
    (hs3_nn : 0 ≤ s3) (hs4_nn : 0 ≤ s4) (_hs5_nn : 0 ≤ s5) (he_pos : 0 < e)
    (h0 : s0 ≤ 1 + (c / 32) + (c / 32) ^ 2 / 2 + (c / 32) ^ 3 / 6 + (c / 32) ^ 4 / 24 +
      (c / 32) ^ 5 / 120 + (c / 32) ^ 6 / 720 + (c / 32) ^ 7 / 5040 +
      (c / 32) ^ 8 / 40320 + (c / 32) ^ 9 / 362880)
    (h1 : s1 ≤ s0 ^ 2) (h2 : s2 ≤ s1 ^ 2) (h3 : s3 ≤ s2 ^ 2)
    (h4 : s4 ≤ s3 ^ 2) (h5 : s5 ≤ s4 ^ 2) (h6 : 1 ≤ e * s5) :
    Real.exp (-c) ≤ e := by
  have hu : 0 ≤ c / 32 := by linarith
  have he0 : s0 ≤ Real.exp (c / 32) := le_trans h0 (taylor10_le_exp hu)
  have he1 : s1 ≤ Real.exp (c / 16) := by
    calc s1 ≤ s0 ^ 2 := h1
      _ ≤ (Real.exp (c / 32)) ^ 2 := pow_le_pow_left₀ hs0_nn he0 2
      _ = Real.exp (c / 16) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have he2 : s2 ≤ Real.exp (c / 8) := by
    calc s2 ≤ s1 ^ 2 := h2
      _ ≤ (Real.exp (c / 16)) ^ 2 := pow_le_pow_left₀ hs1_nn he1 2
      _ = Real.exp (c / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have he3 : s3 ≤ Real.exp (c / 4) := by
    calc s3 ≤ s2 ^ 2 := h3
      _ ≤ (Real.exp (c / 8)) ^ 2 := pow_le_pow_left₀ hs2_nn he2 2
      _ = Real.exp (c / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have he4 : s4 ≤ Real.exp (c / 2) := by
    calc s4 ≤ s3 ^ 2 := h4
      _ ≤ (Real.exp (c / 4)) ^ 2 := pow_le_pow_left₀ hs3_nn he3 2
      _ = Real.exp (c / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have he5 : s5 ≤ Real.exp c := by
    calc s5 ≤ s4 ^ 2 := h5
      _ ≤ (Real.exp (c / 2)) ^ 2 := pow_le_pow_left₀ hs4_nn he4 2
      _ = Real.exp c := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod : 1 ≤ e * Real.exp c := le_trans h6 (mul_le_mul_of_nonneg_left he5 he_pos.le)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos c)]
  linarith


-- Section 2: Monotonicity and per-shell bounds

private lemma primalFn_anti {c0 c : ℝ} (hc0 : 0 < c0) (hle : c0 ≤ c) :
    Real.exp (-c) * (c ^ 3 + 3 * c ^ 2 + 6 * c + 6) / c ^ 4 ≤
    Real.exp (-c0) * (c0 ^ 3 + 3 * c0 ^ 2 + 6 * c0 + 6) / c0 ^ 4 := by
  have hc : 0 < c := lt_of_lt_of_le hc0 hle
  have hexp : Real.exp (-c) ≤ Real.exp (-c0) := Real.exp_le_exp.mpr (by linarith)
  have hrewrite : ∀ x : ℝ, x ≠ 0 →
      (x ^ 3 + 3 * x ^ 2 + 6 * x + 6) / x ^ 4 =
      x⁻¹ + 3 * (x ^ 2)⁻¹ + 6 * (x ^ 3)⁻¹ + 6 * (x ^ 4)⁻¹ := fun x hx => by
    field_simp [hx]
  have hpoly : (c ^ 3 + 3 * c ^ 2 + 6 * c + 6) / c ^ 4 ≤
      (c0 ^ 3 + 3 * c0 ^ 2 + 6 * c0 + 6) / c0 ^ 4 := by
    rw [hrewrite c hc.ne', hrewrite c0 hc0.ne']
    have h1 : c⁻¹ ≤ c0⁻¹ := inv_anti₀ hc0 hle
    have h2 : (c ^ 2)⁻¹ ≤ (c0 ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hc0 2) (pow_le_pow_left₀ hc0.le hle 2)
    have h3 : (c ^ 3)⁻¹ ≤ (c0 ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hc0 3) (pow_le_pow_left₀ hc0.le hle 3)
    have h4 : (c ^ 4)⁻¹ ≤ (c0 ^ 4)⁻¹ :=
      inv_anti₀ (pow_pos hc0 4) (pow_le_pow_left₀ hc0.le hle 4)
    linarith
  have hpoly_nn : 0 ≤ (c ^ 3 + 3 * c ^ 2 + 6 * c + 6) / c ^ 4 := by positivity
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul hexp hpoly hpoly_nn (Real.exp_pos _).le

private lemma dualFn_le {c0 c : ℝ} (hc0 : 0 < c0) (hle : c0 ≤ c) :
    Real.exp (-c) * (∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (c + t)) ≤
    Real.exp (-c0) * ((1 - 2 * LaguerreM6Part1.R 2 c0) / c0) := by
  have hc : 0 < c := lt_of_lt_of_le hc0 hle
  have hexp : Real.exp (-c) ≤ Real.exp (-c0) := Real.exp_le_exp.mpr (by linarith)
  have hint_c : IntegrableOn (fun t : ℝ => t * Real.exp (-t) / (c + t)) (Ioi 0) volume := by
    simpa using LaguerreM6Part1.integrableOn_pow_exp_div hc 1
  have hint_c0 : IntegrableOn (fun t : ℝ => t * Real.exp (-t) / (c0 + t)) (Ioi 0) volume := by
    simpa using LaguerreM6Part1.integrableOn_pow_exp_div hc0 1
  have hint_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (c + t) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hct : 0 < c + t := by linarith
    positivity
  have hint_mono : (∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (c + t)) ≤
      ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (c0 + t) := by
    apply setIntegral_mono_on hint_c hint_c0 measurableSet_Ioi
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hnum : 0 ≤ t * Real.exp (-t) := by positivity
    exact div_le_div_of_nonneg_left hnum (by linarith) (by linarith)
  have hquad := le_trans hint_mono (LaguerreM6Part1.quadrature_upper_a1 hc0)
  exact mul_le_mul hexp hquad hint_nn (Real.exp_pos _).le

private lemma dualTerm_le_exp (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) :
    dualTerm m ≤ Real.exp (-Real.pi * b * ((qDual2 m.val : ℝ) / 6)) := by
  unfold dualTerm
  dsimp only
  have hq : (0 : ℝ) < (qDual2 m.val : ℝ) := by exact_mod_cast qDual2_pos m.property.2
  have hc : 0 < Real.pi * b * ((qDual2 m.val : ℝ) / 6) :=
    mul_pos (mul_pos Real.pi_pos b_pos) (by positivity)
  have hI_le : ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) /
      (Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t) ≤ 1 := by
    have hint1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t) /
        (Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t)) (Ioi 0) volume := by
      simpa using LaguerreM6Part1.integrableOn_pow_exp_div hc 1
    have hint0 : IntegrableOn (fun t : ℝ => t ^ 0 * Real.exp (-t)) (Ioi 0) volume :=
      LaguerreM6Part1.integrableOn_pow_mul_exp_neg 0
    calc ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) /
            (Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t)
        ≤ ∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-t) := by
          apply setIntegral_mono_on hint1 hint0 measurableSet_Ioi
          intro t ht
          have ht0 : 0 ≤ t := le_of_lt ht
          have hct : 0 < Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t := by linarith
          rw [pow_zero, one_mul, div_le_iff₀ hct]
          nlinarith [Real.exp_pos (-t)]
      _ = 1 := by rw [LaguerreM6Part1.integral_pow_mul_exp_neg 0]; norm_num [Nat.factorial]
  have hexp_eq : Real.exp (-(Real.pi * b * ((qDual2 m.val : ℝ) / 6))) =
      Real.exp (-Real.pi * b * ((qDual2 m.val : ℝ) / 6)) := by congr 1; ring
  rw [hexp_eq]
  calc Real.exp (-Real.pi * b * ((qDual2 m.val : ℝ) / 6)) *
        ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (Real.pi * b * ((qDual2 m.val : ℝ) / 6) + t)
      ≤ Real.exp (-Real.pi * b * ((qDual2 m.val : ℝ) / 6)) * 1 :=
        mul_le_mul_of_nonneg_left hI_le (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * b * ((qDual2 m.val : ℝ) / 6)) := mul_one _

private lemma exp_primal_2 : Real.exp (-((52319027 : ℝ) / 10000000)) ≤ (534334883453 : ℝ) / 100000000000000 := by
  refine exp_neg_le_pow32 (c := (52319027 : ℝ) / 10000000)
    (s0 := (14720272180947 : ℝ) / 12500000000000) (s1 := (138679304371943 : ℝ) / 100000000000000) (s2 := (9615974730543 : ℝ) / 5000000000000)
    (s3 := (184933940036883 : ℝ) / 50000000000000) (s4 := (1368022487102617 : ℝ) / 100000000000000) (s5 := (9357427626092149 : ℝ) / 50000000000000)
    (e := (534334883453 : ℝ) / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_primal_4 : Real.exp (-((52319027 : ℝ) / 5000000)) ≤ (2855137677 : ℝ) / 100000000000000 := by
  refine exp_neg_le_pow32 (c := (52319027 : ℝ) / 5000000)
    (s0 := (138679304371549 : ℝ) / 100000000000000) (s1 := (192319494609767 : ℝ) / 100000000000000) (s2 := (369867880069561 : ℝ) / 100000000000000)
    (s3 := (1368022487071511 : ℝ) / 100000000000000) (s4 := (2339356906416653 : ℝ) / 12500000000000) (s5 := (875614517695886877 : ℝ) / 25000000000000)
    (e := (2855137677 : ℝ) / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_primal_6 : Real.exp (-((156957081 : ℝ) / 10000000)) ≤ (15255997 : ℝ) / 100000000000000 := by
  refine exp_neg_le_pow32 (c := (156957081 : ℝ) / 10000000)
    (s0 := (81655884237157 : ℝ) / 50000000000000) (s1 := (266707337222079 : ℝ) / 100000000000000) (s2 := (711328037280917 : ℝ) / 100000000000000)
    (s3 := (316242235388701 : ℝ) / 6250000000000) (s4 := (128011713847862491 : ℝ) / 50000000000000) (s5 := (655479955290681 : ℝ) / 100000000)
    (e := (15255997 : ℝ) / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_primal_8 : Real.exp (-((52319027 : ℝ) / 2500000)) ≤ (815181173 : ℝ) / 1000000000000000000 := by
  refine exp_neg_le_pow32 (c := (52319027 : ℝ) / 2500000)
    (s0 := (96159747095839 : ℝ) / 50000000000000) (s1 := (92466969615357 : ℝ) / 25000000000000) (s2 := (171002809396947 : ℝ) / 12500000000000)
    (s3 := (9357427462927547 : ℝ) / 50000000000000) (s4 := (3502457948958026759 : ℝ) / 100000000000000) (s5 := (4906884673687707 : ℝ) / 4000000)
    (e := (815181173 : ℝ) / 1000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_primal_10 : Real.exp (-((52319027 : ℝ) / 2000000)) ≤ (21779 : ℝ) / 5000000000000000 := by
  refine exp_neg_le_pow32 (c := (52319027 : ℝ) / 2000000)
    (s0 := (113239810272007 : ℝ) / 50000000000000) (s1 := (102586037043521 : ℝ) / 20000000000000) (s2 := (526194749814733 : ℝ) / 20000000000000)
    (s3 := (69220228683147363 : ℝ) / 100000000000000) (s4 := (11978600147368042289 : ℝ) / 25000000000000) (s5 := (2295789783848410951 : ℝ) / 10000000)
    (e := (21779 : ℝ) / 5000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_primal_12 : Real.exp (-((156957081 : ℝ) / 5000000)) ≤ (931 : ℝ) / 40000000000000000 := by
  refine exp_neg_le_pow32 (c := (156957081 : ℝ) / 5000000)
    (s0 := (133353656173801 : ℝ) / 50000000000000) (s1 := (711327904596813 : ℝ) / 100000000000000) (s2 := (2529936939290463 : ℝ) / 50000000000000)
    (s3 := (128011618335727917 : ℝ) / 50000000000000) (s4 := (655478977157282873543 : ℝ) / 100000000000000) (s5 := (4296526894951577 : ℝ) / 100)
    (e := (931 : ℝ) / 40000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_primal_14 : Real.exp (-((366233189 : ℝ) / 10000000)) ≤ (1 : ℝ) / 8000000000000000 := by
  refine exp_neg_le_pow32 (c := (366233189 : ℝ) / 10000000)
    (s0 := (39260031169829 : ℝ) / 12500000000000) (s1 := (246616007592951 : ℝ) / 25000000000000) (s2 := (4865556416086917 : ℝ) / 50000000000000)
    (s3 := (946945569524982567 : ℝ) / 100000000000000) (s4 := (8967059116429935925213 : ℝ) / 100000000000000) (s5 := (804081491975492231 : ℝ) / 100)
    (e := (1 : ℝ) / 8000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_primal_16 : Real.exp (-((52319027 : ℝ) / 1250000)) ≤ (1 : ℝ) / 1000000000000000000 := by
  refine exp_neg_le_pow32 (c := (52319027 : ℝ) / 1250000)
    (s0 := (73973484474867 : ℝ) / 20000000000000) (s1 := (1368019101338347 : ℝ) / 100000000000000) (s2 := (3742952523253157 : ℝ) / 20000000000000)
    (s3 := (1751211698915896849 : ℝ) / 50000000000000) (s4 := (24533939315359214056793 : ℝ) / 20000000000000) (s5 := (150478544582432135241 : ℝ) / 100)
    (e := (1 : ℝ) / 1000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_8 : Real.exp (-((50304729 : ℝ) / 10000000)) ≤ (653571909807 : ℝ) / 100000000000000 := by
  refine exp_neg_le_pow32 (c := (50304729 : ℝ) / 10000000)
    (s0 := (117023230235759 : ℝ) / 100000000000000) (s1 := (68472182074057 : ℝ) / 50000000000000) (s2 := (11721099294957 : ℝ) / 6250000000000)
    (s3 := (175851735913269 : ℝ) / 50000000000000) (s4 := (309238330237101 : ℝ) / 25000000000000) (s5 := (15300535182052853 : ℝ) / 100000000000000)
    (e := (653571909807 : ℝ) / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_12 : Real.exp (-((37728547 : ℝ) / 5000000)) ≤ (52837230481 : ℝ) / 100000000000000 := by
  refine exp_neg_le_pow32 (c := (37728547 : ℝ) / 5000000)
    (s0 := (25318508570033 : ℝ) / 20000000000000) (s1 := (40064179763177 : ℝ) / 25000000000000) (s2 := (51364432003077 : ℝ) / 20000000000000)
    (s3 := (8244702734371 : ℝ) / 1250000000000) (s4 := (4350407883401257 : ℝ) / 100000000000000) (s5 := (189260487519598049 : ℝ) / 100000000000000)
    (e := (52837230481 : ℝ) / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_20 : Real.exp (-((125761823 : ℝ) / 10000000)) ≤ (345329297 : ℝ) / 100000000000000 := by
  refine exp_neg_le_pow32 (c := (125761823 : ℝ) / 10000000)
    (s0 := (148142682878357 : ℝ) / 100000000000000) (s1 := (109731272451987 : ℝ) / 50000000000000) (s2 := (60204760769661 : ℝ) / 12500000000000)
    (s3 := (2319752460372551 : ℝ) / 100000000000000) (s4 := (53812514774045037 : ℝ) / 100000000000000) (s5 := (5791573492613630759 : ℝ) / 20000000000000)
    (e := (345329297 : ℝ) / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_24 : Real.exp (-((37728547 : ℝ) / 2500000)) ≤ (2791773 : ℝ) / 10000000000000 := by
  refine exp_neg_le_pow32 (c := (37728547 : ℝ) / 2500000)
    (s0 := (4006417975927 : ℝ) / 2500000000000) (s1 := (51364431993059 : ℝ) / 20000000000000) (s2 := (131915243698479 : ℝ) / 20000000000000)
    (s3 := (174016315200291 : ℝ) / 4000000000000) (s4 := (23657560903036741 : ℝ) / 12500000000000) (s5 := (358195320243771 : ℝ) / 100000000)
    (e := (2791773 : ℝ) / 10000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_32 : Real.exp (-((100609459 : ℝ) / 5000000)) ≤ (456156067 : ℝ) / 250000000000000000 := by
  refine exp_neg_le_pow32 (c := (100609459 : ℝ) / 5000000)
    (s0 := (187537589609029 : ℝ) / 100000000000000) (s1 := (70340695032729 : ℝ) / 20000000000000) (s2 := (618476672210923 : ℝ) / 50000000000000)
    (s3 := (15300535762763899 : ℝ) / 100000000000000) (s4 := (468212789255234097 : ℝ) / 20000000000000) (s5 := (13701451001385391 : ℝ) / 25000000)
    (e := (456156067 : ℝ) / 250000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_36 : Real.exp (-((113185641 : ℝ) / 5000000)) ≤ (147509571 : ℝ) / 1000000000000000000 := by
  refine exp_neg_le_pow32 (c := (113185641 : ℝ) / 5000000)
    (s0 := (202873054813187 : ℝ) / 100000000000000) (s1 := (411574763692343 : ℝ) / 100000000000000) (s2 := (1693937861084079 : ℝ) / 100000000000000)
    (s3 := (5738850954428209 : ℝ) / 20000000000000) (s4 := (8233602569285391343 : ℝ) / 100000000000000) (s5 := (27116884507577199 : ℝ) / 4000000)
    (e := (147509571 : ℝ) / 1000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_44 : Real.exp (-((69169003 : ℝ) / 2500000)) ≤ (482041 : ℝ) / 500000000000000000 := by
  refine exp_neg_le_pow32 (c := (69169003 : ℝ) / 2500000)
    (s0 := (118704298432611 : ℝ) / 50000000000000) (s1 := (281814209327567 : ℝ) / 50000000000000) (s2 := (317676994315687 : ℝ) / 10000000000000)
    (s3 := (10091867271744903 : ℝ) / 10000000000000) (s4 := (101845785030515911853 : ℝ) / 100000000000000) (s5 := (5186281964241 : ℝ) / 5)
    (e := (482041 : ℝ) / 500000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_48 : Real.exp (-((301828377 : ℝ) / 10000000)) ≤ (77941 : ℝ) / 1000000000000000000 := by
  refine exp_neg_le_pow32 (c := (301828377 : ℝ) / 10000000)
    (s0 := (256822144031501 : ℝ) / 100000000000000) (s1 := (65957613664937 : ℝ) / 10000000000000) (s2 := (1087601700093271 : ℝ) / 25000000000000)
    (s3 := (189260393287323743 : ℝ) / 100000000000000) (s4 := (358194964672724581193 : ℝ) / 100000000000000) (s5 := (320759081792236 : ℝ) / 25)
    (e := (77941 : ℝ) / 1000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_56 : Real.exp (-((176066553 : ℝ) / 5000000)) ≤ (51 : ℝ) / 100000000000000000 := by
  refine exp_neg_le_pow32 (c := (176066553 : ℝ) / 5000000)
    (s0 := (187838443067 : ℝ) / 62500000000) (s1 := (180650397152433 : ℝ) / 20000000000000) (s2 := (8158641497832943 : ℝ) / 100000000000000)
    (s3 := (166408577725404419 : ℝ) / 25000000000000) (s4 := (443069035849471420109 : ℝ) / 10000000000000) (s5 := (19631017052858019 : ℝ) / 10)
    (e := (51 : ℝ) / 100000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_60 : Real.exp (-((377285471 : ℝ) / 10000000)) ≤ (21 : ℝ) / 500000000000000000 := by
  refine exp_neg_le_pow32 (c := (377285471 : ℝ) / 10000000)
    (s0 := (325117543962629 : ℝ) / 100000000000000) (s1 := (26425354348073 : ℝ) / 2500000000000) (s2 := (11172789638739529 : ℝ) / 100000000000000)
    (s3 := (1248312283115253749 : ℝ) / 100000000000000) (s4 := (7791417780882087150451 : ℝ) / 50000000000000) (s5 := (607061910362455474 : ℝ) / 25)
    (e := (21 : ℝ) / 500000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_68 : Real.exp (-((2137951 : ℝ) / 50000)) ≤ (1 : ℝ) / 1000000000000000000 := by
  refine exp_neg_le_pow32 (c := (2137951 : ℝ) / 50000)
    (s0 := (190231335470881 : ℝ) / 50000000000000) (s1 := (723759219900697 : ℝ) / 50000000000000) (s2 := (20953096335650619 : ℝ) / 100000000000000)
    (s3 := (4390322460510553973 : ℝ) / 100000000000000) (s4 := (192749313072634447496689 : ℝ) / 100000000000000) (s5 := (74304595379944897431 : ℝ) / 20)
    (e := (1 : ℝ) / 1000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_dual_72 : Real.exp (-((90548513 : ℝ) / 2000000)) ≤ (1 : ℝ) / 1000000000000000000 := by
  refine exp_neg_le_pow32 (c := (90548513 : ℝ) / 2000000)
    (s0 := (411573754137239 : ℝ) / 100000000000000) (s1 := (423482387736551 : ℝ) / 25000000000000) (s2 := (28693973235688083 : ℝ) / 100000000000000)
    (s3 := (1646688200100768071 : ℝ) / 20000000000000) (s4 := (677895507087776796728769 : ℝ) / 100000000000000) (s5 := (2297711592648970206251 : ℝ) / 50)
    (e := (1 : ℝ) / 1000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_tail_35 : Real.exp (-((35 : ℝ))) ≤ (631 : ℝ) / 1000000000000000000 := by
  refine exp_neg_le_pow32 (c := (35 : ℝ))
    (s0 := (18659048689857 : ℝ) / 6250000000000) (s1 := (445644925453381 : ℝ) / 50000000000000) (s2 := (397198799164699 : ℝ) / 5000000000000)
    (s3 := (157766886057878891 : ℝ) / 25000000000000) (s4 := (3982462453823958527961 : ℝ) / 100000000000000) (s5 := (3172001439223509 : ℝ) / 2)
    (e := (631 : ℝ) / 1000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
private lemma exp_tail_34 : Real.exp (-((34 : ℝ))) ≤ (857 : ℝ) / 500000000000000000 := by
  refine exp_neg_le_pow32 (c := (34 : ℝ))
    (s0 := (289359538539037 : ℝ) / 100000000000000) (s1 := (209322356358811 : ℝ) / 25000000000000) (s2 := (701053581945681 : ℝ) / 10000000000000)
    (s3 := (15358628898714677 : ℝ) / 3125000000000) (s4 := (603871953019990046859 : ℝ) / 25000000000000) (s5 := (5834581370306833 : ℝ) / 10)
    (e := (857 : ℝ) / 500000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private noncomputable def primalShellUB (s : ℕ) : ℝ :=
  match s with
  | 12 => (23419673507 : ℝ) / 12500000000000
  | 24 => (367468971 : ℝ) / 100000000000000
  | 36 => (1182947 : ℝ) / 100000000000000
  | 48 => (451 : ℝ) / 10000000000000
  | 60 => (19 : ℝ) / 100000000000000
  | 72 => (1 : ℝ) / 100000000000000
  | 84 => (1 : ℝ) / 100000000000000
  | 96 => (1 : ℝ) / 100000000000000
  | _ => 0

private noncomputable def dualShellUB (s : ℕ) : ℝ :=
  match s with
  | 8 => (12026196909 : ℝ) / 12500000000000
  | 12 => (2820965383 : ℝ) / 50000000000000
  | 20 => (4778637 : ℝ) / 20000000000000
  | 24 => (1643667 : ℝ) / 100000000000000
  | 32 => (207 : ℝ) / 2500000000000
  | 36 => (601 : ℝ) / 100000000000000
  | 44 => (1 : ℝ) / 25000000000000
  | 48 => (1 : ℝ) / 100000000000000
  | 56 => (1 : ℝ) / 100000000000000
  | 60 => (1 : ℝ) / 100000000000000
  | 68 => (1 : ℝ) / 100000000000000
  | 72 => (1 : ℝ) / 100000000000000
  | _ => 0


private lemma primal_shell_helper {qN : ℤ} {c0 e_ub t_ub : ℝ}
    (v : {v : Fin 6 → ℤ // v ≠ 0}) (hq : q v.val = qN)
    (hc0_pos : 0 < c0) (hc0 : c0 ≤ Real.pi * b⁻¹ * (qN : ℝ))
    (hexp : Real.exp (-c0) ≤ e_ub)
    (hfin : e_ub * (c0 ^ 3 + 3 * c0 ^ 2 + 6 * c0 + 6) / c0 ^ 4 ≤ t_ub) :
    primalTerm v ≤ t_ub := by
  unfold primalTerm; dsimp only
  rw [hq]
  have h1 := primalFn_anti hc0_pos hc0
  have hpoly_nn : (0 : ℝ) ≤ (c0 ^ 3 + 3 * c0 ^ 2 + 6 * c0 + 6) / c0 ^ 4 := by positivity
  have h3 : Real.exp (-c0) * (c0 ^ 3 + 3 * c0 ^ 2 + 6 * c0 + 6) / c0 ^ 4 ≤
      e_ub * (c0 ^ 3 + 3 * c0 ^ 2 + 6 * c0 + 6) / c0 ^ 4 := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hexp hpoly_nn
  linarith

private lemma dual_shell_helper {q2N : ℤ} {c0 e_ub t_ub : ℝ}
    (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = q2N)
    (hc0_pos : 0 < c0) (hc0 : c0 ≤ Real.pi * b * ((q2N : ℝ) / 6))
    (hexp : Real.exp (-c0) ≤ e_ub)
    (hq_nn : 0 ≤ (1 - 2 * LaguerreM6Part1.R 2 c0) / c0)
    (hfin : e_ub * ((1 - 2 * LaguerreM6Part1.R 2 c0) / c0) ≤ t_ub) :
    dualTerm m ≤ t_ub := by
  unfold dualTerm; dsimp only
  rw [hq]
  have h1 := dualFn_le hc0_pos hc0
  have h3 := mul_le_mul_of_nonneg_right hexp hq_nn
  linarith

private lemma primal_shell_bound_2 (v : {v : Fin 6 → ℤ // v ≠ 0}) (hq : q v.val = 2) :
    primalTerm v ≤ (23419673507 : ℝ) / 12500000000000 := by
  refine primal_shell_helper v hq (by norm_num) ?_ exp_primal_2 (by norm_num)
  have hb_inv : ((1200936956 : ℝ) / 1000000000)⁻¹ < b⁻¹ := inv_strictAnti₀ b_pos b_lt_hi
  have hpi := pi_gt_lo
  push_cast; nlinarith

private lemma primal_shell_bound_4 (v : {v : Fin 6 → ℤ // v ≠ 0}) (hq : q v.val = 4) :
    primalTerm v ≤ (367468971 : ℝ) / 100000000000000 := by
  refine primal_shell_helper v hq (by norm_num) ?_ exp_primal_4 (by norm_num)
  have hb_inv : ((1200936956 : ℝ) / 1000000000)⁻¹ < b⁻¹ := inv_strictAnti₀ b_pos b_lt_hi
  have hpi := pi_gt_lo
  push_cast; nlinarith

private lemma primal_shell_bound_6 (v : {v : Fin 6 → ℤ // v ≠ 0}) (hq : q v.val = 6) :
    primalTerm v ≤ (1182947 : ℝ) / 100000000000000 := by
  refine primal_shell_helper v hq (by norm_num) ?_ exp_primal_6 (by norm_num)
  have hb_inv : ((1200936956 : ℝ) / 1000000000)⁻¹ < b⁻¹ := inv_strictAnti₀ b_pos b_lt_hi
  have hpi := pi_gt_lo
  push_cast; nlinarith

private lemma primal_shell_bound_8 (v : {v : Fin 6 → ℤ // v ≠ 0}) (hq : q v.val = 8) :
    primalTerm v ≤ (451 : ℝ) / 10000000000000 := by
  refine primal_shell_helper v hq (by norm_num) ?_ exp_primal_8 (by norm_num)
  have hb_inv : ((1200936956 : ℝ) / 1000000000)⁻¹ < b⁻¹ := inv_strictAnti₀ b_pos b_lt_hi
  have hpi := pi_gt_lo
  push_cast; nlinarith

private lemma primal_shell_bound_10 (v : {v : Fin 6 → ℤ // v ≠ 0}) (hq : q v.val = 10) :
    primalTerm v ≤ (19 : ℝ) / 100000000000000 := by
  refine primal_shell_helper v hq (by norm_num) ?_ exp_primal_10 (by norm_num)
  have hb_inv : ((1200936956 : ℝ) / 1000000000)⁻¹ < b⁻¹ := inv_strictAnti₀ b_pos b_lt_hi
  have hpi := pi_gt_lo
  push_cast; nlinarith

private lemma primal_shell_bound_12 (v : {v : Fin 6 → ℤ // v ≠ 0}) (hq : q v.val = 12) :
    primalTerm v ≤ (1 : ℝ) / 100000000000000 := by
  refine primal_shell_helper v hq (by norm_num) ?_ exp_primal_12 (by norm_num)
  have hb_inv : ((1200936956 : ℝ) / 1000000000)⁻¹ < b⁻¹ := inv_strictAnti₀ b_pos b_lt_hi
  have hpi := pi_gt_lo
  push_cast; nlinarith

private lemma primal_shell_bound_14 (v : {v : Fin 6 → ℤ // v ≠ 0}) (hq : q v.val = 14) :
    primalTerm v ≤ (1 : ℝ) / 100000000000000 := by
  refine primal_shell_helper v hq (by norm_num) ?_ exp_primal_14 (by norm_num)
  have hb_inv : ((1200936956 : ℝ) / 1000000000)⁻¹ < b⁻¹ := inv_strictAnti₀ b_pos b_lt_hi
  have hpi := pi_gt_lo
  push_cast; nlinarith

private lemma primal_shell_bound_16 (v : {v : Fin 6 → ℤ // v ≠ 0}) (hq : q v.val = 16) :
    primalTerm v ≤ (1 : ℝ) / 100000000000000 := by
  refine primal_shell_helper v hq (by norm_num) ?_ exp_primal_16 (by norm_num)
  have hb_inv : ((1200936956 : ℝ) / 1000000000)⁻¹ < b⁻¹ := inv_strictAnti₀ b_pos b_lt_hi
  have hpi := pi_gt_lo
  push_cast; nlinarith


private lemma primalTerm_le_shell (v : {v : Fin 6 → ℤ // v ≠ 0}) (hq : q v.val ≤ 16) :
    primalTerm v ≤ primalShellUB (6 * q v.val).toNat := by
  have hpos := q_pos v.val v.property
  rcases q_even v.val with ⟨k, hk⟩
  have hcases : q v.val = 2 ∨ q v.val = 4 ∨ q v.val = 6 ∨ q v.val = 8 ∨
      q v.val = 10 ∨ q v.val = 12 ∨ q v.val = 14 ∨ q v.val = 16 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · rw [h]; exact primal_shell_bound_2 v h
  · rw [h]; exact primal_shell_bound_4 v h
  · rw [h]; exact primal_shell_bound_6 v h
  · rw [h]; exact primal_shell_bound_8 v h
  · rw [h]; exact primal_shell_bound_10 v h
  · rw [h]; exact primal_shell_bound_12 v h
  · rw [h]; exact primal_shell_bound_14 v h
  · rw [h]; exact primal_shell_bound_16 v h

private lemma dual_shell_bound_8 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 8) :
    dualTerm m ≤ (12026196909 : ℝ) / 12500000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_8 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_12 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 12) :
    dualTerm m ≤ (2820965383 : ℝ) / 50000000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_12 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_20 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 20) :
    dualTerm m ≤ (4778637 : ℝ) / 20000000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_20 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_24 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 24) :
    dualTerm m ≤ (1643667 : ℝ) / 100000000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_24 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_32 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 32) :
    dualTerm m ≤ (207 : ℝ) / 2500000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_32 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_36 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 36) :
    dualTerm m ≤ (601 : ℝ) / 100000000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_36 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_44 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 44) :
    dualTerm m ≤ (1 : ℝ) / 25000000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_44 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_48 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 48) :
    dualTerm m ≤ (1 : ℝ) / 100000000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_48 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_56 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 56) :
    dualTerm m ≤ (1 : ℝ) / 100000000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_56 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_60 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 60) :
    dualTerm m ≤ (1 : ℝ) / 100000000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_60 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_68 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 68) :
    dualTerm m ≤ (1 : ℝ) / 100000000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_68 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num

private lemma dual_shell_bound_72 (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val = 72) :
    dualTerm m ≤ (1 : ℝ) / 100000000000000 := by
  refine dual_shell_helper m hq (by norm_num) ?_ exp_dual_72 ?_ ?_
  · have hb := b_gt_lo; have hpi := pi_gt_lo; push_cast; nlinarith
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num
  · unfold LaguerreM6Part1.R; rw [LaguerreM6Part1.N_two_eq, LaguerreM6Part1.D_two_eq]; norm_num


private lemma qDual2_mod4 {m : Fin 6 → ℤ} (hm : inDual m) : 4 ∣ qDual2 m := by
  rcases hm with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, _⟩
  have hpair : ∀ x y k : ℤ, x + y = 2 * k → 4 ∣ (3 * x ^ 2 + y ^ 2) := fun x y k h => by
    have hx : x = 2 * k - y := by omega
    rw [hx]
    refine ⟨3 * k ^ 2 - 3 * k * y + y ^ 2, by ring⟩
  have htot : qDual2 m = (3 * m 0 ^ 2 + m 1 ^ 2) + (3 * m 4 ^ 2 + m 3 ^ 2) + (3 * m 5 ^ 2 + m 2 ^ 2) := by
    unfold qDual2; ring
  rw [htot]
  exact dvd_add (dvd_add (hpair _ _ _ ha) (hpair _ _ _ hb)) (hpair _ _ _ hc)

private lemma qDual2_mod3_ne_one {m : Fin 6 → ℤ} (hm : inDual m) : qDual2 m % 3 ≠ 1 := by
  rcases hm with ⟨_, _, _, ⟨u, hu⟩⟩
  have hsq : ∀ x : ℤ, (x ^ 2) % 3 = (x % 3) ^ 2 % 3 := fun x => by
    have h : 3 * (x / 3) + x % 3 = x := by omega
    have : x ^ 2 = 3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * (x % 3)) + (x % 3) ^ 2 := by
      linear_combination (x + 3 * (x / 3) + x % 3) * h.symm
    omega
  have h1 := hsq (m 1); have h2 := hsq (m 2); have h3 := hsq (m 3)
  have hr1 : m 1 % 3 = 0 ∨ m 1 % 3 = 1 ∨ m 1 % 3 = 2 := by omega
  have hr2 : m 2 % 3 = 0 ∨ m 2 % 3 = 1 ∨ m 2 % 3 = 2 := by omega
  have hr3 : m 3 % 3 = 0 ∨ m 3 % 3 = 1 ∨ m 3 % 3 = 2 := by omega
  unfold qDual2
  rcases hr1 with h1' | h1' | h1' <;> rcases hr2 with h2' | h2' | h2' <;> rcases hr3 with h3' | h3' | h3' <;>
    simp only [h1', h2', h3'] at h1 h2 h3 <;> omega

private lemma dualTerm_le_shell (m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0}) (hq : qDual2 m.val ≤ 72) :
    dualTerm m ≤ dualShellUB (qDual2 m.val).toNat := by
  have hpos := qDual2_pos m.property.2
  rcases qDual2_mod4 m.property.1 with ⟨k, hk⟩
  have hm3 := qDual2_mod3_ne_one m.property.1
  have hcases : qDual2 m.val = 8 ∨ qDual2 m.val = 12 ∨ qDual2 m.val = 20 ∨ qDual2 m.val = 24 ∨
      qDual2 m.val = 32 ∨ qDual2 m.val = 36 ∨ qDual2 m.val = 44 ∨ qDual2 m.val = 48 ∨
      qDual2 m.val = 56 ∨ qDual2 m.val = 60 ∨ qDual2 m.val = 68 ∨ qDual2 m.val = 72 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact dual_shell_bound_8 m h
  · rw [h]; exact dual_shell_bound_12 m h
  · rw [h]; exact dual_shell_bound_20 m h
  · rw [h]; exact dual_shell_bound_24 m h
  · rw [h]; exact dual_shell_bound_32 m h
  · rw [h]; exact dual_shell_bound_36 m h
  · rw [h]; exact dual_shell_bound_44 m h
  · rw [h]; exact dual_shell_bound_48 m h
  · rw [h]; exact dual_shell_bound_56 m h
  · rw [h]; exact dual_shell_bound_60 m h
  · rw [h]; exact dual_shell_bound_68 m h
  · rw [h]; exact dual_shell_bound_72 m h


-- Section 3: Self-contained 1D convolution histogram counter

private def getN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: tl, n + 1 => getN tl n

private lemma getN_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    getN (l₁ ++ l₂) i = getN l₁ i := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

private lemma getN_append_right {l₁ l₂ : List ℕ} {i : ℕ} (hi : l₁.length ≤ i) :
    getN (l₁ ++ l₂) i = getN l₂ (i - l₁.length) := by
  induction l₁ generalizing i with
  | nil => simp
  | cons a tl ih =>
    cases i with
    | zero => simp at hi
    | succ i => simpa [getN, Nat.succ_sub_succ] using ih (by simpa using hi)

private lemma getN_map_range (n : ℕ) (f : ℕ → ℕ) {s : ℕ} (hs : s < n) :
    getN ((List.range n).map f) s = f s := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    by_cases hsn : s < n
    · rw [getN_append_left (by simp [hsn])]
      exact ih hsn
    · have heq : s = n := by omega
      subst heq
      rw [getN_append_right (by simp)]
      simp [getN]

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private def listAdd (M : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range (M + 1)).map fun s => getN a s + getN b s

private def listConv (M : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range (M + 1)).map fun s =>
    ((List.range (s + 1)).map fun i => getN a i * getN b (s - i)).sum

private def toSparse (a : List ℕ) : List (ℕ × ℕ) :=
  ((List.range a.length).map fun i => (i, getN a i)).filter (fun p => p.2 != 0)

private def sparseConv (M : ℕ) (a : List ℕ) (bs : List (ℕ × ℕ)) : List ℕ :=
  (List.range (M + 1)).map fun s =>
    (bs.map fun p => if p.1 ≤ s then getN a (s - p.1) * p.2 else 0).sum

private lemma list_sum_map_filter_nz (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ)
    (hf : ∀ p, p.2 = 0 → f p = 0) :
    ((l.filter (fun p => p.2 != 0)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons p tl ih =>
    by_cases hp : p.2 = 0
    · simp only [List.filter_cons, hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, hf p hp, zero_add]
      exact ih
    · have hne : (p.2 != 0) = true := bne_iff_ne.mpr hp
      simp only [List.filter_cons, hne, ↓reduceIte, List.map_cons, List.sum_cons, ih]

private lemma listConv_eq_sparseConv (M : ℕ) (a b : List ℕ) (hb : M < b.length) :
    listConv M a b = sparseConv M a (toSparse b) := by
  unfold listConv sparseConv toSparse
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  rw [list_sum_map_filter_nz _ _ (fun p hp => by simp [hp])]
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [list_sum_map_range, list_sum_map_range]
  have h1 : (∑ i ∈ Finset.range (s + 1), getN a i * getN b (s - i)) =
      ∑ j ∈ Finset.range (s + 1), getN a (s - j) * getN b j := by
    have hr := Finset.sum_range_reflect (fun j => getN a (s - j) * getN b j) (s + 1)
    rw [← hr]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub : s + 1 - 1 - j = s - j := by omega
    have hsub2 : s - (s - j) = j := by omega
    rw [hsub, hsub2]
  rw [h1]
  have hsub : Finset.range (s + 1) ⊆ Finset.range b.length := by
    intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hle : j ≤ s := by omega
    simp [hle]
  · intro j _ hj
    rw [Finset.mem_range] at hj
    have hgt : ¬ j ≤ s := by omega
    simp [hgt]

private def hist {α : Type*} [DecidableEq α] (M : ℕ) (B : Finset α) (v : α → ℕ) : List ℕ :=
  (List.range (M + 1)).map fun s => (B.filter (fun x => v x = s)).card

private def histList {α : Type*} (M : ℕ) (xs : List α) (v : α → ℕ) : List ℕ :=
  (List.range (M + 1)).map fun s => (xs.filter (fun x => decide (v x = s))).length

private lemma hist_length {α : Type*} [DecidableEq α] (M : ℕ) (B : Finset α) (v : α → ℕ) :
    (hist M B v).length = M + 1 := by simp [hist]

private lemma hist_getN {α : Type*} [DecidableEq α] (M : ℕ) (B : Finset α) (v : α → ℕ)
    {s : ℕ} (hs : s ≤ M) :
    getN (hist M B v) s = (B.filter (fun x => v x = s)).card :=
  getN_map_range (M + 1) _ (Nat.lt_succ_of_le hs)

private lemma hist_toFinset {α : Type*} [DecidableEq α] (M : ℕ) {xs : List α}
    (hnd : xs.Nodup) (v : α → ℕ) :
    hist M xs.toFinset v = histList M xs v := by
  unfold hist histList
  apply List.map_congr_left
  intro s _
  have h1 : xs.toFinset.filter (fun x => v x = s) = (xs.filter (fun x => decide (v x = s))).toFinset := by
    ext x; simp
  rw [h1, List.toFinset_card_of_nodup (hnd.filter _)]

private lemma card_filter_add_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B₁ : Finset α) (B₂ : Finset β) (v₁ : α → ℕ) (v₂ : β → ℕ) (s : ℕ) :
    ((B₁ ×ˢ B₂).filter (fun p => v₁ p.1 + v₂ p.2 = s)).card =
    ∑ i ∈ Finset.range (s + 1),
      (B₁.filter (fun x => v₁ x = i)).card * (B₂.filter (fun y => v₂ y = s - i)).card := by
  have hbi : (B₁ ×ˢ B₂).filter (fun p => v₁ p.1 + v₂ p.2 = s) =
      (Finset.range (s + 1)).biUnion fun i =>
        (B₁.filter (fun x => v₁ x = i)) ×ˢ (B₂.filter (fun y => v₂ y = s - i)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨v₁ x, by omega, ⟨hx, rfl⟩, ⟨hy, by omega⟩⟩
    · rintro ⟨i, hi, ⟨hx, hxi⟩, ⟨hy, hyi⟩⟩
      exact ⟨⟨hx, hy⟩, by omega⟩
  rw [hbi, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact Finset.card_product _ _
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    exact hij (h1.1.2.symm.trans h2.1.2)

private lemma hist_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : ℕ) (B₁ : Finset α) (B₂ : Finset β) (v₁ : α → ℕ) (v₂ : β → ℕ) :
    hist M (B₁ ×ˢ B₂) (fun p => v₁ p.1 + v₂ p.2) =
    listConv M (hist M B₁ v₁) (hist M B₂ v₂) := by
  unfold hist listConv
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  rw [card_filter_add_eq, list_sum_map_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [getN_map_range (M + 1) _ (by omega), getN_map_range (M + 1) _ (by omega)]

private lemma hist_fin2_product {α : Type*} [DecidableEq α] (M : ℕ) (B : Finset α) (v : Fin 2 → α → ℕ) :
    hist M ((Finset.univ : Finset (Fin 2)) ×ˢ B) (fun p => v p.1 p.2) =
    listAdd M (hist M B (v 0)) (hist M B (v 1)) := by
  unfold hist listAdd
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  rw [getN_map_range (M + 1) _ hs, getN_map_range (M + 1) _ hs]
  have hpart : (((Finset.univ : Finset (Fin 2)) ×ˢ B).filter (fun p => v p.1 p.2 = s)) =
      (({(0 : Fin 2)} ×ˢ (B.filter (fun x => v 0 x = s))) ∪
       ({(1 : Fin 2)} ×ˢ (B.filter (fun x => v 1 x = s)))) := by
    ext ⟨t, x⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_singleton]
    fin_cases t <;> simp
  rw [hpart, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_singleton, one_mul]
  · rw [Finset.disjoint_left]
    rintro ⟨t, x⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    have : (0 : Fin 2) = 1 := h1.1.symm.trans h2.1
    exact absurd this (by decide)

private lemma sum_le_of_hist_card {α : Type*} [DecidableEq α] (S : Finset α) (val : α → ℕ)
    (M : ℕ) (hM : ∀ x ∈ S, val x ≤ M) (f : α → ℝ) (ub : ℕ → ℝ)
    (hle : ∀ x ∈ S, f x ≤ ub (val x)) :
    (∑ x ∈ S, f x) ≤ ∑ s ∈ Finset.range (M + 1), ((S.filter (fun x => val x = s)).card : ℝ) * ub s := by
  have hpart : S = (Finset.range (M + 1)).biUnion (fun s => S.filter (fun x => val x = s)) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hx => ⟨val x, Nat.lt_succ_of_le (hM x hx), hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · apply Finset.sum_le_sum
    intro s _
    calc (∑ x ∈ S.filter (fun x => val x = s), f x)
        ≤ ∑ _x ∈ S.filter (fun x => val x = s), ub s := by
          apply Finset.sum_le_sum; intro x hx
          rw [Finset.mem_filter] at hx
          rw [← hx.2]; exact hle x hx.1
      _ = ((S.filter (fun x => val x = s)).card : ℝ) * ub s := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro x h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hij (h1.2.symm.trans h2.2)

-- Section 4: Primal finite box count (q ≤ 16, i.e., 6 * q ≤ 96)

private def B3 : List ℤ := [-3, -2, -1, 0, 1, 2, 3]
private def B2 : List ℤ := [-2, -1, 0, 1, 2]
private lemma B3_nodup : B3.Nodup := by decide
private lemma B2_nodup : B2.Nodup := by decide

private lemma mem_B3 {k : ℤ} (h1 : -3 ≤ k) (h2 : k ≤ 3) : k ∈ B3 := by
  simp only [B3, List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_B2 {k : ℤ} (h1 : -2 ≤ k) (h2 : k ≤ 2) : k ∈ B2 := by
  simp only [B2, List.mem_cons, List.not_mem_nil, or_false]; omega

private def wP0 (t : Fin 2) (k : ℤ) : ℕ := (3 * (2 * k + (t.val : ℤ)) ^ 2).toNat
private def wP1 (s : Fin 3) (t : Fin 2) (k : ℤ) : ℕ :=
  ((6 * k + 3 * (t.val : ℤ) - 2 * (s.val : ℤ)) ^ 2).toNat
private def wP2 (s : Fin 3) (t : Fin 2) (k : ℤ) : ℕ :=
  ((6 * k + 3 * (t.val : ℤ) + (s.val : ℤ)) ^ 2).toNat
private def wP5 (s : Fin 3) (t : Fin 2) (k : ℤ) : ℕ :=
  (3 * (2 * k + (((t.val + s.val) % 2 : ℕ) : ℤ)) ^ 2).toNat

private structure PBlock where
  t : Fin 2
  a : ℤ
  b : ℤ
  deriving DecidableEq

private def wPA (s : Fin 3) (p : PBlock) : ℕ := wP0 p.t p.a + wP1 s p.t p.b
private def wPC (s : Fin 3) (p : PBlock) : ℕ := wP2 s p.t p.a + wP5 s p.t p.b

private def histA_fast (s : Fin 3) : List ℕ :=
  listAdd 96
    (sparseConv 96 (histList 96 B3 (wP0 0)) (toSparse (histList 96 B2 (wP1 s 0))))
    (sparseConv 96 (histList 96 B3 (wP0 1)) (toSparse (histList 96 B2 (wP1 s 1))))

private def histC_fast (s : Fin 3) : List ℕ :=
  listAdd 96
    (sparseConv 96 (histList 96 B2 (wP2 s 0)) (toSparse (histList 96 B3 (wP5 s 0))))
    (sparseConv 96 (histList 96 B2 (wP2 s 1)) (toSparse (histList 96 B3 (wP5 s 1))))

private def primalS_fast (s : Fin 3) : List ℕ :=
  sparseConv 96 (sparseConv 96 (histA_fast s) (toSparse (histA_fast s))) (toSparse (histC_fast s))

private def totalPrimalList : List ℕ :=
  listAdd 96 (listAdd 96 (primalS_fast 0) (primalS_fast 1)) (primalS_fast 2)

set_option maxRecDepth 4096 in
private lemma totalPrimalList_eq : totalPrimalList = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 270, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2214, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4590] := by decide

private def pblockOf (x : Fin 2 × (ℤ × ℤ)) : PBlock := ⟨x.1, x.2.1, x.2.2⟩

private lemma pblockOf_inj : Function.Injective pblockOf := by
  rintro ⟨t1, a1, b1⟩ ⟨t2, a2, b2⟩ h
  cases h; rfl

private lemma hist_image_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : ℕ) (B : Finset α) (e : α → β) (he : Function.Injective e) (v : β → ℕ) :
    hist M (B.image e) v = hist M B (fun x => v (e x)) := by
  unfold hist
  apply List.map_congr_left
  intro s _
  have h : (B.image e).filter (fun y => v y = s) = (B.filter (fun x => v (e x) = s)).image e := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hv⟩; exact ⟨x, ⟨hx, hv⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hv⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hv⟩
  rw [h, Finset.card_image_of_injective _ he]

private lemma q6_primalFwd_int (c : Coset) (k : Fin 6 → ℤ) :
    6 * q (ePrimal (c, k)) =
      3 * (2 * k 0 + (c.2.1.val : ℤ)) ^ 2 +
      (6 * k 1 + 3 * (c.2.1.val : ℤ) - 2 * (c.1.val : ℤ)) ^ 2 +
      (6 * k 2 + 3 * (c.2.2.1.val : ℤ) + (c.1.val : ℤ)) ^ 2 +
      (6 * k 3 + 3 * (c.2.2.2.val : ℤ) - 2 * (c.1.val : ℤ)) ^ 2 +
      3 * (2 * k 4 + (c.2.2.2.val : ℤ)) ^ 2 +
      3 * (2 * k 5 + (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℤ)) ^ 2 := by
  have hR := congrArg (6 * ·) (q_primalFwd c k)
  rw [← ePrimal_apply] at hR
  rw [shiftR_0, shiftR_1, shiftR_2, shiftR_3, shiftR_4, shiftR_5] at hR
  have hR' : ((6 * q (ePrimal (c, k)) : ℤ) : ℝ) =
      ((3 * (2 * k 0 + (c.2.1.val : ℤ)) ^ 2 +
        (6 * k 1 + 3 * (c.2.1.val : ℤ) - 2 * (c.1.val : ℤ)) ^ 2 +
        (6 * k 2 + 3 * (c.2.2.1.val : ℤ) + (c.1.val : ℤ)) ^ 2 +
        (6 * k 3 + 3 * (c.2.2.2.val : ℤ) - 2 * (c.1.val : ℤ)) ^ 2 +
        3 * (2 * k 4 + (c.2.2.2.val : ℤ)) ^ 2 +
        3 * (2 * k 5 + (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℤ)) ^ 2 : ℤ) : ℝ) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    linarith
  exact_mod_cast hR'

private lemma q6_toNat_eq (c : Coset) (k : Fin 6 → ℤ) :
    (6 * q (ePrimal (c, k))).toNat =
      wPA c.1 ⟨c.2.1, k 0, k 1⟩ + wPA c.1 ⟨c.2.2.2, k 4, k 3⟩ + wPC c.1 ⟨c.2.2.1, k 2, k 5⟩ := by
  have h := q6_primalFwd_int c k
  unfold wPA wPC wP0 wP1 wP2 wP5
  dsimp only
  have h0 : 0 ≤ 3 * (2 * k 0 + (c.2.1.val : ℤ)) ^ 2 := by positivity
  have h1 : 0 ≤ (6 * k 1 + 3 * (c.2.1.val : ℤ) - 2 * (c.1.val : ℤ)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (6 * k 2 + 3 * (c.2.2.1.val : ℤ) + (c.1.val : ℤ)) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (6 * k 3 + 3 * (c.2.2.2.val : ℤ) - 2 * (c.1.val : ℤ)) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ 3 * (2 * k 4 + (c.2.2.2.val : ℤ)) ^ 2 := by positivity
  have h5 : 0 ≤ 3 * (2 * k 5 + (((c.2.2.1.val + c.1.val) % 2 : ℕ) : ℤ)) ^ 2 := by positivity
  omega

private def toPrimalBox (v : Fin 6 → ℤ) : Fin 3 × ((PBlock × PBlock) × PBlock) :=
  let p := ePrimal.symm v
  let c := p.1
  let k := p.2
  (c.1, ((⟨c.2.1, k 0, k 1⟩, ⟨c.2.2.2, k 4, k 3⟩), ⟨c.2.2.1, k 2, k 5⟩))

private def fromPrimalBox (x : Fin 3 × ((PBlock × PBlock) × PBlock)) : Fin 6 → ℤ :=
  ePrimal ((x.1, x.2.1.1.t, x.2.2.t, x.2.1.2.t),
    equivFin6Z.symm (((((x.2.1.1.a, x.2.1.1.b), x.2.2.a), x.2.1.2.b), x.2.1.2.a), x.2.2.b))

private lemma fromPrimalBox_toPrimalBox (v : Fin 6 → ℤ) : fromPrimalBox (toPrimalBox v) = v := by
  unfold fromPrimalBox toPrimalBox
  dsimp only
  have hk : equivFin6Z.symm ((((((ePrimal.symm v).2 0, (ePrimal.symm v).2 1), (ePrimal.symm v).2 2),
      (ePrimal.symm v).2 3), (ePrimal.symm v).2 4), (ePrimal.symm v).2 5) = (ePrimal.symm v).2 :=
    equivFin6Z.left_inv (ePrimal.symm v).2
  rw [hk]
  exact ePrimal.apply_symm_apply v

private lemma bound_3sq {x t : ℤ} (h : 3 * (2 * x + t) ^ 2 ≤ 96) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -3 ≤ x ∧ x ≤ 3 := ⟨by nlinarith, by nlinarith⟩

private lemma bound_6sq {x s : ℤ} (h : (6 * x + s) ^ 2 ≤ 96) (hs0 : -4 ≤ s) (hs1 : s ≤ 5) :
    -2 ≤ x ∧ x ≤ 2 := ⟨by nlinarith, by nlinarith⟩

private lemma exists_finset_of_box {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset β) (f : β → α) (g : α → β) (hfg : ∀ x, f (g x) = x)
    (p : α → Prop) [DecidablePred p] (qP : α → Prop) [DecidablePred qP]
    (hmem_B : ∀ x, p x → qP x → g x ∈ B) :
    ∃ S : Finset {x : α // p x},
      (∀ x, x ∈ S ↔ qP x.val) ∧
      (∀ x ∈ S, g x.val ∈ B) := by
  refine ⟨((B.image f).filter qP).subtype p, ?_, ?_⟩
  · intro x
    simp only [Finset.mem_subtype, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun h => h.2, fun hq => ⟨⟨g x.val, hmem_B x.val x.property hq, hfg x.val⟩, hq⟩⟩
  · intro x hx
    simp only [Finset.mem_subtype, Finset.mem_filter, Finset.mem_image] at hx
    exact hmem_B x.val x.property hx.2

private lemma exists_primalSmall_gen (S3 S2 : Finset ℤ)
    (h3 : ∀ k : ℤ, -3 ≤ k → k ≤ 3 → k ∈ S3)
    (h2 : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → k ∈ S2)
    (hh3_0 : hist 96 S3 (wP0 0) = histList 96 B3 (wP0 0))
    (hh3_1 : hist 96 S3 (wP0 1) = histList 96 B3 (wP0 1))
    (hh2_1 : ∀ s t, hist 96 S2 (wP1 s t) = histList 96 B2 (wP1 s t))
    (hh2_2 : ∀ s t, hist 96 S2 (wP2 s t) = histList 96 B2 (wP2 s t))
    (hh3_5 : ∀ s t, hist 96 S3 (wP5 s t) = histList 96 B3 (wP5 s t)) :
    ∃ S : Finset {v : Fin 6 → ℤ // v ≠ 0},
      (∀ v, v ∈ S ↔ q v.val ≤ 16) ∧
      (∀ n ≤ 96, (S.filter (fun v => (6 * q v.val).toNat = n)).card ≤ getN totalPrimalList n) := by
  let bA : Finset PBlock := ((Finset.univ : Finset (Fin 2)) ×ˢ (S3 ×ˢ S2)).image pblockOf
  let bC : Finset PBlock := ((Finset.univ : Finset (Fin 2)) ×ˢ (S2 ×ˢ S3)).image pblockOf
  let bPs : Finset ((PBlock × PBlock) × PBlock) := (bA ×ˢ bA) ×ˢ bC
  let bAll : Finset (Fin 3 × ((PBlock × PBlock) × PBlock)) := (Finset.univ : Finset (Fin 3)) ×ˢ bPs
  have hmem_all : ∀ v : Fin 6 → ℤ, q v ≤ 16 → toPrimalBox v ∈ bAll := by
    intro v hq
    set p := ePrimal.symm v
    have hv : ePrimal p = v := ePrimal.apply_symm_apply v
    have h6 := q6_primalFwd_int p.1 p.2
    rw [hv] at h6
    have hs := p.1.1.isLt; have ht1 := p.1.2.1.isLt; have ht2 := p.1.2.2.1.isLt; have ht3 := p.1.2.2.2.isLt
    have h0s : 0 ≤ 3 * (2 * p.2 0 + (p.1.2.1.val : ℤ)) ^ 2 := by positivity
    have h1s : 0 ≤ (6 * p.2 1 + 3 * (p.1.2.1.val : ℤ) - 2 * (p.1.1.val : ℤ)) ^ 2 := sq_nonneg _
    have h2s : 0 ≤ (6 * p.2 2 + 3 * (p.1.2.2.1.val : ℤ) + (p.1.1.val : ℤ)) ^ 2 := sq_nonneg _
    have h3s : 0 ≤ (6 * p.2 3 + 3 * (p.1.2.2.2.val : ℤ) - 2 * (p.1.1.val : ℤ)) ^ 2 := sq_nonneg _
    have h4s : 0 ≤ 3 * (2 * p.2 4 + (p.1.2.2.2.val : ℤ)) ^ 2 := by positivity
    have h5s : 0 ≤ 3 * (2 * p.2 5 + (((p.1.2.2.1.val + p.1.1.val) % 2 : ℕ) : ℤ)) ^ 2 := by positivity
    have hk0 := bound_3sq (by linarith : 3 * (2 * p.2 0 + (p.1.2.1.val : ℤ)) ^ 2 ≤ 96) (by omega) (by omega)
    have hk1 := bound_6sq (x := p.2 1) (s := 3 * (p.1.2.1.val : ℤ) - 2 * (p.1.1.val : ℤ))
      (by convert (show (6 * p.2 1 + 3 * (p.1.2.1.val : ℤ) - 2 * (p.1.1.val : ℤ)) ^ 2 ≤ 96 by linarith) using 2; ring)
      (by omega) (by omega)
    have hk2 := bound_6sq (x := p.2 2) (s := 3 * (p.1.2.2.1.val : ℤ) + (p.1.1.val : ℤ))
      (by convert (show (6 * p.2 2 + 3 * (p.1.2.2.1.val : ℤ) + (p.1.1.val : ℤ)) ^ 2 ≤ 96 by linarith) using 2; ring)
      (by omega) (by omega)
    have hk3 := bound_6sq (x := p.2 3) (s := 3 * (p.1.2.2.2.val : ℤ) - 2 * (p.1.1.val : ℤ))
      (by convert (show (6 * p.2 3 + 3 * (p.1.2.2.2.val : ℤ) - 2 * (p.1.1.val : ℤ)) ^ 2 ≤ 96 by linarith) using 2; ring)
      (by omega) (by omega)
    have hk4 := bound_3sq (by linarith : 3 * (2 * p.2 4 + (p.1.2.2.2.val : ℤ)) ^ 2 ≤ 96) (by omega) (by omega)
    have hk5 := bound_3sq (by linarith : 3 * (2 * p.2 5 + (((p.1.2.2.1.val + p.1.1.val) % 2 : ℕ) : ℤ)) ^ 2 ≤ 96)
      (by omega) (by omega)
    dsimp only [toPrimalBox, bAll, bPs, bA, bC]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨⟨⟨(p.1.2.1, p.2 0, p.2 1), ⟨h3 _ hk0.1 hk0.2, h2 _ hk1.1 hk1.2⟩, rfl⟩,
      ⟨(p.1.2.2.2, p.2 4, p.2 3), ⟨h3 _ hk4.1 hk4.2, h2 _ hk3.1 hk3.2⟩, rfl⟩⟩,
      ⟨(p.1.2.2.1, p.2 2, p.2 5), ⟨h2 _ hk2.1 hk2.2, h3 _ hk5.1 hk5.2⟩, rfl⟩⟩
  have hhistA : ∀ s : Fin 3, hist 96 bA (wPA s) = histA_fast s := fun s => by
    dsimp only [bA]; unfold histA_fast
    rw [hist_image_inj 96 _ pblockOf pblockOf_inj (wPA s)]
    change hist 96 ((Finset.univ : Finset (Fin 2)) ×ˢ (S3 ×ˢ S2))
      (fun p => wP0 p.1 p.2.1 + wP1 s p.1 p.2.2) = _
    rw [hist_fin2_product 96 (S3 ×ˢ S2) (fun t p => wP0 t p.1 + wP1 s t p.2),
      hist_product 96 S3 S2 (wP0 0) (wP1 s 0), hist_product 96 S3 S2 (wP0 1) (wP1 s 1),
      hh3_0, hh3_1, hh2_1 s 0, hh2_1 s 1,
      listConv_eq_sparseConv 96 _ _ (by simp [histList]),
      listConv_eq_sparseConv 96 _ _ (by simp [histList])]
  have hhistC : ∀ s : Fin 3, hist 96 bC (wPC s) = histC_fast s := fun s => by
    dsimp only [bC]; unfold histC_fast
    rw [hist_image_inj 96 _ pblockOf pblockOf_inj (wPC s)]
    change hist 96 ((Finset.univ : Finset (Fin 2)) ×ˢ (S2 ×ˢ S3))
      (fun p => wP2 s p.1 p.2.1 + wP5 s p.1 p.2.2) = _
    rw [hist_fin2_product 96 (S2 ×ˢ S3) (fun t p => wP2 s t p.1 + wP5 s t p.2),
      hist_product 96 S2 S3 (wP2 s 0) (wP5 s 0), hist_product 96 S2 S3 (wP2 s 1) (wP5 s 1),
      hh2_2 s 0, hh2_2 s 1, hh3_5 s 0, hh3_5 s 1,
      listConv_eq_sparseConv 96 _ _ (by simp [histList]),
      listConv_eq_sparseConv 96 _ _ (by simp [histList])]
  have hhistP : ∀ s : Fin 3,
      hist 96 bPs (fun x => wPA s x.1.1 + wPA s x.1.2 + wPC s x.2) = primalS_fast s := fun s => by
    dsimp only [bPs]; unfold primalS_fast
    rw [hist_product 96 (bA ×ˢ bA) bC (fun y => wPA s y.1 + wPA s y.2) (wPC s),
      hist_product 96 bA bA (wPA s) (wPA s), hhistA s, hhistC s,
      listConv_eq_sparseConv 96 (histA_fast s) (histA_fast s) (by simp [histA_fast, listAdd]),
      listConv_eq_sparseConv 96 _ (histC_fast s) (by simp [histC_fast, listAdd])]
  rcases exists_finset_of_box bAll fromPrimalBox toPrimalBox fromPrimalBox_toPrimalBox
    (fun v => v ≠ 0) (fun v => q v ≤ 16) (fun v _ hq => hmem_all v hq)
    with ⟨S, hmem, _⟩
  refine ⟨S, hmem, ?_⟩
  intro n hn
  let T := bAll.filter (fun x => wPA x.1 x.2.1.1 + wPA x.1 x.2.1.2 + wPC x.1 x.2.2 = n)
  have hcard : (S.filter (fun v => (6 * q v.val).toNat = n)).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun v => toPrimalBox v.val) ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      have hq : q v.val ≤ 16 := (hmem v).mp hv.1
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hmem_all v.val hq, ?_⟩
      have hval := q6_toNat_eq (ePrimal.symm v.val).1 (ePrimal.symm v.val).2
      rw [ePrimal.apply_symm_apply] at hval
      rw [← hv.2, hval]
      rfl
    · intro v1 _ v2 _ heq
      apply Subtype.ext
      have := congrArg fromPrimalBox heq
      rw [fromPrimalBox_toPrimalBox, fromPrimalBox_toPrimalBox] at this
      exact this
  have hT : T.card = getN totalPrimalList n := by
    have hbi : T = (Finset.univ : Finset (Fin 3)).biUnion (fun s =>
        ({s} ×ˢ (bPs.filter (fun y => wPA s y.1.1 + wPA s y.1.2 + wPC s y.2 = n)))) := by
      ext ⟨s, y⟩
      simp only [T, bAll, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_singleton]
      constructor
      · intro h; exact ⟨s, rfl, h⟩
      · rintro ⟨s', rfl, h⟩; exact h
    rw [hbi, Finset.card_biUnion]
    · simp only [Finset.card_product, Finset.card_singleton, one_mul, Fin.sum_univ_three]
      have h0 := hist_getN 96 bPs (fun y => wPA 0 y.1.1 + wPA 0 y.1.2 + wPC 0 y.2) hn
      have h1 := hist_getN 96 bPs (fun y => wPA 1 y.1.1 + wPA 1 y.1.2 + wPC 1 y.2) hn
      have h2 := hist_getN 96 bPs (fun y => wPA 2 y.1.1 + wPA 2 y.1.2 + wPC 2 y.2) hn
      rw [hhistP 0] at h0; rw [hhistP 1] at h1; rw [hhistP 2] at h2
      rw [← h0, ← h1, ← h2]
      unfold totalPrimalList listAdd
      rw [getN_map_range 97 _ (by omega), getN_map_range 97 _ (by omega)]
    · intro s1 _ s2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨s, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  omega

private lemma exists_primalSmall :
    ∃ S : Finset {v : Fin 6 → ℤ // v ≠ 0},
      (∀ v, v ∈ S ↔ q v.val ≤ 16) ∧
      (∀ n ≤ 96, (S.filter (fun v => (6 * q v.val).toNat = n)).card ≤ getN totalPrimalList n) :=
  exists_primalSmall_gen B3.toFinset B2.toFinset
    (fun _ h1 h2 => List.mem_toFinset.mpr (mem_B3 h1 h2))
    (fun _ h1 h2 => List.mem_toFinset.mpr (mem_B2 h1 h2))
    (hist_toFinset 96 B3_nodup _) (hist_toFinset 96 B3_nodup _)
    (fun s t => hist_toFinset 96 B2_nodup (wP1 s t))
    (fun s t => hist_toFinset 96 B2_nodup (wP2 s t))
    (fun s t => hist_toFinset 96 B3_nodup (wP5 s t))

private lemma primal_small_sum_le (S : Finset {v : Fin 6 → ℤ // v ≠ 0})
    (hmem : ∀ v, v ∈ S ↔ q v.val ≤ 16)
    (hcard_le : ∀ n ≤ 96, (S.filter (fun v => (6 * q v.val).toNat = n)).card ≤ getN totalPrimalList n) :
    (∑ v ∈ S, primalTerm v) ≤ (6794902278423 : ℝ) / 50000000000000 := by
  have h1 := sum_le_of_hist_card S (fun v => (6 * q v.val).toNat) 96
    (fun v hv => by
      have hq := (hmem v).mp hv
      have hpos := q_pos v.val v.property
      omega)
    primalTerm primalShellUB
    (fun v hv => primalTerm_le_shell v ((hmem v).mp hv))
  have h2 : (∑ s ∈ Finset.range 97, ((S.filter (fun v => (6 * q v.val).toNat = s)).card : ℝ) * primalShellUB s) ≤
      ∑ s ∈ Finset.range 97, (getN totalPrimalList s : ℝ) * primalShellUB s := by
    apply Finset.sum_le_sum
    intro s hs
    rw [Finset.mem_range] at hs
    have hub_nn : 0 ≤ primalShellUB s := by
      unfold primalShellUB
      split <;> norm_num
    have hcard := hcard_le s (by omega)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hub_nn
  have h3 : (∑ s ∈ Finset.range 97, (getN totalPrimalList s : ℝ) * primalShellUB s) = (6794902278423 : ℝ) / 50000000000000 := by
    have hsub : ({12, 24, 36, 48, 60, 72, 84, 96} : Finset ℕ) ⊆ Finset.range 97 := by decide
    rw [← Finset.sum_subset hsub (fun s _ hs => by
      have h0 : primalShellUB s = 0 := by
        unfold primalShellUB
        split <;> simp_all
      rw [h0, mul_zero])]
    have hc12 : getN totalPrimalList 12 = 72 := by rw [totalPrimalList_eq]; rfl
    have hc24 : getN totalPrimalList 24 = 270 := by rw [totalPrimalList_eq]; rfl
    have hc36 : getN totalPrimalList 36 = 720 := by rw [totalPrimalList_eq]; rfl
    have hc48 : getN totalPrimalList 48 = 936 := by rw [totalPrimalList_eq]; rfl
    have hc60 : getN totalPrimalList 60 = 2160 := by rw [totalPrimalList_eq]; rfl
    have hc72 : getN totalPrimalList 72 = 2214 := by rw [totalPrimalList_eq]; rfl
    have hc84 : getN totalPrimalList 84 = 3600 := by rw [totalPrimalList_eq]; rfl
    have hc96 : getN totalPrimalList 96 = 4590 := by rw [totalPrimalList_eq]; rfl
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hc12, hc24, hc36, hc48, hc60, hc72, hc84, hc96]
    norm_num [primalShellUB]
  linarith

-- Section 5: Dual finite box count (qDual2 ≤ 72)

private structure DPair where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private def B4 : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
private def B8 : List ℤ := [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8]

private def pairListAll : List DPair :=
  B4.flatMap fun a => B8.map fun b => ⟨a, b⟩

private def pairList (r : Fin 3) : List DPair :=
  pairListAll.filter fun p => decide ((p.a + p.b) % 2 = 0 ∧ p.b % 3 = (r.val : ℤ))

private lemma pairList_nodup (r : Fin 3) : (pairList r).Nodup := by
  fin_cases r <;> decide

private lemma mem_B4 {k : ℤ} (h1 : -4 ≤ k) (h2 : k ≤ 4) : k ∈ B4 := by
  simp only [B4, List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_B8 {k : ℤ} (h1 : -8 ≤ k) (h2 : k ≤ 8) : k ∈ B8 := by
  simp only [B8, List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_pairList {a b : ℤ} {r : Fin 3}
    (ha1 : -4 ≤ a) (ha2 : a ≤ 4) (hb1 : -8 ≤ b) (hb2 : b ≤ 8)
    (heven : 2 ∣ (a + b)) (hmod : b % 3 = (r.val : ℤ)) :
    (⟨a, b⟩ : DPair) ∈ pairList r := by
  unfold pairList pairListAll
  rw [List.mem_filter, List.mem_flatMap]
  refine ⟨⟨a, mem_B4 ha1 ha2, ?_⟩, ?_⟩
  · rw [List.mem_map]; exact ⟨b, mem_B8 hb1 hb2, rfl⟩
  · simp only [decide_eq_true_eq]
    rcases heven with ⟨k, hk⟩
    exact ⟨by omega, hmod⟩

private def pairW (p : DPair) : ℕ := (3 * p.a ^ 2 + p.b ^ 2).toNat

private def dualPairHist (r : Fin 3) : List ℕ := histList 72 (pairList r) pairW

private def r3Of (r1 r2 : Fin 3) : Fin 3 :=
  ⟨(3 - (r1.val + r2.val) % 3) % 3, by omega⟩

private def dualTripleHist (r1 r2 : Fin 3) : List ℕ :=
  sparseConv 72
    (sparseConv 72 (dualPairHist r1) (toSparse (dualPairHist r2)))
    (toSparse (dualPairHist (r3Of r1 r2)))

private def dualRowHist (r1 : Fin 3) : List ℕ :=
  listAdd 72 (listAdd 72 (dualTripleHist r1 0) (dualTripleHist r1 1)) (dualTripleHist r1 2)

private def totalDualList : List ℕ :=
  listAdd 72 (listAdd 72 (dualRowHist 0) (dualRowHist 1)) (dualRowHist 2)

set_option maxRecDepth 4096 in
private lemma totalDualList_eq : totalDualList = [1, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 432, 0, 0, 0, 270, 0, 0, 0, 0, 0, 0, 0, 918, 0, 0, 0, 720, 0, 0, 0, 0, 0, 0, 0, 2160, 0, 0, 0, 936, 0, 0, 0, 0, 0, 0, 0, 2700, 0, 0, 0, 2160, 0, 0, 0, 0, 0, 0, 0, 5184, 0, 0, 0, 2214] := by decide

private def toDualBox (m : Fin 6 → ℤ) : (Fin 3 × Fin 3) × ((DPair × DPair) × DPair) :=
  let r1 : Fin 3 := ⟨(m 1 % 3).toNat, by omega⟩
  let r2 : Fin 3 := ⟨(m 3 % 3).toNat, by omega⟩
  ((r1, r2), ((⟨m 0, m 1⟩, ⟨m 4, m 3⟩), ⟨m 5, m 2⟩))

private def fromDualBox (x : (Fin 3 × Fin 3) × ((DPair × DPair) × DPair)) : Fin 6 → ℤ :=
  equivFin6Z.symm (((((x.2.1.1.a, x.2.1.1.b), x.2.2.b), x.2.1.2.b), x.2.1.2.a), x.2.2.a)

private lemma fromDualBox_toDualBox (m : Fin 6 → ℤ) : fromDualBox (toDualBox m) = m := by
  unfold fromDualBox toDualBox
  exact equivFin6Z.left_inv m

private lemma qDual2_toNat_eq (m : Fin 6 → ℤ) :
    (qDual2 m).toNat = pairW ⟨m 0, m 1⟩ + pairW ⟨m 4, m 3⟩ + pairW ⟨m 5, m 2⟩ := by
  unfold qDual2 pairW
  dsimp only
  have h0 : 0 ≤ 3 * m 0 ^ 2 + m 1 ^ 2 := by positivity
  have h4 : 0 ≤ 3 * m 4 ^ 2 + m 3 ^ 2 := by positivity
  have h5 : 0 ≤ 3 * m 5 ^ 2 + m 2 ^ 2 := by positivity
  have heq : 3 * (m 0 ^ 2 + m 4 ^ 2 + m 5 ^ 2) + (m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) =
      (3 * m 0 ^ 2 + m 1 ^ 2) + (3 * m 4 ^ 2 + m 3 ^ 2) + (3 * m 5 ^ 2 + m 2 ^ 2) := by ring
  omega

private lemma bound_d4 {x : ℤ} (h : 3 * x ^ 2 ≤ 72) : -4 ≤ x ∧ x ≤ 4 := ⟨by nlinarith, by nlinarith⟩
private lemma bound_d8 {x : ℤ} (h : x ^ 2 ≤ 72) : -8 ≤ x ∧ x ≤ 8 := ⟨by nlinarith, by nlinarith⟩

private lemma toDualBox_mem_gen (P : Fin 3 → Finset DPair)
    (hP : ∀ (r : Fin 3) (a b : ℤ), -4 ≤ a → a ≤ 4 → -8 ≤ b → b ≤ 8 →
      2 ∣ (a + b) → b % 3 = (r.val : ℤ) → (⟨a, b⟩ : DPair) ∈ P r)
    (m : Fin 6 → ℤ) (hm : inDual m) (hq : qDual2 m ≤ 72) :
    toDualBox m ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion
      (fun r => {r} ×ˢ (((P r.1 ×ˢ P r.2) ×ˢ P (r3Of r.1 r.2)))) := by
  unfold qDual2 at hq
  have h0s : 0 ≤ m 0 ^ 2 := sq_nonneg _; have h1s : 0 ≤ m 1 ^ 2 := sq_nonneg _
  have h2s : 0 ≤ m 2 ^ 2 := sq_nonneg _; have h3s : 0 ≤ m 3 ^ 2 := sq_nonneg _
  have h4s : 0 ≤ m 4 ^ 2 := sq_nonneg _; have h5s : 0 ≤ m 5 ^ 2 := sq_nonneg _
  have hm0 := bound_d4 (by linarith : 3 * m 0 ^ 2 ≤ 72)
  have hm4 := bound_d4 (by linarith : 3 * m 4 ^ 2 ≤ 72)
  have hm5 := bound_d4 (by linarith : 3 * m 5 ^ 2 ≤ 72)
  have hm1 := bound_d8 (by linarith : m 1 ^ 2 ≤ 72)
  have hm2 := bound_d8 (by linarith : m 2 ^ 2 ≤ 72)
  have hm3 := bound_d8 (by linarith : m 3 ^ 2 ≤ 72)
  rcases hm with ⟨h01, h43, h52, ⟨u, hu⟩⟩
  let r1 : Fin 3 := ⟨(m 1 % 3).toNat, by omega⟩
  let r2 : Fin 3 := ⟨(m 3 % 3).toNat, by omega⟩
  have hr1 : m 1 % 3 = (r1.val : ℤ) := by dsimp [r1]; omega
  have hr2 : m 3 % 3 = (r2.val : ℤ) := by dsimp [r2]; omega
  have hr3 : m 2 % 3 = ((r3Of r1 r2).val : ℤ) := by dsimp [r1, r2, r3Of]; omega
  unfold toDualBox
  rw [Finset.mem_biUnion]
  refine ⟨(r1, r2), Finset.mem_univ _, ?_⟩
  rw [Finset.mem_product, Finset.mem_singleton]
  refine ⟨rfl, ?_⟩
  simp only [Finset.mem_product]
  exact ⟨⟨hP r1 (m 0) (m 1) hm0.1 hm0.2 hm1.1 hm1.2 h01 hr1,
    hP r2 (m 4) (m 3) hm4.1 hm4.2 hm3.1 hm3.2 h43 hr2⟩,
    hP (r3Of r1 r2) (m 5) (m 2) hm5.1 hm5.2 hm2.1 hm2.2 h52 hr3⟩

private lemma exists_dualSmall_gen (P : Fin 3 → Finset DPair)
    (hP : ∀ (r : Fin 3) (a b : ℤ), -4 ≤ a → a ≤ 4 → -8 ≤ b → b ≤ 8 →
      2 ∣ (a + b) → b % 3 = (r.val : ℤ) → (⟨a, b⟩ : DPair) ∈ P r)
    (hHist : ∀ r : Fin 3, hist 72 (P r) pairW = dualPairHist r) :
    ∃ S : Finset {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0},
      (∀ m, m ∈ S ↔ qDual2 m.val ≤ 72) ∧
      (∀ n ≤ 72, (S.filter (fun m => (qDual2 m.val).toNat = n)).card ≤ getN totalDualList n) := by
  let tBox : Fin 3 → Fin 3 → Finset ((DPair × DPair) × DPair) :=
    fun r1 r2 => (P r1 ×ˢ P r2) ×ˢ P (r3Of r1 r2)
  let dAll : Finset ((Fin 3 × Fin 3) × ((DPair × DPair) × DPair)) :=
    (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion fun r => {r} ×ˢ tBox r.1 r.2
  have hbox_mem : ∀ m : Fin 6 → ℤ, inDual m → qDual2 m ≤ 72 → toDualBox m ∈ dAll :=
    fun m hm hq => toDualBox_mem_gen P hP m hm hq
  have hhistT : ∀ r1 r2 : Fin 3,
      hist 72 (tBox r1 r2) (fun x => pairW x.1.1 + pairW x.1.2 + pairW x.2) =
      dualTripleHist r1 r2 := fun r1 r2 => by
    dsimp only [tBox]; unfold dualTripleHist
    rw [hist_product 72 (P r1 ×ˢ P r2) (P (r3Of r1 r2)) (fun y => pairW y.1 + pairW y.2) pairW,
      hist_product 72 (P r1) (P r2) pairW pairW, hHist r1, hHist r2, hHist (r3Of r1 r2),
      listConv_eq_sparseConv 72 _ _ (by simp [dualPairHist, histList]),
      listConv_eq_sparseConv 72 _ _ (by simp [dualPairHist, histList])]
  rcases exists_finset_of_box dAll fromDualBox toDualBox fromDualBox_toDualBox
    (fun m => inDual m ∧ m ≠ 0) (fun m => qDual2 m ≤ 72) (fun m hm hq => hbox_mem m hm.1 hq)
    with ⟨S, hmem, _⟩
  refine ⟨S, hmem, ?_⟩
  intro n hn
  let T := dAll.filter (fun x => pairW x.2.1.1 + pairW x.2.1.2 + pairW x.2.2 = n)
  have hcard : (S.filter (fun m => (qDual2 m.val).toNat = n)).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun m => toDualBox m.val) ?_ ?_
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_filter] at hm
      have hq : qDual2 m.val ≤ 72 := (hmem m).mp hm.1
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hbox_mem m.val m.property.1 hq, ?_⟩
      rw [← hm.2, qDual2_toNat_eq m.val]
      rfl
    · intro m1 _ m2 _ heq
      apply Subtype.ext
      have := congrArg fromDualBox heq
      rw [fromDualBox_toDualBox, fromDualBox_toDualBox] at this
      exact this
  have hT : T.card = getN totalDualList n := by
    have hbi : T = (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion (fun r =>
        {r} ×ˢ ((tBox r.1 r.2).filter (fun y => pairW y.1.1 + pairW y.1.2 + pairW y.2 = n))) := by
      ext ⟨r, y⟩
      simp only [T, dAll, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨r', hr', hy⟩, hw⟩; exact ⟨r', hr', hy, hw⟩
      · rintro ⟨r', hr', hy, hw⟩; exact ⟨⟨r', hr', hy⟩, hw⟩
    rw [hbi, Finset.card_biUnion]
    · simp only [Finset.card_product, Finset.card_singleton, one_mul, Fintype.sum_prod_type,
        Fin.sum_univ_three]
      have hget : ∀ r1 r2 : Fin 3,
          ((tBox r1 r2).filter (fun y => pairW y.1.1 + pairW y.1.2 + pairW y.2 = n)).card =
          getN (dualTripleHist r1 r2) n := fun r1 r2 => by
        rw [← hhistT r1 r2, hist_getN 72 _ _ hn]
      simp_rw [hget]
      unfold totalDualList dualRowHist listAdd
      simp only [getN_map_range 73 _ (by omega : n < 73)]
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨r, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  omega

private lemma exists_dualSmall :
    ∃ S : Finset {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0},
      (∀ m, m ∈ S ↔ qDual2 m.val ≤ 72) ∧
      (∀ n ≤ 72, (S.filter (fun m => (qDual2 m.val).toNat = n)).card ≤ getN totalDualList n) :=
  exists_dualSmall_gen (fun r => (pairList r).toFinset)
    (fun r a b ha1 ha2 hb1 hb2 h2 h3 => List.mem_toFinset.mpr (mem_pairList ha1 ha2 hb1 hb2 h2 h3))
    (fun r => hist_toFinset 72 (pairList_nodup r) pairW)

private lemma dual_small_sum_le (S : Finset {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0})
    (hmem : ∀ m, m ∈ S ↔ qDual2 m.val ≤ 72)
    (hcard_le : ∀ n ≤ 72, (S.filter (fun m => (qDual2 m.val).toNat = n)).card ≤ getN totalDualList n) :
    (∑ m ∈ S, dualTerm m) ≤ (1403077445361 : ℝ) / 25000000000000 := by
  have h1 := sum_le_of_hist_card S (fun m => (qDual2 m.val).toNat) 72
    (fun m hm => by
      have hq := (hmem m).mp hm
      have hpos := qDual2_pos m.property.2
      omega)
    dualTerm dualShellUB
    (fun m hm => dualTerm_le_shell m ((hmem m).mp hm))
  have h2 : (∑ s ∈ Finset.range 73, ((S.filter (fun m => (qDual2 m.val).toNat = s)).card : ℝ) * dualShellUB s) ≤
      ∑ s ∈ Finset.range 73, (getN totalDualList s : ℝ) * dualShellUB s := by
    apply Finset.sum_le_sum
    intro s hs
    rw [Finset.mem_range] at hs
    have hub_nn : 0 ≤ dualShellUB s := by
      unfold dualShellUB
      split <;> norm_num
    have hcard := hcard_le s (by omega)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hub_nn
  have h3 : (∑ s ∈ Finset.range 73, (getN totalDualList s : ℝ) * dualShellUB s) = (1403077445361 : ℝ) / 25000000000000 := by
    have hsub : ({8, 12, 20, 24, 32, 36, 44, 48, 56, 60, 68, 72} : Finset ℕ) ⊆ Finset.range 73 := by decide
    rw [← Finset.sum_subset hsub (fun s _ hs => by
      have h0 : dualShellUB s = 0 := by
        unfold dualShellUB
        split <;> simp_all
      rw [h0, mul_zero])]
    have hc8 : getN totalDualList 8 = 54 := by rw [totalDualList_eq]; rfl
    have hc12 : getN totalDualList 12 = 72 := by rw [totalDualList_eq]; rfl
    have hc20 : getN totalDualList 20 = 432 := by rw [totalDualList_eq]; rfl
    have hc24 : getN totalDualList 24 = 270 := by rw [totalDualList_eq]; rfl
    have hc32 : getN totalDualList 32 = 918 := by rw [totalDualList_eq]; rfl
    have hc36 : getN totalDualList 36 = 720 := by rw [totalDualList_eq]; rfl
    have hc44 : getN totalDualList 44 = 2160 := by rw [totalDualList_eq]; rfl
    have hc48 : getN totalDualList 48 = 936 := by rw [totalDualList_eq]; rfl
    have hc56 : getN totalDualList 56 = 2700 := by rw [totalDualList_eq]; rfl
    have hc60 : getN totalDualList 60 = 2160 := by rw [totalDualList_eq]; rfl
    have hc68 : getN totalDualList 68 = 5184 := by rw [totalDualList_eq]; rfl
    have hc72 : getN totalDualList 72 = 2214 := by rw [totalDualList_eq]; rfl
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hc8, hc12, hc20, hc24, hc32, hc36, hc44, hc48, hc56, hc60, hc68, hc72]
    norm_num [dualShellUB]
  linarith


-- Section 6: 1D shifted Gaussian tail bound, 6D primal/dual tails, and final energy bound

private lemma tsum_le_finset_add_tail {α : Type*} [DecidableEq α] {f g : α → ℝ}
    (hf : Summable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hg : Summable g) (hg_nn : ∀ x, 0 ≤ g x)
    (S : Finset α) (htail : ∀ x, x ∉ S → f x ≤ g x) :
    (∑' x, f x) ≤ (∑ x ∈ S, f x) + ∑' x, g x := by
  have h1 : Summable (fun x => if x ∈ S then f x else 0) :=
    Summable.of_nonneg_of_le (fun x => by split_ifs; exact hf_nn x; exact le_rfl)
      (fun x => by split_ifs; exact le_rfl; exact hf_nn x) hf
  have h2 : Summable (fun x => if x ∈ S then 0 else f x) :=
    Summable.of_nonneg_of_le (fun x => by split_ifs; exact le_rfl; exact hf_nn x)
      (fun x => by split_ifs; exact hf_nn x; exact le_rfl) hf
  have hadd : (∑' x, f x) = (∑' x, if x ∈ S then f x else 0) + ∑' x, if x ∈ S then 0 else f x := by
    rw [← h1.tsum_add h2]
    congr 1; ext x; split_ifs <;> ring
  have hfin : (∑' x, if x ∈ S then f x else 0) = ∑ x ∈ S, f x := by
    rw [tsum_eq_sum (s := S) (fun x hx => by simp [hx])]
    apply Finset.sum_congr rfl; intro x hx; simp [hx]
  rw [hadd, hfin]
  exact add_le_add le_rfl (h2.tsum_le_tsum (fun x => by split_ifs with hx; exact hg_nn x; exact htail x hx) hg)

private lemma tsum_subtype_le_full {α : Type*} (p : α → Prop) [DecidablePred p]
    {f : α → ℝ} (hf : Summable f) (hf_nn : ∀ x, 0 ≤ f x) :
    (∑' x : {x : α // p x}, f x.val) ≤ ∑' x : α, f x := by
  change (∑' x : ↑{x : α | p x}, f x.val) ≤ _
  rw [tsum_subtype {x : α | p x} f]
  have hind : Summable ({x : α | p x}.indicator f) :=
    Summable.of_nonneg_of_le
      (fun x => Set.indicator_nonneg (fun y _ => hf_nn y) x)
      (fun x => Set.indicator_le_self' (fun y _ => hf_nn y) x) hf
  exact hind.tsum_le_tsum (fun x => Set.indicator_le_self' (fun y _ => hf_nn y) x) hf

private lemma tsum_fin6_prod_real (f : Fin 6 → ℤ → ℝ)
    (hf_nn : ∀ i k, 0 ≤ f i k) (hf : ∀ i, Summable (f i)) :
    (∑' k : Fin 6 → ℤ, f 0 (k 0) * f 1 (k 1) * f 2 (k 2) * f 3 (k 3) * f 4 (k 4) * f 5 (k 5)) =
    (∑' k, f 0 k) * (∑' k, f 1 k) * (∑' k, f 2 k) * (∑' k, f 3 k) * (∑' k, f 4 k) * (∑' k, f 5 k) := by
  have hC := tsum_fin6_prod_complex (fun i k => ((f i k : ℝ) : ℂ)) (fun i => by
    refine (hf i).congr fun k => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hf_nn i k)])
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_tsum] using hC

private lemma tsum_int_split {g : ℤ → ℝ} (hg : Summable g) :
    (∑' k : ℤ, g k) = (∑' n : ℕ, g (n : ℤ)) + ∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ)) := by
  have h1 : Summable (fun k : ℤ => if 0 ≤ k then g k else 0) := by
    refine Summable.of_norm_bounded (g := fun k => ‖g k‖) hg.norm fun k => ?_
    split_ifs <;> simp
  have h2 : Summable (fun k : ℤ => if 0 ≤ k then 0 else g k) := by
    refine Summable.of_norm_bounded (g := fun k => ‖g k‖) hg.norm fun k => ?_
    split_ifs <;> simp
  have hadd : (∑' k : ℤ, g k) =
      (∑' k : ℤ, if 0 ≤ k then g k else 0) + ∑' k : ℤ, if 0 ≤ k then 0 else g k := by
    rw [← h1.tsum_add h2]
    congr 1; ext k; split_ifs <;> ring
  rw [hadd]
  congr 1
  · let ePos : ℕ ≃ ↑{k : ℤ | 0 ≤ k} :=
      { toFun := fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩
        invFun := fun k => k.val.toNat
        left_inv := fun n => Int.toNat_natCast n
        right_inv := fun k => Subtype.ext (Int.toNat_of_nonneg k.property) }
    have hsub := tsum_subtype {k : ℤ | 0 ≤ k} g
    have he := ePos.tsum_eq (fun x : ↑{k : ℤ | 0 ≤ k} => g x.val)
    have hind : (∑' k : ℤ, if 0 ≤ k then g k else 0) = ∑' k : ℤ, {k : ℤ | 0 ≤ k}.indicator g k := by
      congr 1; ext k; by_cases hk : 0 ≤ k <;> simp [Set.indicator, hk]
    exact hind.trans (hsub.symm.trans he.symm)
  · let eNeg : ℕ ≃ ↑{k : ℤ | ¬(0 ≤ k)} :=
      { toFun := fun n => ⟨-((n + 1 : ℕ) : ℤ), by show ¬(0 ≤ -((n + 1 : ℕ) : ℤ)); omega⟩
        invFun := fun k => (-k.val - 1).toNat
        left_inv := fun n => by
          dsimp only
          simp only [neg_neg, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Int.toNat_natCast]
        right_inv := fun k => Subtype.ext (by
          have hk : ¬(0 ≤ k.val) := k.property
          dsimp only; omega) }
    have hsub := tsum_subtype {k : ℤ | ¬(0 ≤ k)} g
    have he := eNeg.tsum_eq (fun x : ↑{k : ℤ | ¬(0 ≤ k)} => g x.val)
    have hind : (∑' k : ℤ, if 0 ≤ k then 0 else g k) = ∑' k : ℤ, {k : ℤ | ¬(0 ≤ k)}.indicator g k := by
      congr 1; ext k; by_cases hk : 0 ≤ k <;> simp [Set.indicator, hk]
    exact hind.trans (hsub.symm.trans he.symm)

private lemma tsum_exp_neg_sq_shift_le {α : ℝ} (hα : 0 < α) (r : ℝ) :
    (∑' k : ℤ, Real.exp (-α * ((k : ℝ) + r) ^ 2)) ≤ 2 + 2 / α := by
  let k0 : ℤ := Int.floor (-r)
  have hk0_le : (k0 : ℝ) ≤ -r := Int.floor_le (-r)
  have hk0_lt : -r < (k0 : ℝ) + 1 := Int.lt_floor_add_one (-r)
  set r' : ℝ := (k0 : ℝ) + r
  have hr'_le : r' ≤ 0 := by linarith
  have hr'_gt : -1 < r' := by linarith
  have hshift : (∑' k : ℤ, Real.exp (-α * ((k : ℝ) + r) ^ 2)) =
      ∑' k : ℤ, Real.exp (-α * ((k : ℝ) + r') ^ 2) := by
    rw [← (Equiv.addRight k0).tsum_eq]
    congr 1; ext k
    simp only [Equiv.coe_addRight, Int.cast_add]
    congr 2; dsimp only [r']; ring
  rw [hshift, tsum_int_split (summable_exp_neg_sq_shift hα r')]
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hge_nn : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hgeom : Summable (fun n : ℕ => (Real.exp (-α)) ^ n) :=
    summable_geometric_of_lt_one hge_nn hlt
  have hpos_sum : (∑' n : ℕ, Real.exp (-α * (((n : ℤ) : ℝ) + r') ^ 2)) ≤
      1 + (1 - Real.exp (-α))⁻¹ := by
    have hsn : Summable (fun n : ℕ => Real.exp (-α * (((n : ℤ) : ℝ) + r') ^ 2)) := by
      simpa using summable_exp_neg_sq_shift_nat hα r'
    rw [hsn.tsum_eq_zero_add]
    have h0 : Real.exp (-α * ((((0 : ℕ) : ℤ) : ℝ) + r') ^ 2) ≤ 1 := by
      simp only [Nat.cast_zero, Int.cast_zero, zero_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r'])
    have htail_sum : Summable (fun n : ℕ => Real.exp (-α * ((((n + 1 : ℕ) : ℤ) : ℝ) + r') ^ 2)) :=
      hsn.comp_injective Nat.succ_injective
    have htail : (∑' n : ℕ, Real.exp (-α * ((((n + 1 : ℕ) : ℤ) : ℝ) + r') ^ 2)) ≤
        ∑' n : ℕ, (Real.exp (-α)) ^ n := by
      refine htail_sum.tsum_le_tsum (fun n => ?_) hgeom
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hn : (n : ℝ) ≤ (n : ℝ) + 1 + r' := by linarith
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : (n : ℝ) ≤ ((n : ℝ) + 1 + r') ^ 2 := by
        cases n with
        | zero => simp; exact sq_nonneg _
        | succ m =>
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
      have hcast : ((((n + 1 : ℕ) : ℤ) : ℝ) + r') = (n : ℝ) + 1 + r' := by push_cast; ring
      rw [hcast]
      nlinarith
    rw [tsum_geometric_of_lt_one hge_nn hlt] at htail
    exact add_le_add h0 htail
  have hneg_sum : (∑' n : ℕ, Real.exp (-α * (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + r') ^ 2)) ≤
      Real.exp (-α) * (1 - Real.exp (-α))⁻¹ := by
    have hsn : Summable (fun n : ℕ => Real.exp (-α * (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + r') ^ 2)) := by
      refine (summable_exp_neg_sq_shift_nat hα (-r')).comp_injective Nat.succ_injective |>.congr fun n => ?_
      dsimp only [Function.comp_def]; congr 1; push_cast; ring
    have hle : (∑' n : ℕ, Real.exp (-α * (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + r') ^ 2)) ≤
        ∑' n : ℕ, Real.exp (-α) * (Real.exp (-α)) ^ n := by
      refine hsn.tsum_le_tsum (fun n => ?_) (hgeom.mul_left _)
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hcast : (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) + r') = -((n : ℝ) + 1) + r' := by push_cast; ring
      rw [hcast]
      have hsq : (n : ℝ) + 1 ≤ (-((n : ℝ) + 1) + r') ^ 2 := by nlinarith
      nlinarith
    rw [tsum_mul_left, tsum_geometric_of_lt_one hge_nn hlt] at hle
    exact hle
  have hexp_ge : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have hexp_sub : α ≤ Real.exp α - 1 := by linarith
  have hexp_sub_pos : 0 < Real.exp α - 1 := by linarith
  have hinv_le : (Real.exp α - 1)⁻¹ ≤ α⁻¹ := inv_anti₀ hα hexp_sub
  have hid1 : (1 - Real.exp (-α))⁻¹ = 1 + (Real.exp α - 1)⁻¹ := by
    rw [Real.exp_neg]
    have h1 : Real.exp α ≠ 0 := (Real.exp_pos α).ne'
    have h2 : Real.exp α - 1 ≠ 0 := hexp_sub_pos.ne'
    field_simp [h1, h2]
    ring
  have hid2 : Real.exp (-α) * (1 - Real.exp (-α))⁻¹ = (Real.exp α - 1)⁻¹ := by
    rw [Real.exp_neg]
    have h1 : Real.exp α ≠ 0 := (Real.exp_pos α).ne'
    have h2 : Real.exp α - 1 ≠ 0 := hexp_sub_pos.ne'
    field_simp [h1, h2]
  rw [hid1] at hpos_sum
  rw [hid2] at hneg_sum
  rw [div_eq_mul_inv]
  linarith

private lemma primal_tail_sum_le :
    (∑' v : {v : Fin 6 → ℤ // v ≠ 0},
      Real.exp (-35) * Real.exp (-Real.pi * (b⁻¹ * (1 / 4)) * (q v.val : ℝ))) ≤
    (1 : ℝ) / 1000000000 := by
  have hq4 : (0 : ℝ) < 1 / 4 := by norm_num
  have hsum_full := summable_primal_theta hq4
  rw [tsum_mul_left]
  have hsub := tsum_subtype_le_full (fun v : Fin 6 → ℤ => v ≠ 0) hsum_full (fun _ => (Real.exp_pos _).le)
  have hfull_le : (∑' v : Fin 6 → ℤ, Real.exp (-Real.pi * (b⁻¹ * (1 / 4)) * (q v : ℝ))) ≤
      24 * (4 : ℝ) ^ 6 := by
    rw [← ePrimal.tsum_eq]
    have hsum_p : Summable (fun p : Coset × (Fin 6 → ℤ) =>
        Real.exp (-Real.pi * (b⁻¹ * (1 / 4)) * (q (ePrimal p) : ℝ))) :=
      ePrimal.summable_iff.mpr hsum_full
    rw [Summable.tsum_prod' hsum_p (fun c => hsum_p.comp_injective (Prod.mk_right_injective c)),
      tsum_fintype]
    have hcoset : ∀ c : Coset,
        (∑' k : Fin 6 → ℤ, Real.exp (-Real.pi * (b⁻¹ * (1 / 4)) * (q (ePrimal (c, k)) : ℝ))) ≤
        (4 : ℝ) ^ 6 := by
      intro c
      let f : Fin 6 → ℤ → ℝ := fun i k =>
        Real.exp (-(Real.pi * (scaleA i * (b⁻¹ * (1 / 4)))) * ((k : ℝ) + shiftR c i) ^ 2)
      have hf : ∀ i : Fin 6, Summable (f i) := fun i => by
        have hA : 0 < scaleA i := by fin_cases i <;> norm_num [scaleA]
        exact summable_exp_neg_sq_shift (mul_pos Real.pi_pos (mul_pos hA (mul_pos (inv_pos.mpr b_pos) hq4))) (shiftR c i)
      have heq : (∑' k : Fin 6 → ℤ, Real.exp (-Real.pi * (b⁻¹ * (1 / 4)) * (q (ePrimal (c, k)) : ℝ))) =
          ∑' k : Fin 6 → ℤ, f 0 (k 0) * f 1 (k 1) * f 2 (k 2) * f 3 (k 3) * f 4 (k 4) * f 5 (k 5) := by
        congr 1; ext k
        rw [ePrimal_apply, q_primalFwd]
        dsimp only [f]
        rw [scaleA_0, scaleA_1, scaleA_2, scaleA_3, scaleA_4, scaleA_5,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [heq, tsum_fin6_prod_real f (fun _ _ => (Real.exp_pos _).le) hf]
      have h1d : ∀ i : Fin 6, (∑' k : ℤ, f i k) ≤ 4 := fun i => by
        have hA : (2 : ℝ) ≤ scaleA i := by fin_cases i <;> norm_num [scaleA]
        have hα_pos : 0 < Real.pi * (scaleA i * (b⁻¹ * (1 / 4))) := by
          have : 0 < b⁻¹ := inv_pos.mpr b_pos
          have : 0 < Real.pi := Real.pi_pos
          positivity
        have hα_gt : (1 : ℝ) < Real.pi * (scaleA i * (b⁻¹ * (1 / 4))) := by
          have hb_inv : ((1200936956 : ℝ) / 1000000000)⁻¹ < b⁻¹ := inv_strictAnti₀ b_pos b_lt_hi
          have hpi := pi_gt_lo
          have h1 : (1 : ℝ) < Real.pi * (2 * (b⁻¹ * (1 / 4))) := by nlinarith
          have h2 : Real.pi * (2 * (b⁻¹ * (1 / 4))) ≤ Real.pi * (scaleA i * (b⁻¹ * (1 / 4))) := by
            have : 0 ≤ Real.pi * (b⁻¹ * (1 / 4)) := by positivity
            nlinarith
          linarith
        have hle := tsum_exp_neg_sq_shift_le hα_pos (shiftR c i)
        have hdiv : 2 / (Real.pi * (scaleA i * (b⁻¹ * (1 / 4)))) < 2 := by
          rw [div_lt_iff₀ hα_pos]; linarith
        linarith
      have hnn : ∀ i : Fin 6, 0 ≤ ∑' k : ℤ, f i k := fun i => tsum_nonneg fun _ => (Real.exp_pos _).le
      have h01 : (∑' k, f 0 k) * (∑' k, f 1 k) ≤ 4 * 4 := mul_le_mul (h1d 0) (h1d 1) (hnn 1) (by norm_num)
      have h02 : (∑' k, f 0 k) * (∑' k, f 1 k) * (∑' k, f 2 k) ≤ 4 * 4 * 4 :=
        mul_le_mul h01 (h1d 2) (hnn 2) (by norm_num)
      have h03 : (∑' k, f 0 k) * (∑' k, f 1 k) * (∑' k, f 2 k) * (∑' k, f 3 k) ≤ 4 * 4 * 4 * 4 :=
        mul_le_mul h02 (h1d 3) (hnn 3) (by norm_num)
      have h04 : (∑' k, f 0 k) * (∑' k, f 1 k) * (∑' k, f 2 k) * (∑' k, f 3 k) * (∑' k, f 4 k) ≤
          4 * 4 * 4 * 4 * 4 := mul_le_mul h03 (h1d 4) (hnn 4) (by norm_num)
      have h05 := mul_le_mul h04 (h1d 5) (hnn 5) (by norm_num)
      linarith [show (4 : ℝ) * 4 * 4 * 4 * 4 * 4 = (4 : ℝ) ^ 6 by norm_num]
    calc (Finset.univ.sum fun c : Coset =>
            ∑' k : Fin 6 → ℤ, Real.exp (-Real.pi * (b⁻¹ * (1 / 4)) * (q (ePrimal (c, k)) : ℝ)))
        ≤ Finset.univ.sum fun _c : Coset => (4 : ℝ) ^ 6 := Finset.sum_le_sum fun c _ => hcoset c
      _ = (Fintype.card Coset : ℝ) * (4 : ℝ) ^ 6 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 24 * (4 : ℝ) ^ 6 := by
          have hcard : Fintype.card Coset = 24 := by simp [Coset]
          rw [hcard]; norm_num
  have hexp35 : Real.exp (-35) ≤ (1 : ℝ) / 100000000000000 :=
    le_trans exp_tail_35 (by norm_num)
  have hsum_nn : 0 ≤ ∑' v : {v : Fin 6 → ℤ // v ≠ 0},
      Real.exp (-Real.pi * (b⁻¹ * (1 / 4)) * (q v.val : ℝ)) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  calc Real.exp (-35) * ∑' v : {v : Fin 6 → ℤ // v ≠ 0},
          Real.exp (-Real.pi * (b⁻¹ * (1 / 4)) * (q v.val : ℝ))
      ≤ ((1 : ℝ) / 100000000000000) * (24 * (4 : ℝ) ^ 6) :=
        mul_le_mul hexp35 (le_trans hsub hfull_le) hsum_nn (by norm_num)
    _ ≤ (1 : ℝ) / 1000000000 := by norm_num

private lemma dual_tail_sum_le :
    (∑' m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0},
      Real.exp (-34) * Real.exp (-Real.pi * (b * (4 : ℝ)⁻¹) * ((qDual2 m.val : ℝ) / 6))) ≤
    (1 : ℝ) / 100000000 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hsum_full := summable_dual_theta h4
  rw [tsum_mul_left]
  have hsub := tsum_subtype_le_full (fun m : Fin 6 → ℤ => inDual m ∧ m ≠ 0) hsum_full
    (fun _ => (Real.exp_pos _).le)
  have hfull_le : (∑' m : Fin 6 → ℤ, Real.exp (-Real.pi * (b * (4 : ℝ)⁻¹) * ((qDual2 m : ℝ) / 6))) ≤
      (7 : ℝ) ^ 3 * (16 : ℝ) ^ 3 := by
    let f : Fin 6 → ℤ → ℝ := fun i k =>
      Real.exp (-(Real.pi * ((b * (4 : ℝ)⁻¹) / scaleA i)) * ((k : ℝ) + 0) ^ 2)
    have hf : ∀ i : Fin 6, Summable (f i) := fun i => by
      have hA : 0 < scaleA i := by fin_cases i <;> norm_num [scaleA]
      exact summable_exp_neg_sq_shift (mul_pos Real.pi_pos (div_pos (mul_pos b_pos (by positivity)) hA)) 0
    have heq : (∑' m : Fin 6 → ℤ, Real.exp (-Real.pi * (b * (4 : ℝ)⁻¹) * ((qDual2 m : ℝ) / 6))) =
        ∑' m : Fin 6 → ℤ, f 0 (m 0) * f 1 (m 1) * f 2 (m 2) * f 3 (m 3) * f 4 (m 4) * f 5 (m 5) := by
      congr 1; ext m
      dsimp only [f]
      rw [scaleA_0, scaleA_1, scaleA_2, scaleA_3, scaleA_4, scaleA_5,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      unfold qDual2; push_cast
      congr 1; ring
    rw [heq, tsum_fin6_prod_real f (fun _ _ => (Real.exp_pos _).le) hf]
    have h2_le : ∀ i : Fin 6, scaleA i = 2 → (∑' k : ℤ, f i k) ≤ 7 := fun i hi => by
      have hα_pos : 0 < Real.pi * ((b * (4 : ℝ)⁻¹) / scaleA i) := by
        rw [hi]; have := Real.pi_pos; have := b_pos; positivity
      have hα_gt : (2 : ℝ) / 5 < Real.pi * ((b * (4 : ℝ)⁻¹) / scaleA i) := by
        rw [hi]; have := b_gt_lo; have := pi_gt_lo; nlinarith
      have hle := tsum_exp_neg_sq_shift_le hα_pos 0
      have hdiv : 2 / (Real.pi * ((b * (4 : ℝ)⁻¹) / scaleA i)) < 5 := by
        rw [div_lt_iff₀ hα_pos]; linarith
      dsimp only [f]
      linarith
    have h6_le : ∀ i : Fin 6, scaleA i = 6 → (∑' k : ℤ, f i k) ≤ 16 := fun i hi => by
      have hα_pos : 0 < Real.pi * ((b * (4 : ℝ)⁻¹) / scaleA i) := by
        rw [hi]; have := Real.pi_pos; have := b_pos; positivity
      have hα_gt : (1 : ℝ) / 7 < Real.pi * ((b * (4 : ℝ)⁻¹) / scaleA i) := by
        rw [hi]; have := b_gt_lo; have := pi_gt_lo; nlinarith
      have hle := tsum_exp_neg_sq_shift_le hα_pos 0
      have hdiv : 2 / (Real.pi * ((b * (4 : ℝ)⁻¹) / scaleA i)) < 14 := by
        rw [div_lt_iff₀ hα_pos]; linarith
      dsimp only [f]
      linarith
    have hnn : ∀ i : Fin 6, 0 ≤ ∑' k : ℤ, f i k := fun i => tsum_nonneg fun _ => (Real.exp_pos _).le
    have h01 : (∑' k, f 0 k) * (∑' k, f 1 k) ≤ 7 * 16 :=
      mul_le_mul (h2_le 0 scaleA_0) (h6_le 1 scaleA_1) (hnn 1) (by norm_num)
    have h02 : (∑' k, f 0 k) * (∑' k, f 1 k) * (∑' k, f 2 k) ≤ 7 * 16 * 16 :=
      mul_le_mul h01 (h6_le 2 scaleA_2) (hnn 2) (by norm_num)
    have h03 : (∑' k, f 0 k) * (∑' k, f 1 k) * (∑' k, f 2 k) * (∑' k, f 3 k) ≤ 7 * 16 * 16 * 16 :=
      mul_le_mul h02 (h6_le 3 scaleA_3) (hnn 3) (by norm_num)
    have h04 : (∑' k, f 0 k) * (∑' k, f 1 k) * (∑' k, f 2 k) * (∑' k, f 3 k) * (∑' k, f 4 k) ≤
        7 * 16 * 16 * 16 * 7 := mul_le_mul h03 (h2_le 4 scaleA_4) (hnn 4) (by norm_num)
    have h05 := mul_le_mul h04 (h2_le 5 scaleA_5) (hnn 5) (by norm_num)
    linarith [show (7 : ℝ) * 16 * 16 * 16 * 7 * 7 = (7 : ℝ) ^ 3 * (16 : ℝ) ^ 3 by norm_num]
  have hexp34 : Real.exp (-34) ≤ (2 : ℝ) / 1000000000000000 :=
    le_trans exp_tail_34 (by norm_num)
  have hsum_nn : 0 ≤ ∑' m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0},
      Real.exp (-Real.pi * (b * (4 : ℝ)⁻¹) * ((qDual2 m.val : ℝ) / 6)) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  calc Real.exp (-34) * ∑' m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0},
          Real.exp (-Real.pi * (b * (4 : ℝ)⁻¹) * ((qDual2 m.val : ℝ) / 6))
      ≤ ((2 : ℝ) / 1000000000000000) * ((7 : ℝ) ^ 3 * (16 : ℝ) ^ 3) :=
        mul_le_mul hexp34 (le_trans hsub hfull_le) hsum_nn (by norm_num)
    _ ≤ (1 : ℝ) / 100000000 := by norm_num

private lemma tsum_primalTerm_le : tsum primalTerm ≤ (6794902328423 : ℝ) / 50000000000000 := by
  rcases exists_primalSmall with ⟨S, hmem, hcard_le⟩
  have hq4 : (0 : ℝ) < 1 / 4 := by norm_num
  have hg : Summable (fun v : {v : Fin 6 → ℤ // v ≠ 0} =>
      Real.exp (-35) * Real.exp (-Real.pi * (b⁻¹ * (1 / 4)) * (q v.val : ℝ))) :=
    ((summable_primal_theta hq4).subtype _).mul_left (Real.exp (-35))
  have hsplit := tsum_le_finset_add_tail summable_primalTerm primalTerm_nonneg hg
    (fun _ => by positivity) S (fun v hv => by
      have hgt : 16 < q v.val := by
        by_contra hle; push Not at hle; exact hv ((hmem v).mpr hle)
      rcases q_even v.val with ⟨k, hk⟩
      have hq18 : (18 : ℝ) ≤ (q v.val : ℝ) := by exact_mod_cast (show (18 : ℤ) ≤ q v.val by omega)
      have hb_inv : ((1200936956 : ℝ) / 1000000000)⁻¹ < b⁻¹ := inv_strictAnti₀ b_pos b_lt_hi
      have hpi := pi_gt_lo
      unfold primalTerm; dsimp only
      set c := Real.pi * b⁻¹ * (q v.val : ℝ)
      have hc4 : (4 : ℝ) ≤ c := by
        have h1 : (2 : ℝ) < Real.pi * b⁻¹ := by nlinarith
        nlinarith
      have hc_pos : 0 < c := by linarith
      have hpoly : c ^ 3 + 3 * c ^ 2 + 6 * c + 6 ≤ c ^ 4 := by
        have h2 : 4 * c ≤ c ^ 2 := by nlinarith
        have h3 : 4 * c ^ 2 ≤ c ^ 3 := by nlinarith
        have h4 : 4 * c ^ 3 ≤ c ^ 4 := by nlinarith
        nlinarith
      have h1 : Real.exp (-c) * (c ^ 3 + 3 * c ^ 2 + 6 * c + 6) / c ^ 4 ≤ Real.exp (-c) := by
        rw [div_le_iff₀ (pow_pos hc_pos 4)]
        exact mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
      have h35 : (35 : ℝ) ≤ (3 / 4) * c := by
        have h1' : (26 : ℝ) / 10 < Real.pi * b⁻¹ := by nlinarith
        nlinarith
      have h2 : Real.exp (-c) ≤ Real.exp (-35) * Real.exp (-Real.pi * (b⁻¹ * (1 / 4)) * (q v.val : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have : -Real.pi * (b⁻¹ * (1 / 4)) * (q v.val : ℝ) = -(1 / 4) * c := by dsimp only [c]; ring
        linarith
      linarith)
  have hsm := primal_small_sum_le S hmem hcard_le
  have htl := primal_tail_sum_le
  linarith

private lemma tsum_dualTerm_le : tsum dualTerm ≤ (1403077695361 : ℝ) / 25000000000000 := by
  rcases exists_dualSmall with ⟨S, hmem, hcard_le⟩
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hg : Summable (fun m : {m : Fin 6 → ℤ // inDual m ∧ m ≠ 0} =>
      Real.exp (-34) * Real.exp (-Real.pi * (b * (4 : ℝ)⁻¹) * ((qDual2 m.val : ℝ) / 6))) :=
    ((summable_dual_theta h4).subtype _).mul_left (Real.exp (-34))
  have hsplit := tsum_le_finset_add_tail summable_dualTerm dualTerm_nonneg hg
    (fun _ => by positivity) S (fun m hm => by
      have hgt : 72 < qDual2 m.val := by
        by_contra hle; push Not at hle; exact hm ((hmem m).mpr hle)
      rcases qDual2_even m.property.1 with ⟨k, hk⟩
      have hq74 : (74 : ℝ) ≤ (qDual2 m.val : ℝ) := by exact_mod_cast (show (74 : ℤ) ≤ qDual2 m.val by omega)
      have hb := b_gt_lo
      have hpi := pi_gt_lo
      have h1 := dualTerm_le_exp m
      have h34 : (34 : ℝ) ≤ (3 / 4) * (Real.pi * b * ((qDual2 m.val : ℝ) / 6)) := by
        have hpb : (377 : ℝ) / 100 < Real.pi * b := by nlinarith
        nlinarith
      have h2 : Real.exp (-Real.pi * b * ((qDual2 m.val : ℝ) / 6)) ≤
          Real.exp (-34) * Real.exp (-Real.pi * (b * (4 : ℝ)⁻¹) * ((qDual2 m.val : ℝ) / 6)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      linarith)
  have hsm := dual_small_sum_le S hmem hcard_le
  have htl := dual_tail_sum_le
  linarith

theorem energy_lt : tsum energy < 15293571 / 1000000 := by
  rw [energy_mellin_split.2]
  have hp := tsum_primalTerm_le
  have hd := tsum_dualTerm_le
  have hpi := pi_lt_hi
  have hpi4 : Real.pi ^ 4 / 6 < ((3141592654 : ℝ) / 1000000000) ^ 4 / 6 := by
    have hpow : Real.pi ^ 4 < ((3141592654 : ℝ) / 1000000000) ^ 4 :=
      pow_lt_pow_left₀ hpi Real.pi_pos.le (by norm_num)
    linarith
  have hsum_le : (3 / 4 : ℝ) + tsum primalTerm + tsum dualTerm ≤
      (3 / 4 : ℝ) + (6794902328423 : ℝ) / 50000000000000 + (1403077695361 : ℝ) / 25000000000000 := by linarith
  have hsum_nn : 0 ≤ (3 / 4 : ℝ) + tsum primalTerm + tsum dualTerm := by
    have h1 : 0 ≤ tsum primalTerm := tsum_nonneg primalTerm_nonneg
    have h2 : 0 ≤ tsum dualTerm := tsum_nonneg dualTerm_nonneg
    linarith
  have hprod : (Real.pi ^ 4 / 6) * ((3 / 4 : ℝ) + tsum primalTerm + tsum dualTerm) <
      (((3141592654 : ℝ) / 1000000000) ^ 4 / 6) *
        ((3 / 4 : ℝ) + (6794902328423 : ℝ) / 50000000000000 + (1403077695361 : ℝ) / 25000000000000) := by
    have h1 : (Real.pi ^ 4 / 6) * ((3 / 4 : ℝ) + tsum primalTerm + tsum dualTerm) ≤
        (Real.pi ^ 4 / 6) * ((3 / 4 : ℝ) + (6794902328423 : ℝ) / 50000000000000 + (1403077695361 : ℝ) / 25000000000000) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have h2 : (Real.pi ^ 4 / 6) * ((3 / 4 : ℝ) + (6794902328423 : ℝ) / 50000000000000 + (1403077695361 : ℝ) / 25000000000000) <
        (((3141592654 : ℝ) / 1000000000) ^ 4 / 6) *
          ((3 / 4 : ℝ) + (6794902328423 : ℝ) / 50000000000000 + (1403077695361 : ℝ) / 25000000000000) :=
      mul_lt_mul_of_pos_right hpi4 (by norm_num)
    linarith
  have hfin : (((3141592654 : ℝ) / 1000000000) ^ 4 / 6) *
      ((3 / 4 : ℝ) + (6794902328423 : ℝ) / 50000000000000 + (1403077695361 : ℝ) / 25000000000000) < 15293571 / 1000000 := by
    norm_num
  linarith

end LaguerreM6Part3Bound
