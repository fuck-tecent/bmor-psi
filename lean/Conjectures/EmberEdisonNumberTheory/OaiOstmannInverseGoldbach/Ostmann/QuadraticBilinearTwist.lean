import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AllKernelSplitMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCollision
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallKernelEnvelope
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PopulatedKernelSelection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallMomentError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticUnitRoot
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCorrectionCutoffGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticLogFourierEnvelope

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelAnalyticParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem exists_kernel_size_exponent (Cz : ℝ) (hCz : 5 ≤ Cz) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧ 4 * Cz * η = 1 / 40000 := by
  have hp : 0 < Cz := by linarith
  refine ⟨1 / (160000 * Cz), by positivity, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 160000 * Cz)).mpr
    nlinarith
  · field_simp
    ring

theorem kernel_sqrt_error_absorption (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hsize : (40000 * K) ^ 2 ≤ L) : K * Real.sqrt L ≤ L / 40000 := by
  have hroot : 40000 * K ≤ Real.sqrt L := (Real.le_sqrt (by positivity) hL).mpr hsize
  have hh := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg L)
  rw [Real.mul_self_sqrt hL] at hh
  nlinarith


theorem page_threshold_siegel_power (L : ℝ) (hL : 0 ≤ L) :
    ((L ^ (100 : ℕ)) : ℝ) ^ (1 / 200 : ℝ) = Real.sqrt L := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  norm_num
  rw [Real.sqrt_eq_rpow]


theorem kernel_zero_error_absorption (Cz η K A H L logQ : ℝ)
    (hCz : 0 ≤ Cz) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hη : 4 * Cz * η ≤ 1 / 40000)
    (hQ : logQ ≤ 2 * η * L + Real.log 20)
    (hKsize : (40000 * K) ^ 2 ≤ L)
    (hconst : 40000 * (2 * Cz * Real.log 20 + H + A + 2) ≤ L) :
    2 * Cz * logQ + K * Real.sqrt L + H + A + 2 ≤ L / 10000 := by
  have hq := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 2 * Cz by positivity)
  have heta := mul_le_mul_of_nonneg_right hη hL
  have hsqrt := kernel_sqrt_error_absorption K L hK hL hKsize
  nlinarith

theorem kernel_divisor_error_absorption (D Y : ℕ) (L : ℝ)
    (hL : 0 < L) (hlarge : (40000 : ℝ) ^ 2 ≤ L)
    (hYlo : Real.sqrt L ≤ Y) (hYhi : (Y : ℝ) ≤ Real.sqrt L + 1)
    (hlogD : Real.log D ≤ L) :
    (Y : ℝ) + Real.log D / Y ≤ L / 10000 := by
  have hr : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hY : (0 : ℝ) < Y := hr.trans_le hYlo
  have hroot : 40000 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) hL.le).mpr hlarge
  have hsquare : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
  have hdiv : Real.log D / Y ≤ Real.sqrt L := by
    apply (div_le_iff₀ hY).mpr
    calc
      Real.log D ≤ L := hlogD
      _ = Real.sqrt L * Real.sqrt L := hsquare.symm
      _ ≤ Real.sqrt L * Y := mul_le_mul_of_nonneg_left hYlo hr.le
  have hprod := mul_le_mul_of_nonneg_right hroot hr.le
  rw [hsquare] at hprod
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelPrimeCutoffs.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def kernelConductorCutoff (η L : ℝ) : ℕ := ⌈4 * Real.exp (2 * η * L)⌉₊
noncomputable def kernelSplitCutoff (η L : ℝ) : ℕ := ⌊Real.exp ((1 / 2 - 5 * η) * L)⌋₊
noncomputable def kernelDivisorCutoff (L : ℝ) : ℕ := ⌈Real.sqrt L⌉₊

theorem kernelConductorCutoff_bounds (η L : ℝ) (hη : 0 ≤ η) (hL : 0 ≤ L) :
    2 ≤ kernelConductorCutoff η L ∧
      2 * η * L ≤ Real.log (4 * (kernelConductorCutoff η L : ℝ)) ∧
      Real.log (4 * (kernelConductorCutoff η L : ℝ)) ≤ 2 * η * L + Real.log 20 := by
  let t := 2 * η * L
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have he1 := Real.one_le_exp ht
  have hc : 4 * Real.exp t ≤ (kernelConductorCutoff η L : ℝ) := Nat.le_ceil _
  have hcl : (kernelConductorCutoff η L : ℝ) < 4 * Real.exp t + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hq : (2 : ℝ) ≤ kernelConductorCutoff η L := by linarith
  have hpos : 0 < 4 * (kernelConductorCutoff η L : ℝ) := by linarith
  refine ⟨by exact_mod_cast hq, ?_, ?_⟩
  · apply (Real.le_log_iff_exp_le hpos).mpr
    change Real.exp t ≤ _
    linarith
  · have he : 4 * (kernelConductorCutoff η L : ℝ) ≤ 20 * Real.exp t := by linarith
    have hl := Real.log_le_log hpos he
    rw [Real.log_mul (by norm_num : (20 : ℝ) ≠ 0) (Real.exp_ne_zero t), Real.log_exp] at hl
    simpa only [t, add_comm] using hl

theorem kernelConductorCutoff_covers (η L : ℝ) (d : ℤ)
    (hd : (d.natAbs : ℝ) ≤ Real.exp (2 * η * L)) :
    4 * d.natAbs ≤ kernelConductorCutoff η L := by
  have hc : 4 * Real.exp (2 * η * L) ≤ (kernelConductorCutoff η L : ℝ) := Nat.le_ceil _
  have hh : (4 : ℝ) * d.natAbs ≤ kernelConductorCutoff η L := by linarith
  exact_mod_cast hh

theorem kernelDivisorCutoff_bounds (L : ℝ) (hL : 0 < L) :
    0 < kernelDivisorCutoff L ∧ Real.sqrt L ≤ kernelDivisorCutoff L ∧
      (kernelDivisorCutoff L : ℝ) ≤ Real.sqrt L + 1 := by
  have hlo : Real.sqrt L ≤ (kernelDivisorCutoff L : ℝ) := Nat.le_ceil _
  have hhi : (kernelDivisorCutoff L : ℝ) < Real.sqrt L + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg L)
  have hp : (0 : ℝ) < kernelDivisorCutoff L := (Real.sqrt_pos.mpr hL).trans_le hlo
  exact ⟨by exact_mod_cast hp, hlo, hhi.le⟩

theorem kernelSplitCutoff_bounds (η L : ℝ) (hη : η ≤ 1 / 1000) (hL : 100 ≤ L) :
    0 < kernelSplitCutoff η L ∧
      (12 / 25 : ℝ) * L ≤ Real.log (kernelSplitCutoff η L : ℝ) := by
  let a := 1 / 2 - 5 * η
  have hL0 : 0 ≤ L := by linarith
  have ha : (99 / 200 : ℝ) ≤ a := by dsimp [a]; linarith
  have haL : (99 / 200 : ℝ) * L ≤ a * L := mul_le_mul_of_nonneg_right ha hL0
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have he2 : (2 : ℝ) ≤ Real.exp (a * L) := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mp
    linarith
  have hf : Real.exp (a * L) < (kernelSplitCutoff η L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf : Real.exp (a * L) / 2 ≤ (kernelSplitCutoff η L : ℝ) := by linarith
  have hp : (0 : ℝ) < kernelSplitCutoff η L :=
    (div_pos (Real.exp_pos _) (by norm_num)).trans_le hhalf
  refine ⟨by exact_mod_cast hp, ?_⟩
  have hl := Real.log_le_log (div_pos (Real.exp_pos (a * L)) (by norm_num)) hhalf
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hl
  linarith

theorem kernelSplitCutoff_log_lower (η L : ℝ) (hη : η ≤ 1 / 1000) (hL : 100 ≤ L) :
    (1 / 2 - 5 * η) * L - 1 ≤ Real.log (kernelSplitCutoff η L : ℝ) := by
  let t := (1 / 2 - 5 * η) * L
  have hηL := mul_le_mul_of_nonneg_right hη (show 0 ≤ L by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have he2 : (2 : ℝ) ≤ Real.exp t := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mp
    dsimp [t]
    linarith
  have hf : Real.exp t < (kernelSplitCutoff η L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf : Real.exp t / 2 ≤ (kernelSplitCutoff η L : ℝ) := by linarith
  have hl := Real.log_le_log (div_pos (Real.exp_pos t) (by norm_num)) hhalf
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hl
  change t - 1 ≤ _
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSplitSupply.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem quadratic_split_supply (P : PublishedProgressionInput)
    (H : PublishedRealZeroInput P) (hSiegel : PublishedSiegelBound) :
    ∃ η L₀ : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧ 0 < L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ (d : ℤ) (D : ℕ),
        Squarefree d.natAbs → d ≠ 0 →
        (d.natAbs : ℝ) ≤ Real.exp (2 * η * L) →
        0 < D → d.natAbs ∣ D → Real.log D ≤ L →
        d ∉ pageKernelExclusion P (kernelConductorCutoff η L) (L ^ (100 : ℕ)) →
        (3 / 100 : ℝ) * L ≤
          ∑ p ∈ (Nat.primesLE (kernelSplitCutoff η L)).filter
            (fun p => ¬p ∣ D ∧ jacobiSym d p = 1), Real.log p / (p : ℝ) := by
  obtain ⟨A, K, C, hA, hK, hC, hmass⟩ :=
    all_kernel_split_prime_mass P H hSiegel (1 / 200) (by norm_num)
  let Cz := zeroComparisonConstant P
  have hCz5 : 5 ≤ Cz := le_max_left _ _
  have hCz : 0 ≤ Cz := by linarith
  obtain ⟨η, hη, hηsmall, hηeq⟩ := exists_kernel_size_exponent Cz hCz5
  let B₀ := 2 * Cz * Real.log 20 + H.errorConstant + A + 2
  let L₀ := max 100 (max (10000 * C) (max ((40000 * K) ^ 2)
    (max (40000 * B₀) (max ((40000 : ℝ) ^ 2)
      (max ((A + H.errorConstant) / η) (20 * Real.log 20))))))
  have hL₀ : 0 < L₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100) (le_max_left _ _)
  refine ⟨η, L₀, hη, hηsmall, hL₀, ?_⟩
  intro L hL d D hsf hd hdsize hD hdD hlogD hout
  have hb : 100 ≤ L ∧ 10000 * C ≤ L ∧ (40000 * K) ^ 2 ≤ L ∧
      40000 * B₀ ≤ L ∧ (40000 : ℝ) ^ 2 ≤ L ∧
      (A + H.errorConstant) / η ≤ L ∧ 20 * Real.log 20 ≤ L := by
    simpa only [L₀, max_le_iff] using hL
  obtain ⟨h100, hCs, hKs, hBs, hLs, hAs, hlogs⟩ := hb
  have hLpos : 0 < L := by linarith
  have hc := kernelConductorCutoff_bounds η L hη.le hLpos.le
  have hq := kernelSplitCutoff_bounds η L hηsmall h100
  have hy := kernelDivisorCutoff_bounds L hLpos
  have hcover := kernelConductorCutoff_covers η L d hdsize
  have hlogpos : 0 < Real.log (4 * (kernelConductorCutoff η L : ℝ)) :=
    lt_of_lt_of_le (by positivity : 0 < 2 * η * L) hc.2.1
  have hsize : 2 * (A + H.errorConstant) ≤
      Real.log (4 * (kernelConductorCutoff η L : ℝ)) := by
    have ha' := (div_le_iff₀ hη).mp hAs
    nlinarith [hc.2.1]
  have hlogupper : Real.log (4 * (kernelConductorCutoff η L : ℝ)) ≤ L / 10 := by
    have heta := mul_le_mul_of_nonneg_right hηsmall hLpos.le
    linarith [hc.2.2]
  have hss : 1 + 10 / L ≤ 1 + 1 / Real.log (4 * (kernelConductorCutoff η L : ℝ)) := by
    have hh : 10 / L ≤ 1 / Real.log (4 * (kernelConductorCutoff η L : ℝ)) :=
      (div_le_div_iff₀ hLpos hlogpos).mpr (by linarith)
    linarith
  have hs : 1 < 1 + 10 / L := by
    have hh : 0 < 10 / L := by positivity
    linarith
  have hs2 : 1 + 10 / L ≤ 2 := by
    have hh : 10 / L ≤ (1 : ℝ) := (div_le_one hLpos).mpr (by linarith)
    linarith
  have hbase := hmass d (kernelConductorCutoff η L) (kernelSplitCutoff η L) D
    (kernelDivisorCutoff L) (L ^ (100 : ℕ)) (1 + 10 / L)
    hsf hd hc.1 hcover hq.1 hD hy.1 hdD (by positivity) hsize hs hs2 hss hout
  have hCsmall : C ≤ L / 10000 := by linarith
  have hBsmall : 2 * Cz * Real.log (4 * (kernelConductorCutoff η L : ℝ)) +
      K * (L ^ (100 : ℕ)) ^ (1 / 200 : ℝ) + H.errorConstant + A + 2 ≤ L / 10000 := by
    rw [page_threshold_siegel_power L hLpos.le]
    apply kernel_zero_error_absorption Cz η K A H.errorConstant L _ hCz hK.le hLpos.le
      hηeq.le hc.2.2 hKs
    exact hBs
  have hEsmall : (kernelDivisorCutoff L : ℝ) + Real.log D / kernelDivisorCutoff L ≤ L / 10000 :=
    kernel_divisor_error_absorption D (kernelDivisorCutoff L) L hLpos hLs hy.2.1 hy.2.2 hlogD
  exact split_prime_mass_of_small_errors d D (kernelSplitCutoff η L) (kernelDivisorCutoff L)
    L C _ hLpos hq.1 hC.le hCsmall hBsmall hEsmall hq.2 hbase

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/RootPopulationBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def naturalRootDiameter (m : ℕ) (L : ℝ) : ℕ :=
  ⌈Real.sqrt ((m : ℝ) * Real.exp L)⌉₊

theorem naturalRootDiameter_bounds (m : ℕ) (L η : ℝ) (hm : 0 < m) (hL : 0 ≤ L)
    (hmupper : (m : ℝ) ≤ Real.exp (η * L)) :
    1 ≤ naturalRootDiameter m L ∧
      Real.sqrt ((m : ℝ) * Real.exp L) ≤ naturalRootDiameter m L ∧
      Real.log (naturalRootDiameter m L : ℝ) ≤ Real.log 2 + (1 + η) * L / 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have he1 := Real.one_le_exp hL
  have hx1 : (1 : ℝ) ≤ (m : ℝ) * Real.exp L := one_le_mul_of_one_le_of_one_le hm1 he1
  have hr1 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.exp L) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx1
  have hroot : Real.sqrt ((m : ℝ) * Real.exp L) ≤ (naturalRootDiameter m L : ℝ) := Nat.le_ceil _
  have hn1 : (1 : ℝ) ≤ naturalRootDiameter m L := hr1.trans hroot
  refine ⟨by exact_mod_cast hn1, hroot, ?_⟩
  have hceil : (naturalRootDiameter m L : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) * Real.exp L) := by
    have hh : (naturalRootDiameter m L : ℝ) < Real.sqrt ((m : ℝ) * Real.exp L) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith
  have hl := Real.log_le_log (show (0 : ℝ) < naturalRootDiameter m L by linarith) hceil
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (by linarith :
    0 < Real.sqrt ((m : ℝ) * Real.exp L))), Real.log_sqrt (by positivity),
    Real.log_mul hm0.ne' (Real.exp_ne_zero _), Real.log_exp] at hl
  have hlogm := (Real.log_le_iff_le_exp hm0).mpr hmupper
  linarith

theorem naturalRootDiameter_dominates (m : ℕ) (L : ℝ) (u : ℤ)
    (hm : 0 < m) (hu : u ≠ 0) :
    Real.sqrt ((m : ℝ) * Real.exp L / |(u : ℝ)|) ≤ naturalRootDiameter m L := by
  have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by
    have hh : (1 : ℝ) ≤ u.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hu
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hh
  have hnon : 0 ≤ (m : ℝ) * Real.exp L := by positivity
  apply le_trans (Real.sqrt_le_sqrt (div_le_self hnon hu1))
  exact Nat.le_ceil _


theorem root_population_collision_budget (m Q a b : ℕ) (L η : ℝ)
    (hm : 0 < m) (hQ : 0 < Q) (hL : 1000 ≤ L) (hη : η ≤ 1 / 1000)
    (hmupper : (m : ℝ) ≤ Real.exp (η * L)) (ha : Q ≤ a) (hb : Q ≤ b) :
    2 * Real.log (naturalRootDiameter m L : ℝ) +
      (1 / (a : ℝ) + 1 / (b : ℝ)) * ∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) ≤
        (101 / 100 : ℝ) * L := by
  have hd := (naturalRootDiameter_bounds m L η hm (by linarith) hmupper).2.2
  have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ
  have haR : (Q : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (Q : ℝ) ≤ b := by exact_mod_cast hb
  have hap : (0 : ℝ) < a := hQp.trans_le haR
  have hbp : (0 : ℝ) < b := hQp.trans_le hbR
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hsum := prime_log_weight_le Q
  have hfirst : (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) / a ≤ Real.log 4 := by
    apply (div_le_iff₀ hap).mpr
    exact hsum.trans (mul_le_mul_of_nonneg_left haR hlog4)
  have hsecond : (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) / b ≤ Real.log 4 := by
    apply (div_le_iff₀ hbp).mpr
    exact hsum.trans (mul_le_mul_of_nonneg_left hbR hlog4)
  have hsampling : (1 / (a : ℝ) + 1 / (b : ℝ)) *
      (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) ≤ 2 * Real.log 4 := by
    calc
      _ = (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) / a +
          (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) / b := by ring
      _ ≤ _ := by linarith
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog4u := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have heta := mul_le_mul_of_nonneg_right hη (show 0 ≤ L by linarith)
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPopulationContradiction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem small_kernel_le_split_cutoff (η L : ℝ) (u : ℤ)
    (hη : η ≤ 1 / 1000) (hL : 0 ≤ L)
    (hu : (u.natAbs : ℝ) ≤ Real.exp (η * L)) :
    u.natAbs ≤ kernelSplitCutoff η L := by
  apply Nat.le_floor
  apply hu.trans
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hη hL
  nlinarith

theorem small_kernel_product_bounds (η L : ℝ) (m : ℕ) (u v : ℤ)
    (hm : 0 < m) (hu : u ≠ 0) (hv : v ≠ 0)
    (hL : 1000 ≤ L) (hη : η ≤ 1 / 1000)
    (hmupper : (m : ℝ) ≤ Real.exp (η * L))
    (huupper : (u.natAbs : ℝ) ≤ Real.exp (η * L))
    (hvupper : (v.natAbs : ℝ) ≤ Real.exp (η * L)) :
    ((u * v).natAbs : ℝ) ≤ Real.exp (2 * η * L) ∧
      0 < 2 * m * u.natAbs * v.natAbs ∧
      (u * v).natAbs ∣ 2 * m * u.natAbs * v.natAbs ∧
      Real.log (2 * m * u.natAbs * v.natAbs : ℕ) ≤ L := by
  have hu0 : 0 < u.natAbs := Int.natAbs_pos.mpr hu
  have hv0 : 0 < v.natAbs := Int.natAbs_pos.mpr hv
  have hp : (u.natAbs : ℝ) * v.natAbs ≤ Real.exp (2 * η * L) := by
    calc
      _ ≤ Real.exp (η * L) * Real.exp (η * L) :=
        mul_le_mul huupper hvupper (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨by simpa only [Int.natAbs_mul, Nat.cast_mul] using hp, by positivity, ?_, ?_⟩
  · rw [Int.natAbs_mul]
    exact ⟨2 * m, by ring⟩
  · have hsize : (2 * m * u.natAbs * v.natAbs : ℕ) ≤ (2 : ℝ) * Real.exp (3 * η * L) := by
      push_cast
      calc
        _ = 2 * ((m : ℝ) * (u.natAbs * v.natAbs)) := by ring
        _ ≤ 2 * (Real.exp (η * L) * Real.exp (2 * η * L)) := by
          gcongr
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hpos : (0 : ℝ) < (2 * m * u.natAbs * v.natAbs : ℕ) := by positivity
    have hl := Real.log_le_log hpos hsize
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hl
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have heta := mul_le_mul_of_nonneg_right hη (show 0 ≤ L by linarith)
    linarith


theorem no_large_nonexceptional_quadratic_populations (P : PublishedProgressionInput)
    (H : PublishedRealZeroInput P) (hSiegel : PublishedSiegelBound)
    (C : ℝ) (hM : MertensLowerBound C) :
    ∃ η L₁ : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧ 0 < L₁ ∧
      ∀ L : ℝ, L₁ ≤ L → ∀ (S T : Finset ℤ) (rootS rootT : ℤ → ℕ)
        (m : ℕ) (h u v : ℤ),
        0 < m → h.natAbs.Coprime m → u ≠ 0 → v ≠ 0 →
        Squarefree u.natAbs → Squarefree v.natAbs →
        (m : ℝ) ≤ Real.exp (η * L) →
        (u.natAbs : ℝ) ≤ Real.exp (η * L) →
        (v.natAbs : ℝ) ≤ Real.exp (η * L) →
        (∀ x ∈ S, u * (rootS x : ℤ) ^ 2 = (m : ℤ) * x - h) →
        (∀ y ∈ T, v * (rootT y : ℤ) ^ 2 = (m : ℤ) * y - h) →
        (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        (∀ x ∈ T, ∀ y ∈ T, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        (∀ x ∈ S, ∀ y ∈ T, (x - y).natAbs.Prime ∧
          kernelSplitCutoff η L < (x - y).natAbs) →
        u * v ∉ pageKernelExclusion P (kernelConductorCutoff η L) (L ^ (100 : ℕ)) →
        kernelSplitCutoff η L ≤ S.card → kernelSplitCutoff η L ≤ T.card → False := by
  obtain ⟨η, L₀, hηpos, hη, hL₀, hsupply⟩ := quadratic_split_supply P H hSiegel
  let L₁ := max L₀ (max 1000 (50 * (C + 1) + 1))
  refine ⟨η, L₁, hηpos, hη, lt_of_lt_of_le hL₀ (le_max_left _ _), ?_⟩
  intro L hL S T rootS rootT m h u v hm hred hu hv husf hvsf hmupper huupper hvupper
    hS hT hspanS hspanT hcross hout hScard hTcard
  have hLbase : L₀ ≤ L := (le_max_left _ _).trans hL
  have h1000 : 1000 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hlarge : 50 * (C + 1) + 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hQ := (kernelSplitCutoff_bounds η L hη (by linarith)).1
  have hSnon : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hQ hScard)
  have hTnon : T.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hQ hTcard)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le hQ hScard)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le hQ hTcard)
  have hucut := small_kernel_le_split_cutoff η L u hη (by linarith) huupper
  have hcop : u.natAbs.Coprime v.natAbs := quadratic_kernels_coprime m h x y u v
    (rootS x) (rootT y) hu hred (hS x hx) (hT y hy) (hcross x hx y hy).1
    (hucut.trans_lt (hcross x hx y hy).2)
  have hsf : Squarefree (u * v).natAbs := by
    rw [Int.natAbs_mul]
    exact squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp hcop, husf, hvsf⟩
  have hb := small_kernel_product_bounds η L m u v hm hu hv h1000 hη hmupper huupper hvupper
  have hmass := hsupply L hLbase (u * v) (2 * m * u.natAbs * v.natAbs)
    hsf (mul_ne_zero hu hv) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hout
  have hmertens : (1 / 2 - 5 * η) * L - (C + 1) ≤
      ∑ p ∈ Nat.primesLE (kernelSplitCutoff η L), Real.log (p : ℝ) / (p : ℝ) := by
    have hlo := kernelSplitCutoff_log_lower η L hη (by linarith)
    have hm' := hM (kernelSplitCutoff η L) hQ
    linarith
  have hd := naturalRootDiameter_bounds m L η hm (by linarith) hmupper
  have hbudget := root_population_collision_budget m (kernelSplitCutoff η L) S.card T.card
    L η hm hQ h1000 hη hmupper hScard hTcard
  have hcontr := quadratic_kernel_collision_bound (Nat.primesLE (kernelSplitCutoff η L))
    S T hSnon hTnon rootS rootT m (naturalRootDiameter m L) (naturalRootDiameter m L)
    hm hd.1 hd.1 h u v hu hv hS hT (Real.exp L) hspanS hspanT
    (naturalRootDiameter_dominates m L u hm hu)
    (naturalRootDiameter_dominates m L v hm hv)
    (fun x hx y hy => (hcross x hx y hy).1) L η (C + 1)
    (fun _ hp => Nat.prime_of_mem_primesLE hp)
    (fun p hp x hx y hy => (Nat.le_of_mem_primesLE hp).trans_lt (hcross x hx y hy).2)
    (by linarith) hη hmertens hmass (by simpa only [two_mul] using hbudget)
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelPopulationRetention.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem eventual_small_kernel_fibers_decay (η ε a : ℝ)
    (hη : 0 < η) (hεη : ε ≤ η / 100) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℤ) (f : ℤ → ℤ),
      ((S.image f).card : ℝ) ≤ Real.exp (3 * ε * L) →
      ((S.filter fun x => (S.filter fun y => f y = f x).card <
        kernelSplitCutoff η L).card : ℝ) ≤ a * Real.exp (L / 2) / L ^ 6 := by
  have hp := ((isLittleO_pow_exp_pos_mul_atTop 6 hη).const_mul_left (1 / a)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with L hpoly hL S f hcount
  have hLp : 0 < L := by linarith
  have hQ : (kernelSplitCutoff η L : ℝ) ≤ Real.exp ((1 / 2 - 5 * η) * L) :=
    Nat.floor_le (Real.exp_nonneg _)
  have he : Real.exp (3 * ε * L) * Real.exp ((1 / 2 - 5 * η) * L) ≤
      Real.exp ((1 / 2 - η) * L) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ η / 100 - ε by linarith) hLp.le]
  have hp' : L ^ 6 / a ≤ Real.exp (η * L) := by
    simpa only [Real.norm_eq_abs, one_div_mul_eq_div, abs_of_nonneg (by positivity : 0 ≤ L ^ 6 / a),
      abs_of_pos (Real.exp_pos _), one_mul] using hpoly
  have hdecay : Real.exp ((1 / 2 - η) * L) ≤ a * Real.exp (L / 2) / L ^ 6 := by
    apply (le_div_iff₀ (pow_pos hLp 6)).mpr
    have hh : L ^ 6 ≤ a * Real.exp (η * L)  := by
      simpa only [mul_comm] using (div_le_iff₀ ha).mp hp'
    have hmul := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg ((1 / 2 - η) * L))
    have hexp : Real.exp ((1 / 2 - η) * L) * Real.exp (η * L) = Real.exp (L / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      _ ≤ Real.exp ((1 / 2 - η) * L) * (a * Real.exp (η * L)) := hmul
      _ = _ := by rw [mul_left_comm, hexp]
  calc
    _ ≤ (S.image f).card * (kernelSplitCutoff η L : ℝ) := by
      exact_mod_cast small_kernel_fibers_card S f (kernelSplitCutoff η L)
    _ ≤ Real.exp (3 * ε * L) * Real.exp ((1 / 2 - 5 * η) * L) :=
      mul_le_mul hcount hQ (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ ≤ _ := he.trans hdecay


theorem eventual_populated_kernel_retention (η ε a : ℝ)
    (hη : 0 < η) (hηU : η ≤ 1 / 1000) (hε : 0 ≤ ε) (hεη : ε ≤ η / 100)
    (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℤ) (f : ℤ → ℤ) (root : ℤ → ℕ)
      (m : ℕ) (h : ℤ),
      0 < m → (m : ℝ) ≤ Real.exp (η * L) → h.natAbs.Coprime m →
      ((S.image f).card : ℝ) ≤ Real.exp (3 * ε * L) →
      (∀ x ∈ S, f x * (root x : ℤ) ^ 2 = (m : ℤ) * x - h) →
      (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
      a * Real.exp (L / 2) / L ^ 6 ≤ S.card →
      (a / 2) * Real.exp (L / 2) / L ^ 6 ≤
        (populatedKernelPoints S f (fun u => |(u : ℝ)| ≤ Real.exp (η * L))
          (kernelSplitCutoff η L)).card := by
  filter_upwards [eventual_large_kernel_population_decay η ε (a / 4) hη hηU hε hεη (by positivity),
    eventual_small_kernel_fibers_decay η ε (a / 4) hη hεη (by positivity)] with L hbig hsmall
  intro S f root m h hm hmU hred hcount hroot hspan hsize
  have hb := hbig S f root m h hm hmU hred hcount hroot hspan
  have hs := hsmall S f hcount
  let R := populatedKernelPoints S f (fun u => |(u : ℝ)| ≤ Real.exp (η * L))
    (kernelSplitCutoff η L)
  have hcover : S ⊆ R ∪ (S.filter fun x => Real.exp (η * L) < |(f x : ℝ)|) ∪
      (S.filter fun x => (S.filter fun y => f y = f x).card < kernelSplitCutoff η L) := by
    intro x hx
    by_cases ha : |(f x : ℝ)| ≤ Real.exp (η * L)
    · by_cases hq : kernelSplitCutoff η L ≤ (S.filter fun y => f y = f x).card
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, ha, hq⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hq⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, lt_of_not_ge ha⟩))
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hc' := Finset.card_union_le R (S.filter fun x => Real.exp (η * L) < |(f x : ℝ)|)
  have hsum : (S.card : ℝ) ≤ R.card +
      (S.filter fun x => Real.exp (η * L) < |(f x : ℝ)|).card +
      (S.filter fun x => (S.filter fun y => f y = f x).card < kernelSplitCutoff η L).card := by
    exact_mod_cast (by omega : S.card ≤ R.card +
      (S.filter fun x => Real.exp (η * L) < |(f x : ℝ)|).card +
      (S.filter fun x => (S.filter fun y => f y = f x).card < kernelSplitCutoff η L).card)
  change (a / 2) * Real.exp (L / 2) / L ^ 6 ≤ (R.card : ℝ)
  ring_nf at hb hs hsize ⊢
  linarith only [hsize, hsum, hb, hs]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSignedFrequency.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_squarefree_odd_factor {q : ℕ} (hq : Squarefree q) :
    ∃ d b : ℕ, (d = 1 ∨ d = 2) ∧ Odd b ∧ Squarefree b ∧ q = d * b := by
  rcases Nat.even_or_odd q with he | ho
  · obtain ⟨b, hb⟩ := he
    have heq : q = 2 * b := by omega
    have hs : Squarefree (2 * b) := heq ▸ hq
    have hh := Nat.squarefree_mul_iff.mp hs
    exact ⟨2, b, Or.inr rfl, Nat.coprime_two_left.mp hh.1, hh.2.2, heq⟩
  · exact ⟨1, q, Or.inl rfl, ho, hq, (one_mul q).symm⟩

 theorem quadratic_signed_frequency_coordinates {H : ℕ} {h : ℤ}
    (hh : h ≠ 0) (hH : h.natAbs ≤ H) :
    ∃ a ∈ ({1, -1, 2, -2} : Finset ℤ), ∃ c ∈ Finset.Icc 1 H,
      ∃ b ∈ oddSquarefreeRange H, h = a * (c : ℤ) ^ 2 * (b : ℤ) := by
  have habs : 0 < h.natAbs := Int.natAbs_pos.mpr hh
  obtain ⟨q, c, hq, hc, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos habs
  obtain ⟨d, b, hd, hbo, hbs, hdb⟩ := quadratic_squarefree_odd_factor hsf
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hbpos : 0 < b := Nat.pos_of_ne_zero hbs.ne_zero
  have hcH : c ≤ H := by
    apply le_trans _ hH
    have hmul : c ^ 2 ≤ c ^ 2 * q := Nat.le_mul_of_pos_right _ hq
    rw [he] at hmul
    nlinarith
  have hbH : b ≤ H := by
    apply le_trans _ hH
    calc
      b ≤ d * b := Nat.le_mul_of_pos_left _ hdpos
      _ = q := hdb.symm
      _ ≤ c ^ 2 * q := Nat.le_mul_of_pos_left _ (pow_pos hc _)
      _ = _ := he
  have hcMem : c ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨hc, hcH⟩
  have hbMem : b ∈ oddSquarefreeRange H :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbpos, hbH⟩, hbo, hbs⟩
  have heZ : (d : ℤ) * (c : ℤ) ^ 2 * (b : ℤ) = (h.natAbs : ℤ) := by
    have hn : d * c ^ 2 * b = h.natAbs := by rw [← he, hdb]; ring
    exact_mod_cast hn
  by_cases hs : 0 ≤ h
  · refine ⟨d, ?_, c, hcMem, b, hbMem, ?_⟩
    · rcases hd with rfl | rfl <;> simp
    · rw [heZ, Int.natCast_natAbs, abs_of_nonneg hs]
  · refine ⟨-(d : ℤ), ?_, c, hcMem, b, hbMem, ?_⟩
    · rcases hd with rfl | rfl <;> simp
    · rw [neg_mul, neg_mul, heZ, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hs), neg_neg]

noncomputable def quadraticFrequencyTriples (H : ℕ) : Finset ((ℤ × ℕ) × ℕ) :=
  ((({1, -1, 2, -2} : Finset ℤ).product (Finset.Icc 1 H)).product
    (oddSquarefreeRange H)).filter fun z =>
      (z.1.1 * (z.1.2 : ℤ) ^ 2 * (z.2 : ℤ)).natAbs ≤ H

noncomputable def quadraticNonzeroFrequencies (H : ℕ) : Finset ℤ :=
  (Finset.Icc (-(H : ℤ)) H).erase 0

 theorem quadratic_frequency_image (H : ℕ) :
    (quadraticFrequencyTriples H).image (fun z => z.1.1 * (z.1.2 : ℤ) ^ 2 * (z.2 : ℤ)) =
      quadraticNonzeroFrequencies H := by
  ext h
  constructor
  · intro hh
    obtain ⟨⟨⟨a, c⟩, b⟩, hz, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hz, hbound⟩ := Finset.mem_filter.mp hz
    obtain ⟨hac, hb⟩ := Finset.mem_product.mp hz
    obtain ⟨ha, hc⟩ := Finset.mem_product.mp hac
    have ha0 : a ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> norm_num
    have hc0 : (c : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hc).1)
    have hb0 : (b : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1)
    apply Finset.mem_erase.mpr
    refine ⟨mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero _ hc0)) hb0, ?_⟩
    apply Finset.mem_Icc.mpr
    have hh : |a * (c : ℤ) ^ 2 * (b : ℤ)| ≤ (H : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hbound
    exact abs_le.mp hh
  · intro hh
    obtain ⟨hh, hi⟩ := Finset.mem_erase.mp hh
    have hbound : h.natAbs ≤ H := by
      have hh := abs_le.mpr (Finset.mem_Icc.mp hi)
      rw [← Int.natCast_natAbs] at hh
      exact_mod_cast hh
    obtain ⟨a, ha, c, hc, b, hb, he⟩ := quadratic_signed_frequency_coordinates hh hbound
    apply Finset.mem_image.mpr
    refine ⟨((a, c), b), Finset.mem_filter.mpr ⟨?_, ?_⟩, he.symm⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hc⟩, hb⟩
    · simpa only [← he] using hbound

 theorem quadratic_nonzero_frequency_sum_le (H : ℕ) (F : ℤ → ℝ)
    (hF : ∀ h, 0 ≤ F h) :
    (∑ h ∈ quadraticNonzeroFrequencies H, F h) ≤
      ∑ z ∈ quadraticFrequencyTriples H, F (z.1.1 * (z.1.2 : ℤ) ^ 2 * (z.2 : ℤ)) := by
  rw [← quadratic_frequency_image]
  exact Finset.sum_image_le_of_nonneg (fun h _ => hF h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrectionReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_coprime_divisor_reindex (N : ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
      if s.Coprime t then ∑ d ∈ (s * t).divisors, F s t d else 0) =
    ∑ d ∈ Finset.Icc 1 ((2 * N) ^ 2),
      ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
        if s.Coprime t ∧ d ∣ s * t then F s t d else 0 := by
  have hlocal (s : ℕ) (hs : s ∈ oddSquarefreeRange (2 * N))
      (t : ℕ) (ht : t ∈ oddSquarefreeRange (2 * N)) :
      (if s.Coprime t then ∑ d ∈ (s * t).divisors, F s t d else 0) =
      ∑ d ∈ Finset.Icc 1 ((2 * N) ^ 2),
        if s.Coprime t ∧ d ∣ s * t then F s t d else 0 := by
    obtain ⟨hsr, _, hss⟩ := Finset.mem_filter.mp hs
    obtain ⟨htr, _, hst⟩ := Finset.mem_filter.mp ht
    have hq : s * t ≠ 0 := mul_ne_zero hss.ne_zero hst.ne_zero
    have hqtop : s * t ≤ (2 * N) ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul (Finset.mem_Icc.mp hsr).2
        (Finset.mem_Icc.mp htr).2
    have heq : (Finset.Icc 1 ((2 * N) ^ 2)).filter (fun d => d ∣ s * t) = (s * t).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · intro h
        exact ⟨h.2, hq⟩
      · intro h
        have hd := Nat.mem_divisors.mpr h
        exact ⟨⟨Nat.pos_of_mem_divisors hd,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) h.1).trans hqtop⟩, h.1⟩
    by_cases hc : s.Coprime t
    · rw [ite_eq_left hc]
      have heq' : (Finset.Icc 1 ((2 * N) ^ 2)).filter
          (fun d => s.Coprime t ∧ d ∣ s * t) = (s * t).divisors := by
        convert heq using 1
        ext d
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc, h.2⟩⟩
      rw [← Finset.sum_filter, heq']
    · simp [hc]
  calc
    _ = ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
        ∑ d ∈ Finset.Icc 1 ((2 * N) ^ 2),
          if s.Coprime t ∧ d ∣ s * t then F s t d else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      exact Finset.sum_congr rfl (fun t ht => hlocal s hs t ht)
    _ = _ := by
      conv_lhs =>
        arg 2
        ext s
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]

theorem quadratic_sqrt_gauss_divisor (N d : ℕ) (v w : ℕ → ℂ) (m : ℤ) :
    quadraticGaussDivisorBilinear (2 * N) (2 * N) d
      (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) m =
    ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
      ((if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
        v s * conj (w t) * quadraticGaussMultiplier (s * t) *
        (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ)) /
          (Real.sqrt (s * t : ℕ) : ℂ) := by
  unfold quadraticGaussDivisorBilinear quadraticSqrtNormalize
  apply Finset.sum_congr rfl
  intro s _hs
  apply Finset.sum_congr rfl
  intro t _ht
  rw [map_div₀, Complex.conj_ofReal]
  have hr : (Real.sqrt (s * t : ℕ) : ℂ) =
      (Real.sqrt s : ℂ) * (Real.sqrt t : ℂ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg s), Complex.ofReal_mul]
  rw [hr]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticNormalizedGauss.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_sqrt_normalized_gauss_bound (M N D : ℕ) (hN : 0 < N)
    (v w : ℕ → ℂ) (hv : ∀ n < N, v n = 0) (hw : ∀ n < N, w n = 0)
    (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) :
    (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticGaussDivisorBilinear (2 * N) (2 * N) d
        (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) m‖) ≤
      3 * ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) / N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hnorm : ∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) *
        quadraticDivisorMoment (2 * N) (quadraticSqrtNormalize v)) *
      Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) *
        quadraticDivisorMoment (2 * N) (quadraticSqrtNormalize w)) ≤ T / N := by
    intro i hi j hj hd₁ hd₂
    calc
      _ ≤ Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * (quadraticDivisorMoment (2 * N) v / N)) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * (quadraticDivisorMoment (2 * N) w / N)) := by
        apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (quadraticSqrtNormalize_moment N (2 * N) hN v hv) (by have := hK₁ i hi; positivity))
        · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (quadraticSqrtNormalize_moment N (2 * N) hN w hw) (by have := hK₂ j hj; positivity))
      _ = (Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w)) / N := by
        rw [← mul_div_assoc, ← mul_div_assoc, Real.sqrt_div' _ hNr.le, Real.sqrt_div' _ hNr.le,
          div_mul_div_comm, ← pow_two, Real.sq_sqrt hNr.le]
      _ ≤ _ := div_le_div_of_nonneg_right (hcost i hi j hj hd₁ hd₂) hNr.le
  have hh := quadratic_gauss_uniform_bound M (2 * N) (2 * N) D
    (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) K₁ K₂ (T / N)
    (div_nonneg hT hNr.le) hK₁ hK₂ h₁ h₂ hnorm
  convert hh using 1
  simp only [Nat.cast_add, Nat.cast_one]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticOuterBandBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_low_correction_weight (F : ℕ → ℕ → ℂ) (D B : ℕ) (V : ℝ) :
    ‖∑ d ∈ (Finset.Ioc D (2 * D)).filter (fun d : ℕ => (d : ℝ) ≤ V),
      ∑ b ∈ (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b),
        (ArithmeticFunction.moebius d : ℂ) * F d b‖ ≤
      ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B), ‖F d b‖ := by
  let S := (Finset.Ioc D (2 * D)).filter (fun d : ℕ => (d : ℝ) ≤ V)
  let R := (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b)
  calc
    _ ≤ ∑ d ∈ S, ∑ b ∈ R, ‖(ArithmeticFunction.moebius d : ℂ) * F d b‖ := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ d ∈ S, ∑ b ∈ R, ‖F d b‖ := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro b _
      have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ (norm_nonneg (F d b))
    _ ≤ _ := by
      apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun d _ _ => Finset.sum_nonneg (fun b _ => norm_nonneg _))).trans
      exact Finset.sum_le_sum (fun d _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun b _ _ => norm_nonneg _))

theorem quadratic_low_correction_band_bound (B N D : ℕ) (hN : 0 < N) (V : ℝ)
    (v w : ℕ → ℂ) (hv : ∀ n < N, v n = 0) (hw : ∀ n < N, w n = 0)
    (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) :
    ‖∑ d ∈ (Finset.Ioc D (2 * D)).filter (fun d : ℕ => (d : ℝ) ≤ V),
      ∑ b ∈ (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b),
        (ArithmeticFunction.moebius d : ℂ) *
          quadraticGaussDivisorBilinear (2 * N) (2 * N) d
            (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b‖ ≤
      3 * ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) / N := by
  exact (quadratic_low_correction_weight
    (fun d b => quadraticGaussDivisorBilinear (2 * N) (2 * N) d
      (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b) D B V).trans
    (quadratic_sqrt_normalized_gauss_bound (2 * B) N D hN v w hv hw
      K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hcost)

theorem quadratic_high_correction_band_bound (B N D : ℕ) (hB : 0 < B) (hD : 0 < D) (V : ℝ)
    (v w : ℕ → ℂ)
    (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) :
    ‖∑ d ∈ (Finset.Ioc D (2 * D)).filter
        (fun d : ℕ => V < (d : ℝ) ∧ (d : ℝ) ≤ ((2 * N) ^ 2 : ℕ)),
      ∑ b ∈ (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b),
        (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
          quadraticGaussDivisorBilinear (2 * N) (2 * N) d v w b‖ ≤
      3 * ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) /
        ((D : ℝ) * Real.sqrt B) := by
  apply (quadratic_correction_band_weight
    (fun d b => quadraticGaussDivisorBilinear (2 * N) (2 * N) d v w b)
      hD hB V ((2 * N) ^ 2 : ℕ)).trans
  have hh := quadratic_gauss_uniform_bound (2 * B) (2 * N) (2 * N) D v w
    K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hcost
  calc
    _ ≤ (1 / ((D : ℝ) * Real.sqrt B)) *
        (3 * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.log 2 (2 * N) + 1) * T)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by push_cast; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticVariableCorrectionCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_variable_correction_weight (F : ℕ → ℕ → ℂ) {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    ‖∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ P d b then
        (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) * F d b else 0‖ ≤
      (1 / ((D : ℝ) * Real.sqrt B)) *
        ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B), ‖F d b‖ := by
  classical
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
        (1 / ((D : ℝ) * Real.sqrt B)) * ‖F d b‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d hd
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b _
      split_ifs with h
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (quadratic_moebius_root_weight hD hB (Finset.mem_Ioc.mp hd).1.le h.1) (norm_nonneg _)
      · rw [norm_zero]
        positivity
    _ = _ := by simp only [Finset.mul_sum]

theorem quadratic_variable_high_band_bound (B N D : ℕ) (hB : 0 < B) (hD : 0 < D)
    (P : ℕ → ℕ → Prop) [DecidableRel P]
    (v w : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) :
    ‖∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ P d b then
        (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
          quadraticGaussDivisorBilinear (2 * N) (2 * N) d v w b else 0‖ ≤
      3 * ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) / ((D : ℝ) * Real.sqrt B) := by
  classical
  apply (quadratic_variable_correction_weight
    (fun d b => quadraticGaussDivisorBilinear (2 * N) (2 * N) d v w b) hD hB P).trans
  have hh := quadratic_gauss_uniform_bound (2 * B) (2 * N) (2 * N) D v w
    K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hcost
  calc
    _ ≤ (1 / ((D : ℝ) * Real.sqrt B)) *
        (3 * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.log 2 (2 * N) + 1) * T)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by push_cast; ring

theorem quadratic_variable_low_correction_weight (F : ℕ → ℕ → ℂ) (D B : ℕ)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    ‖∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ P d b then (ArithmeticFunction.moebius d : ℂ) * F d b else 0‖ ≤
      ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B), ‖F d b‖ := by
  classical
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro b _
  split_ifs
  · rw [norm_mul]
    have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ (norm_nonneg (F d b))
  · simpa only [norm_zero] using norm_nonneg (F d b)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUnitCorrectionBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_unit_sqrt_gauss_bound (M N : ℕ) (hN : 0 < N)
    (v w : ℕ → ℂ) (hv : ∀ n < N, v n = 0) (hw : ∀ n < N, w n = 0)
    (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M (2 * N) K₁) (h₂ : QuadraticSieveBound M (2 * N) K₂) :
    (∑ m ∈ oddSquarefreeRange M,
      ‖quadraticGaussDivisorBilinear (2 * N) (2 * N) 1
        (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) m‖) ≤
      3 * (Real.sqrt (2 * K₁ * quadraticDivisorMoment (2 * N) v) *
        Real.sqrt (2 * K₂ * quadraticDivisorMoment (2 * N) w)) / N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hroot : Real.sqrt (2 * K₁ * quadraticDivisorMoment (2 * N) (quadraticSqrtNormalize v)) *
      Real.sqrt (2 * K₂ * quadraticDivisorMoment (2 * N) (quadraticSqrtNormalize w)) ≤
      (Real.sqrt (2 * K₁ * quadraticDivisorMoment (2 * N) v) *
        Real.sqrt (2 * K₂ * quadraticDivisorMoment (2 * N) w)) / N := by
    calc
      _ ≤ Real.sqrt (2 * K₁ * (quadraticDivisorMoment (2 * N) v / N)) *
          Real.sqrt (2 * K₂ * (quadraticDivisorMoment (2 * N) w / N)) := by
        apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (quadraticSqrtNormalize_moment N (2 * N) hN v hv) (by positivity))
        · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (quadraticSqrtNormalize_moment N (2 * N) hN w hw) (by positivity))
      _ = _ := by
        rw [← mul_div_assoc, ← mul_div_assoc, Real.sqrt_div' _ hNr.le, Real.sqrt_div' _ hNr.le,
          div_mul_div_comm, ← pow_two, Real.sq_sqrt hNr.le]
  exact (quadratic_gauss_unit_divisor_bound M (2 * N) (2 * N) K₁ K₂ hK₁ hK₂ h₁ h₂ _ _).trans
    (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 3))

theorem quadratic_filtered_unit_bound (B : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (c F : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ b ∈ oddSquarefreeRange (2 * B), B ≤ b → P b → ‖c b‖ ≤ A) :
    ‖∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P b then c b * F b else 0‖ ≤
      A * ∑ b ∈ oddSquarefreeRange (2 * B), ‖F b‖ := by
  calc
    _ ≤ ∑ b ∈ oddSquarefreeRange (2 * B), A * ‖F b‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b hb
      split_ifs with h
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hc b hb h.1 h.2) (norm_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg hA (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

theorem quadratic_filtered_unit_root_weight (B d : ℕ) (hB : 0 < B) (hd : 0 < d)
    (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℂ) :
    ‖∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P b then
        (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) * F b else 0‖ ≤
      (1 / ((d : ℝ) * Real.sqrt B)) * ∑ b ∈ oddSquarefreeRange (2 * B), ‖F b‖ := by
  apply quadratic_filtered_unit_bound B P _ F (by positivity)
  intro b _ hb _
  exact quadratic_moebius_root_weight hd hB le_rfl hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMiddleBandBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

theorem quadratic_middle_weighted_band_bound (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (e B N D : ℕ), 0 < M → 0 < e → 0 < B → 0 < N → 0 < D →
      ∀ (L : ℕ) (U V : ℝ), ∀ (v w : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ), 0 ≤ T →
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i) →
      (∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i) (K₁ i)) →
      (∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ j) (K₂ j)) →
      (∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
        D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
        Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) →
      ‖∑ d ∈ (Finset.Ioc D (2 * D)).filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
        ∑ b ∈ (oddSquarefreeRange (2 * B)).filter (fun b => B ≤ b),
          (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
            quadraticMiddleWindow ρ a ha M e N d v w b L‖ ≤
        ((2 * L + 1) * C * ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T)) /
          ((D : ℝ) * Real.sqrt B) := by
  obtain ⟨C, hC, hc⟩ := quadratic_middle_window_bound ρ a ha
  refine ⟨C, hC, ?_⟩
  intro M e B N D hM he hB hN hD L U V v w K₁ K₂ T hT hv hw hK₁ hK₂ h₁ h₂ hcost
  exact quadratic_middle_correction_band ρ a ha M e N L v w hD hB U V _
    (hc M e (2 * B) N D hM he hN L v w K₁ K₂ T hT hv hw hK₁ hK₂ h₁ h₂ hcost)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticVariableMatrixBands.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

theorem quadratic_variable_low_band_bound (B N D : ℕ) (hN : 0 < N)
    (P : ℕ → ℕ → Prop) [DecidableRel P]
    (v w : ℕ → ℂ) (hv : ∀ n < N, v n = 0) (hw : ∀ n < N, w n = 0)
    (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) :
    ‖∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ P d b then (ArithmeticFunction.moebius d : ℂ) *
        quadraticGaussDivisorBilinear (2 * N) (2 * N) d
          (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b else 0‖ ≤
      3 * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * T) / N := by
  exact (quadratic_variable_low_correction_weight _ D B P).trans
    (quadratic_sqrt_normalized_gauss_bound (2 * B) N D hN v w hv hw
      K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hcost)

theorem quadratic_variable_middle_band_bound (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (e B N D : ℕ), 0 < M → 0 < e → 0 < B → 0 < N → 0 < D →
      ∀ (L : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P],
      ∀ (v w : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ), 0 ≤ T →
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i) →
      (∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i) (K₁ i)) →
      (∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ j) (K₂ j)) →
      (∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
        D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
        Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) →
      ‖∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
        if B ≤ b ∧ P d b then
          (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
            quadraticMiddleWindow ρ a ha M e N d v w b L else 0‖ ≤
        ((2 * L + 1) * C * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * T)) /
          ((D : ℝ) * Real.sqrt B) := by
  obtain ⟨C, hC, hc⟩ := quadratic_middle_window_bound ρ a ha
  refine ⟨C, hC, ?_⟩
  intro M e B N D hM he hB hN hD L P _ v w K₁ K₂ T hT hv hw hK₁ hK₂ h₁ h₂ hcost
  apply (quadratic_variable_correction_weight _ hD hB P).trans
  have hh := hc M e (2 * B) N D hM he hN L v w K₁ K₂ T hT hv hw hK₁ hK₂ h₁ h₂ hcost
  calc
    _ ≤ (1 / ((D : ℝ) * Real.sqrt B)) *
        ((2 * L + 1) * C * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * T)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem quadratic_variable_small_high_band (E B N D : ℕ)
    (hE : 1 ≤ E) (hB : 0 < B) (hD : 0 < D)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (v w : ℕ → ℂ) (T : ℝ)
    (hbound : (∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
      ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖) ≤ T) :
    ‖∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ P d b then
        (((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) *
          quadraticDivisorBilinear (2 * N) (2 * N) d v w b else 0‖ ≤
      T / ((D : ℝ) * Real.sqrt B) := by
  let c : ℝ := 1 / ((D : ℝ) * Real.sqrt B)
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
        c * ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d hd
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b _
      split_ifs with h
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (quadratic_moebius_root_weight hD hB
            ((Finset.mem_Ioc.mp hd).1.le.trans (le_mul_of_one_le_left (Nat.zero_le d) hE)) h.1)
          (norm_nonneg _)
      · rw [norm_zero]; dsimp [c]; positivity
    _ = c * (∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
        ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖) := by simp only [Finset.mul_sum]
    _ ≤ c * T := mul_le_mul_of_nonneg_left hbound (by dsimp [c]; positivity)
    _ = _ := by dsimp [c]; ring

theorem quadratic_variable_small_middle_band (ρ : 𝓢(ℝ, ℂ)) (M : ℝ)
    (E B N D L : ℕ) (hE : 1 ≤ E) (hB : 0 < B) (hD : 0 < D)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (v w : ℕ → ℂ) (T : ℝ)
    (hbound : (∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
      ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖) ≤ T) :
    ‖∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ P d b then
        ((((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) *
          quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ))
            (quadraticSmallScale M b / (E * d : ℕ)) L) *
          quadraticDivisorBilinear (2 * N) (2 * N) d v w b else 0‖ ≤
      (((2 * L + 1) * quadraticSmallFourierBound ρ) / ((D : ℝ) * Real.sqrt B)) * T := by
  let c : ℝ := ((2 * L + 1) * quadraticSmallFourierBound ρ) / ((D : ℝ) * Real.sqrt B)
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (mul_nonneg (by positivity) (quadraticSmallFourierBound_nonneg ρ)) (by positivity)
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
        c * ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d hd
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b _
      split_ifs with h
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (quadratic_small_kernel_fourier_weight ρ _ L hE hD hB
            (Finset.mem_Ioc.mp hd).1.le h.1) (norm_nonneg _)
      · rw [norm_zero]; exact mul_nonneg hc (norm_nonneg _)
    _ = c * (∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange (2 * B),
        ‖quadraticDivisorBilinear (2 * N) (2 * N) d v w b‖) := by simp only [Finset.mul_sum]
    _ ≤ c * T := mul_le_mul_of_nonneg_left hbound hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFilteredCorrection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_filtered_divisor_reindex (N : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (H : ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    (∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
      if s.Coprime t then F s t * (∑ d ∈ (s * t).divisors.filter P, H d) else 0) =
    ∑ d ∈ (Finset.Icc 1 ((2 * N) ^ 2)).filter P,
      H d * (∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
        if s.Coprime t ∧ d ∣ s * t then F s t else 0) := by
  calc
    _ = ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
        if s.Coprime t then
          ∑ d ∈ (s * t).divisors, if P d then H d * F s t else 0
        else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      by_cases hc : s.Coprime t
      · rw [ite_eq_left hc, ite_eq_left hc, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hp : P d <;> simp [hp, mul_comm]
      · rw [ite_eq_right hc, ite_eq_right hc]
    _ = ∑ d ∈ Finset.Icc 1 ((2 * N) ^ 2),
        ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
          if s.Coprime t ∧ d ∣ s * t then
            (if P d then H d * F s t else 0) else 0 :=
      quadratic_coprime_divisor_reindex N _
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hp : P d
      · simp only [hp, ite_true, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        simp only [mul_ite, mul_zero]
      · simp [hp]

theorem quadratic_low_correction_reindex (N : ℕ) (V : ℝ) (v w : ℕ → ℂ) (m : ℤ) :
    (∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
      if s.Coprime t then
        (v s * conj (w t) * quadraticGaussMultiplier (s * t) *
          (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ) / (Real.sqrt (s * t : ℕ) : ℂ)) *
        (∑ d ∈ (s * t).divisors.filter (fun d : ℕ => (d : ℝ) ≤ V),
          (ArithmeticFunction.moebius d : ℂ)) else 0) =
    ∑ d ∈ (Finset.Icc 1 ((2 * N) ^ 2)).filter (fun d : ℕ => (d : ℝ) ≤ V),
      (ArithmeticFunction.moebius d : ℂ) *
        quadraticGaussDivisorBilinear (2 * N) (2 * N) d
          (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) m := by
  rw [quadratic_filtered_divisor_reindex]
  apply Finset.sum_congr rfl
  intro d _
  rw [quadratic_sqrt_gauss_divisor]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_mul, zero_mul, one_mul, ite_div, zero_div]

theorem quadratic_high_correction_reindex (N : ℕ) (V : ℝ) (v w : ℕ → ℂ) (m : ℤ) :
    (∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
      if s.Coprime t then
        (v s * conj (w t) * quadraticGaussMultiplier (s * t) *
          (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ)) *
        (∑ d ∈ (s * t).divisors.filter (fun d : ℕ => V < (d : ℝ)),
          (ArithmeticFunction.moebius d : ℂ) / d) else 0) =
    ∑ d ∈ (Finset.Icc 1 ((2 * N) ^ 2)).filter (fun d : ℕ => V < (d : ℝ)),
      ((ArithmeticFunction.moebius d : ℂ) / d) *
        quadraticGaussDivisorBilinear (2 * N) (2 * N) d v w m := by
  rw [quadratic_filtered_divisor_reindex]
  apply Finset.sum_congr rfl
  intro d _
  unfold quadraticGaussDivisorBilinear
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_mul, zero_mul, one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticBilinearTwist.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_gauss_bilinear_twist (N₁ N₂ d : ℕ) (v w : ℕ → ℂ) (u m : ℤ) :
    quadraticGaussDivisorBilinear N₁ N₂ d v w (u * m) =
      quadraticGaussDivisorBilinear N₁ N₂ d
        (quadraticFrequencyTwist u 1 v) (quadraticFrequencyTwist u 1 w) m := by
  unfold quadraticGaussDivisorBilinear
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  have h₁ := quadratic_frequency_coeff u 1 m v (Finset.mem_filter.mp hs).2.2.ne_zero
  have h₂ := quadratic_frequency_conj_coeff u 1 m w (Finset.mem_filter.mp ht).2.2.ne_zero
  simp only [Nat.cast_one, one_pow, mul_one] at h₁ h₂
  calc
    _ = (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
        (v s * (jacobiSym (u * m) s : ℂ)) * (conj (w t) * (jacobiSym (u * m) t : ℂ)) *
          quadraticGaussMultiplier (s * t) := by ring
    _ = _ := by rw [h₁, h₂]; ring

theorem quadratic_bilinear_twist (N₁ N₂ d : ℕ) (v w : ℕ → ℂ) (u m : ℤ) :
    quadraticDivisorBilinear N₁ N₂ d v w (u * m) =
      quadraticDivisorBilinear N₁ N₂ d
        (quadraticFrequencyTwist u 1 v) (quadraticFrequencyTwist u 1 w) m := by
  unfold quadraticDivisorBilinear
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  have h₁ := quadratic_frequency_coeff u 1 m v (Finset.mem_filter.mp hs).2.2.ne_zero
  have h₂ := quadratic_frequency_conj_coeff u 1 m w (Finset.mem_filter.mp ht).2.2.ne_zero
  simp only [Nat.cast_one, one_pow, mul_one] at h₁ h₂
  calc
    _ = (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
        (v s * (jacobiSym (u * m) s : ℂ)) * (conj (w t) * (jacobiSym (u * m) t : ℂ)) := by ring
    _ = _ := by rw [h₁, h₂]; ring

theorem quadratic_sqrt_twist_commute (u : ℤ) (v : ℕ → ℂ) :
    quadraticFrequencyTwist u 1 (quadraticSqrtNormalize v) =
      quadraticSqrtNormalize (quadraticFrequencyTwist u 1 v) := by
  funext n
  simp [quadraticFrequencyTwist, quadraticSqrtNormalize, div_eq_mul_inv, mul_assoc]

end Ostmann

end OAI

end
