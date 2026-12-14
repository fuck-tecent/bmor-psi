import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack093
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean03

section PartLiEnvelope

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIMean02,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.SpectralProbe (positiveLevelRange mem_positiveLevelRange)
open Erdos287.SpectralProbe (spectralTwist ExchangeBudget.coefficientMass)
open Filter
open scoped Classical Topology ComplexConjugate

namespace Chen1715.Li.Row

noncomputable section

variable (row : Row)

theorem atom_twist (t : ℝ) {n : ℤ} (hn : 0 < n) :
    star (spectralTwist row.coeff t n) = logPhase (-t) (n:ℝ) * star (row.coeff n) := by
  rw [← star_spectralTwist_one t hn]
  simp only [spectralTwist,one_mul,star_mul]

def periodicEnvelope (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) : ℝ :=
  (subintervals I).sup' (subintervals_nonempty I)
    (fun J => ‖windowSum L Y hY J row.coeff‖ ^ 2)

theorem periodicLe_envelope (L Y : ℝ) (hY : 0 < Y) {I J : Finset ℤ}
    (hJI : J ⊆ I) (hJ : IsInterval J) :
    ‖windowSum L Y hY J row.coeff‖ ^ 2 ≤ periodicEnvelope row L Y hY I := by
  exact le_sup' (f := fun J => ‖windowSum L Y hY J row.coeff‖ ^ 2)
    (mem_subintervals.mpr ⟨hJI, hJ⟩)

theorem periodicEnvelope_nonneg (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) :
    0 ≤ periodicEnvelope row L Y hY I := by
  exact (sq_nonneg _).trans (periodicLe_envelope row L Y hY (empty_subset I) isInterval_empty)

theorem periodicNorm_windowSum_le_sqrt_envelope (L Y : ℝ) (hY : 0 < Y) {I J : Finset ℤ}
    (hJI : J ⊆ I) (hJ : IsInterval J) :
    ‖windowSum L Y hY J row.coeff‖ ≤ Real.sqrt (periodicEnvelope row L Y hY I) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (periodicEnvelope_nonneg row L Y hY I)]
  exact periodicLe_envelope row L Y hY hJI hJ

def periodicIntervalSup (L Y P : ℝ) (hY : 0 < Y) : ℝ := periodicEnvelope row L Y hY (frequencyWindow P)

theorem periodicIntervalSup_nonneg (L Y P : ℝ) (hY : 0 < Y) : 0 ≤ periodicIntervalSup row L Y P hY :=
  periodicEnvelope_nonneg row L Y hY _

theorem periodicIntervalMean_le_sup (L Y : ℝ) (hY : 0 < Y) {I : Finset ℤ} {P : ℝ}
    (hI : IsInterval I) (hIP : InWindow I P) (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L Y I row.coeff hn0 ≤ periodicIntervalSup row L Y P hY := by
  rw [← windowSum_norm_sq L Y hY I _ hn0]
  exact periodicLe_envelope row L Y hY (inWindow_subset hIP) hI

theorem periodicIntervalSup_le (L Y : ℝ) (hY : 0 < Y) {P B : ℝ} (hP : 0 < P)
    (h : ∀ I : Finset ℤ, IsInterval I → (hIP : InWindow I P) →
      mean L Y I row.coeff (nonzero_of_inWindow hP hIP) ≤ B) :
    periodicIntervalSup row L Y P hY ≤ B := by
  apply sup'_le (subintervals_nonempty (frequencyWindow P))
    (fun I => ‖windowSum L Y hY I row.coeff‖ ^ 2)
  intro I hI
  have hmem := mem_subintervals.mp hI
  have hIP : InWindow I P := fun n hn => frequencyWindow_inWindow P n (hmem.1 hn)
  rw [windowSum_norm_sq L Y hY I _ (nonzero_of_inWindow hP hIP)]
  exact h I hmem.2 hIP

theorem periodicWindowSum_twist_Icc (L Y : ℝ) (hY : 0 < Y) (t : ℝ) {a b : ℤ} (ha : 0 < a) :
    windowSum L Y hY (Icc a b) (spectralTwist row.coeff t) =
      ∑ i ∈ range (b + 1 - a).toNat,
        logPhase (-t) ((a : ℝ) + i) • (star (row.coeff (a + (i:ℤ))) • windowColumn L Y hY (a + (i:ℤ))) := by
  unfold windowSum
  rw [sum_Icc_eq_range]
  apply sum_congr rfl
  intro i hi
  rw [atom_twist row t (show 0 < a + (i : ℤ) by omega)]
  simp only [Int.cast_add, Int.cast_natCast, mul_smul]

theorem periodicNorm_windowSum_twist_le (L Y : ℝ) (hY : 0 < Y) {I : Finset ℤ} {P : ℝ}
    (hP : 0 < P) (hI : IsInterval I) (hIP : InWindow I P) (t : ℝ) :
    ‖windowSum L Y hY I (spectralTwist row.coeff t)‖ ≤
      (1 + |t| * Real.log 2) * Real.sqrt (periodicEnvelope row L Y hY I) := by
  obtain ⟨a, b, rfl⟩ := hI
  by_cases hab : a ≤ b
  · have haI : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, hab⟩
    have hbI : b ∈ Icc a b := mem_Icc.mpr ⟨hab, le_rfl⟩
    have haR : 0 < (a : ℝ) := hP.trans_le (hIP a haI).1
    have ha : 0 < a := by exact_mod_cast haR
    let n := (b + 1 - a).toNat
    have hlenInt : a + ((n - 1 : ℕ) : ℤ) = b := by dsimp only [n]; omega
    have hlen : (a : ℝ) + ((n - 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
      have hcast : (a : ℝ) + ((n - 1 : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast hlenInt
      rw [hcast]
      linarith [(hIP b hbI).2, (hIP a haI).1]
    have hpartial (k : ℕ) (hk : k ≤ n) :
        ‖∑ i ∈ range k, (star (row.coeff (a + (i:ℤ))) • windowColumn L Y hY (a + (i:ℤ)))‖ ≤
          Real.sqrt (periodicEnvelope row L Y hY (Icc a b)) := by
      have hsub : Ico a (a + k) ⊆ Icc a b := by
        intro x hx
        have hmem := mem_Ico.mp hx
        apply mem_Icc.mpr
        dsimp only [n] at hk
        omega
      rw [← sum_prefix_eq_range (fun n => star (row.coeff n) • windowColumn L Y hY n)]
      exact periodicNorm_windowSum_le_sqrt_envelope row L Y hY hsub (prefix_isInterval a k)
    rw [periodicWindowSum_twist_Icc row L Y hY t ha]
    have h := norm_sum_range_logPhase_smul_le
      (fun i => (star (row.coeff (a + (i:ℤ))) • windowColumn L Y hY (a + (i:ℤ)))) (-t) haR n hlen
      (Real.sqrt_nonneg _) hpartial
    simpa only [abs_neg] using h
  · have he : Icc a b = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    rw [he]
    simp only [windowSum, sum_empty, norm_zero]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

theorem periodicInterval_twist_bound (L Y : ℝ) (hY : 0 < Y) {I : Finset ℤ} {P : ℝ}
    (hP : 0 < P) (hI : IsInterval I) (hIP : InWindow I P) (t : ℝ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L Y I (spectralTwist row.coeff t) hn0 ≤
      (1 + |t| * Real.log 2) ^ 2 * periodicIntervalSup row L Y P hY := by
  rw [← windowSum_norm_sq L Y hY I _ hn0]
  have hnorm := periodicNorm_windowSum_twist_le row L Y hY hP hI hIP t
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, Real.sq_sqrt (periodicEnvelope_nonneg row L Y hY I)] at hsq
  have henv : periodicEnvelope row L Y hY I ≤ periodicIntervalSup row L Y P hY := by
    apply sup'_le (subintervals_nonempty I)
      (fun J => ‖windowSum L Y hY J row.coeff‖ ^ 2)
    intro J hJ
    have hmem := mem_subintervals.mp hJ
    exact periodicLe_envelope row L Y hY (hmem.1.trans (inWindow_subset hIP)) hmem.2
  exact hsq.trans (mul_le_mul_of_nonneg_left henv (sq_nonneg _))

theorem periodicIntervalSup_scale (L : ℝ) {P Y Z : ℝ} (hP : 0 < P) (hY : 0 < Y) (hZ : 0 < Z) :
    periodicIntervalSup row L Z P hZ ≤ (max 1 (Z / Y)) ^ (1 / 2 : ℝ) * periodicIntervalSup row L Y P hY := by
  apply periodicIntervalSup_le row L Z hZ hP
  intro I hI hIP
  exact (mean_scale L hY hZ I row.coeff (nonzero_of_inWindow hP hIP)).trans
    (mul_le_mul_of_nonneg_left (periodicIntervalMean_le_sup row L Y hY hI hIP _)
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _))

theorem periodicIntervalSup_scale_of_le (L : ℝ) {P Y Z : ℝ} (hP : 0 < P) (hY : 0 < Y) (hYZ : Y ≤ Z) :
    periodicIntervalSup row L Z P (hY.trans_le hYZ) ≤ (Z / Y) ^ (1 / 2 : ℝ) * periodicIntervalSup row L Y P hY := by
  have h := periodicIntervalSup_scale row L hP hY (hY.trans_le hYZ)
  have hratio : 1 ≤ Z / Y := (le_div_iff₀ hY).mpr (by simpa using hYZ)
  simpa only [max_eq_right hratio] using h

def periodicExchangeIntervalSup (C Y P : ℝ) (hY : 0 < Y) : ℝ :=
  Finset.univ.sup' (by exact ⟨(0 : Fin 18),Finset.mem_univ _⟩)
    (fun i : Fin 18 => periodicIntervalSup row ((2 : ℝ)^i.val*C) Y P hY)

lemma periodicIntervalSup_le_exchangeIntervalSup (C Y P : ℝ) (hY : 0 < Y) (i : Fin 18) :
    periodicIntervalSup row ((2 : ℝ)^i.val*C) Y P hY ≤ periodicExchangeIntervalSup row C Y P hY :=
  Finset.le_sup' (fun i : Fin 18 => periodicIntervalSup row ((2 : ℝ)^i.val*C) Y P hY) (Finset.mem_univ i)

lemma periodicExchangeIntervalSup_nonneg (C Y P : ℝ) (hY : 0 < Y) :
    0 ≤ periodicExchangeIntervalSup row C Y P hY :=
  (periodicIntervalSup_nonneg row C Y P hY).trans (by simpa using periodicIntervalSup_le_exchangeIntervalSup row C Y P hY (0 : Fin 18))

lemma periodicSum_sourceExchangeLevels_twist_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (t : ℝ)
    (hn0 : ∀ n∈I,n≠0) :
    (∑ c∈sourceExchangeLevels L P Y, surfaceMass c.pos Y I (spectralTwist row.coeff t) hn0) ≤
      18*(1+|t| *Real.log 2)^2*periodicExchangeIntervalSup row (P*Y/L) Y P hY := by
  have hh := sum_sourceExchangeLevels_le_dyadic hL hP hY
    (fun c => surfaceMass c.pos Y I (spectralTwist row.coeff t) hn0)
    (fun c => surfaceMass_nonneg c.pos hY.le I _ hn0)
  calc
    _ ≤ ∑ i : Fin 18, mean ((2 : ℝ)^i.val*(P*Y/L)) Y I (spectralTwist row.coeff t) hn0 := by
      simpa only [sum_positiveWindow_eq_mean] using hh
    _ ≤ ∑ i : Fin 18, (1+|t| *Real.log 2)^2*periodicIntervalSup row ((2 : ℝ)^i.val*(P*Y/L)) Y P hY :=
      Finset.sum_le_sum (fun i _ => periodicInterval_twist_bound row _ _ hY hP hI hIP t hn0)
    _ ≤ ∑ _i : Fin 18, (1+|t| *Real.log 2)^2*periodicExchangeIntervalSup row (P*Y/L) Y P hY :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (periodicIntervalSup_le_exchangeIntervalSup row _ _ _ hY i) (sq_nonneg _))
    _ = _ := by simp; ring

lemma periodicExchangeIntervalSup_le (C Y P B : ℝ) (hY : 0 < Y)
    (h : ∀ i : Fin 18, periodicIntervalSup row ((2 : ℝ)^i.val*C) Y P hY≤B) :
    periodicExchangeIntervalSup row C Y P hY≤B := by
  exact Finset.sup'_le _ _ (fun i _ => h i)

end
end Chen1715.Li.Row

end PartLiEnvelope

section PartLiInitial

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIMean03,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.SpectralProbe (positiveLevelRange mem_positiveLevelRange)
open Erdos287.SpectralProbe (spectralTwist ExchangeBudget.coefficientMass)
open Filter Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open scoped Classical Topology ComplexConjugate

namespace Chen1715.Li.Row

noncomputable section

variable (row : Row)

theorem mass_le {I : Finset ℤ} {P : ℝ} (hP : 1 ≤ P)
    (hI : IsInterval I) (hIP : InWindow I P) : coefficientMass I row.coeff ≤ 2 * P := by
  apply le_trans _ (interval_coefficientMass_le hP hI hIP)
  unfold coefficientMass
  exact sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ((row.norm_le n).trans_eq norm_one.symm) 2

theorem mass_adj (I : Finset ℤ) : coefficientMass I row.adj.coeff = coefficientMass I row.coeff := by
  simp only [coefficientMass,adj,norm_star]

set_option maxHeartbeats 1000000 in
lemma periodicSourceNativeTrace_one_tendsto {Y : ℝ} (hY : 1 ≤ Y) (L : ℝ)
    (I : Finset ℤ) (hn : ∀ n∈I,0<n) (hn0 : ∀ n∈I,n≠0) :
    Tendsto (fun j : ℕ => sourceNativeTrace hY L (j : ℝ) I row.coeff hn0) atTop
      (𝓝 (sourceGeometry hY L I row.adj.coeff hn0)) := by
  unfold sourceNativeTrace sourceGeometry
  apply tendsto_finsetSum
  intro l hl
  exact
    (bandTracePairing_tendsto (Tests.logTest Y hY) hY l I row.adj.coeff row.adj.coeff hn hn0).const_mul
      (Tests.levelWeight (Real.log ((l : ℝ)/L)))

set_option maxHeartbeats 1000000 in
lemma periodicSourceSpectralError_one_eq {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ)
    (I : Finset ℤ) (hn0 : ∀ n∈I,n≠0) :
    sourceSpectralError hY L U I row.coeff hn0 =
      Ordinary.sourceSpectralError hY L U I row.adj.coeff hn0 := by
  rfl

set_option maxHeartbeats 1000000 in
theorem periodicMean_le_source_geometry {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (I : Finset ℤ) (hn : ∀ n∈I,0<n) (hnP : ∀ n∈I,(n.natAbs : ℝ)≤2*P) :
    mean L Y I row.coeff (fun n hnI => (hn n hnI).ne') ≤
      16*(1000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(L+P)*coefficientMass I row.coeff+
        ‖sourceGeometry hY L I row.adj.coeff (fun n hnI => (hn n hnI).ne')‖) := by
  let hn0 : ∀ n∈I,n≠0 := fun n hnI => (hn n hnI).ne'
  let B := 1000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(L+P)*coefficientMass I row.coeff
  let G := sourceGeometry hY L I row.adj.coeff hn0
  have ht := periodicSourceNativeTrace_one_tendsto row hY L I hn hn0
  have hlim : Tendsto (fun j : ℕ => 16*(B+(sourceNativeTrace hY L (j : ℝ) I row.coeff hn0).re))
      atTop (𝓝 (16*(B+G.re))) :=
    (tendsto_const_nhds.add ((Complex.continuous_re.tendsto _).comp ht)).const_mul 16
  have hm : mean L Y I row.coeff hn0 ≤ 16*(B+G.re) := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hjR : (1 : ℝ)≤j := by exact_mod_cast hj
    have henv := sourceEnvelope_le_bandTrace (L:=L) hY (j : ℝ) (by linarith) I row.coeff hn0
    have hmean := mean_le_sourceEnvelope hL hY I row.coeff hn0
    have herror := Ordinary.norm_sourceSpectralError_le hL hP hY (j : ℝ) I row.adj.coeff hn hnP
    rw [← periodicSourceSpectralError_one_eq row,mass_adj] at herror
    have hre := (Complex.re_le_norm (sourceSpectralError hY L (j : ℝ) I row.coeff hn0)).trans herror
    dsimp only [B] at *
    linarith
  exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add_right (Complex.re_le_norm G) B) (by norm_num))

set_option maxHeartbeats 1000000 in
theorem periodicInterval_mean_initial_bound {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) :
    mean L Y I row.coeff (nonzero_of_inWindow (zero_lt_one.trans_le hP) hIP) ≤
      initialConstant*(2*L*P*Y)^epsilon*P*(L+P+Y) := by
  let A := ExchangeBudget.coefficientMass I row.coeff
  let R := (2*L*P*Y)^epsilon
  let F := 1+Real.log (2*Y)
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := zero_lt_one.trans_le hY
  have he := epsilon_pos
  have hC := initialConstant_pos
  have hR : 0≤R := by dsimp [R]; positivity
  have hA : 0≤A := ExchangeBudget.coefficientMass_nonneg I _
  have hAm : A≤2*P := mass_le row hP hI hIP
  have hF : 0≤F := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y)
    dsimp [F]; linarith
  have hn (n : ℤ) (hnI : n∈I) : 0<n := by exact_mod_cast hP0.trans_le (hIP n hnI).1
  have hnP (n : ℤ) (hnI : n∈I) : (n.natAbs : ℝ)≤2*P := by
    rw [Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hm := periodicMean_le_source_geometry row hL0 hP0 hY I hn hnP
  have hg := periodicNorm_sourceGeometry_initial row.adj hL hP hY hI hIP hn
  have ho : 16*(1000000000000000*Real.exp 301200*F*(L+P)*A) ≤
      (initialConstant/2)*R*P*(L+P+Y) := initial_ordinary_budget_absorption hL hP hY hA hAm
  have hgeo : 16*‖sourceGeometry hY L I row.adj.coeff (fun n hnI => (hn n hnI).ne')‖ ≤
      (initialConstant/2)*R*P*(L+P+Y) := by
    calc
      _ ≤ 16*((initialConstant/32)*R*P*(P+Y)) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ = (initialConstant/2)*R*P*(P+Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ 16*(1000000000000000*Real.exp 301200*F*(L+P)*A+
        ‖sourceGeometry hY L I row.adj.coeff (fun n hnI => (hn n hnI).ne')‖) := hm
    _ = 16*(1000000000000000*Real.exp 301200*F*(L+P)*A)+
        16*‖sourceGeometry hY L I row.adj.coeff (fun n hnI => (hn n hnI).ne')‖ := mul_add _ _ _
    _ ≤ (initialConstant/2)*R*P*(L+P+Y)+(initialConstant/2)*R*P*(L+P+Y) := add_le_add ho hgeo
    _ = _ := by dsimp [R]; ring

set_option maxHeartbeats 1000000 in
theorem periodicInterval_initial_bound {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y) :
    periodicIntervalSup row L Y P (zero_lt_one.trans_le hY) ≤
      initialConstant*(2*L*P*Y)^epsilon*P*(L+P+Y) := by
  apply periodicIntervalSup_le row L Y (zero_lt_one.trans_le hY) (zero_lt_one.trans_le hP)
  intro I hI hIP
  exact periodicInterval_mean_initial_bound row hL hP hY hI hIP

end
end Chen1715.Li.Row

end PartLiInitial

section PartLiExchange

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIMean03,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.SpectralProbe (positiveLevelRange mem_positiveLevelRange)
open Erdos287.SpectralProbe (spectralTwist ExchangeBudget.coefficientMass)
open Filter Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open scoped Classical Topology ComplexConjugate

namespace Chen1715.Li.Row

noncomputable section

variable (row : Row)

lemma adj_twist (t : ℝ) :
    (fun n => conj (spectralTwist row.adj.coeff t n)) = spectralTwist row.coeff (-t) := by
  funext n
  have hu := congrFun (conj_spectralTwist_one t) n
  have ha : conj (row.adj.coeff n) = row.coeff n := star_star _
  simp only [spectralTwist,one_mul] at hu
  simp only [spectralTwist,map_mul,ha,hu]

set_option maxHeartbeats 1000000 in
def periodicExceptionalExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (hn0 : ∀ n∈I,n≠0) (s : ℝ) : ℂ :=
  Tests.levelFourierDensity s * ∑ c∈sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    exceptionalPairing ((Tests.logTest Y hY).mellinTwist s) hY c.pos U I
      (fun n => conj (spectralTwist row.adj.coeff (-s/2) n))
      (fun n => conj (spectralTwist row.adj.coeff (s/2) n)) hn0

set_option maxHeartbeats 1000000 in
lemma periodicNorm_exceptionalExchangeIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (hU : 1/4 ≤ U) {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P)
    (hn0 : ∀ n∈I,n≠0) (s : ℝ) :
    ‖periodicExceptionalExchangeIntegrand row hY L P U I hn0 s‖ ≤
      (36*Real.exp 200*(1+Real.log (2*Y))*10000000000000000*
        periodicExchangeIntervalSup row (P*Y/L) Y P (zero_lt_one.trans_le hY)) *
          ((1+|s|)^8*‖Tests.levelFourierDensity s‖) := by
  classical
  have hY0 := zero_lt_one.trans_le hY
  let X := periodicExchangeIntervalSup row (P*Y/L) Y P hY0
  let C := 2*Real.exp 200*(1+Real.log (2*Y))*10000000000000000*(1+|s|)^6
  have hX : 0 ≤ X := periodicExchangeIntervalSup_nonneg row _ _ _ hY0
  have hlog : 0 ≤ 1+Real.log (2*Y) := by have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y); linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpair (c : ℕ+) :
      ‖exceptionalPairing ((Tests.logTest Y hY).mellinTwist s) hY c.pos U I
        (fun n => conj (spectralTwist row.adj.coeff (-s/2) n))
        (fun n => conj (spectralTwist row.adj.coeff (s/2) n)) hn0‖ ≤
      (C/2)*(surfaceMass c.pos Y I (spectralTwist row.coeff (s/2)) hn0+
        surfaceMass c.pos Y I (spectralTwist row.coeff (-s/2)) hn0) := by
    have hp := exceptionalPairing_norm_le_half_mass c.pos U hU
      ((Tests.logTest Y hY).mellinTwist s) hY I
      (fun n => conj (spectralTwist row.adj.coeff (-s/2) n))
      (fun n => conj (spectralTwist row.adj.coeff (s/2) n)) hn0 hC (fun r hr => ?_)
    · simpa only [adj_twist,neg_neg,neg_div] using hp
    · have h := CorrectedBound.sameSignExceptionalProfile_upper c.pos U
        ((Tests.logTest Y hY).mellinTwist s) hY r ⟨hr.1,hr.2.le⟩
      apply h.trans
      dsimp only [C]
      have hb := Tests.logTest_twist_budget Y hY s
      calc
        _ ≤ 2*(Real.exp 200*(1+Real.log (2*Y))*(10000000000000000*(1+|s|)^6))*
            Y^(2*Real.sqrt (1/4-r.val)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0.le _)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.exp_pos _).le hlog)) (by norm_num)
        _ = _ := by ring
  have hma := periodicSum_sourceExchangeLevels_twist_le row hL hP hY0 hI hIP (s/2) hn0
  have hmb := periodicSum_sourceExchangeLevels_twist_le row hL hP hY0 hI hIP (-s/2) hn0
  have hA : (∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist row.coeff (s/2)) hn0) ≤
      18*(1+|s|)^2*X := hma.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (half_twist_factor_le s) (by norm_num)) hX)
  have hB : (∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist row.coeff (-s/2)) hn0) ≤
      18*(1+|s|)^2*X := by
    have hh := half_twist_factor_le (-s)
    simp only [abs_neg] at hh
    exact hmb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hX)
  unfold periodicExceptionalExchangeIntegrand
  rw [norm_mul]
  calc
    _ ≤ ‖Tests.levelFourierDensity s‖*∑ c∈sourceExchangeLevels L P Y,
        ‖levelMellinPhase Y L c s*exceptionalPairing ((Tests.logTest Y hY).mellinTwist s) hY c.pos U I
          (fun n => conj (spectralTwist row.adj.coeff (-s/2) n))
          (fun n => conj (spectralTwist row.adj.coeff (s/2) n)) hn0‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖Tests.levelFourierDensity s‖*∑ c∈sourceExchangeLevels L P Y,
        (C/2)*(surfaceMass c.pos Y I (spectralTwist row.coeff (s/2)) hn0+
          surfaceMass c.pos Y I (spectralTwist row.coeff (-s/2)) hn0) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro c hc
      simpa only [norm_mul,levelMellinPhase_norm,one_mul] using hpair c
    _ = ‖Tests.levelFourierDensity s‖*((C/2)*
        ((∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist row.coeff (s/2)) hn0)+
          ∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist row.coeff (-s/2)) hn0)) := by
      simp only [Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    _ ≤ ‖Tests.levelFourierDensity s‖*((C/2)*(18*(1+|s|)^2*X+18*(1+|s|)^2*X)) := by
      gcongr
    _ = _ := by
      dsimp [C,X]
      rw [show (8 : ℕ)=6+2 by norm_num,pow_add]
      ring

set_option maxHeartbeats 1000000 in
def periodicBandExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (hn0 : ∀ n∈I,n≠0) (s : ℝ) : ℂ :=
  Tests.levelFourierDensity s * ∑ c∈sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    bandTracePairing ((Tests.logTest Y hY).mellinTwist s) hY c U I
      (spectralTwist row.adj.coeff (-s/2)) (spectralTwist row.adj.coeff (s/2)) hn0

set_option maxHeartbeats 1000000 in
theorem periodicBandExchangeIntegrand_tendsto {Y : ℝ} (hY : 1 ≤ Y) (L P : ℝ)
    (I : Finset ℤ) (hn : ∀ n∈I,0<n) (s : ℝ) :
    Tendsto (fun j : ℕ => periodicBandExchangeIntegrand row hY L P j I (fun n hnI => (hn n hnI).ne') s)
      atTop (𝓝 (geometryExchangeIntegrand hY L P I row.adj.coeff (fun n hnI => (hn n hnI).ne') s)) := by
  unfold periodicBandExchangeIntegrand geometryExchangeIntegrand
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro c hc
  exact (bandTracePairing_tendsto ((Tests.logTest Y hY).mellinTwist s) hY c I
    (spectralTwist row.adj.coeff (-s/2)) (spectralTwist row.adj.coeff (s/2)) hn _).const_mul _

set_option maxHeartbeats 1000000 in
theorem periodicBandExchangeIntegrand_partition {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (hU : 1/4 ≤ U)
    (I : Finset ℤ) (hn0 : ∀ n∈I,n≠0) (s : ℝ) :
    periodicBandExchangeIntegrand row hY L P U I hn0 s =
      -Ordinary.exchangeSpectralIntegrand hY L P U I row.adj.coeff hn0 s -
        periodicExceptionalExchangeIntegrand row hY L P U I hn0 s := by
  classical
  unfold periodicBandExchangeIntegrand Ordinary.exchangeSpectralIntegrand periodicExceptionalExchangeIntegrand
  simp only [bandTracePairing_partition _ hY _ U hU,ExchangeBudget.Signed.spectralError,
    Ordinary.spectralError,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub,mul_neg,Finset.sum_neg_distrib]

set_option maxHeartbeats 1000000 in
theorem periodicNorm_geometryExchangeIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n∈I,0<n)
    (hnP : ∀ n∈I,(n.natAbs : ℝ)≤2*P) (s : ℝ) :
    ‖geometryExchangeIntegrand hY L P I row.adj.coeff (fun n hnI => (hn n hnI).ne') s‖ ≤
      (10000000000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(P*Y/L+P)*
        ExchangeBudget.coefficientMass I row.adj.coeff)*((1+|s|)^6*‖Tests.levelFourierDensity s‖)+
      (36*Real.exp 200*(1+Real.log (2*Y))*10000000000000000*
        periodicExchangeIntervalSup row (P*Y/L) Y P (zero_lt_one.trans_le hY))*
          ((1+|s|)^8*‖Tests.levelFourierDensity s‖) := by
  apply le_of_tendsto (periodicBandExchangeIntegrand_tendsto row hY L P I hn s).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ)≤j := by exact_mod_cast hj
  rw [periodicBandExchangeIntegrand_partition row hY L P j (by linarith) I _ s]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact add_le_add (Ordinary.norm_exchangeSpectralIntegrand_le hL hP hY j I row.adj.coeff hn hnP s)
    (periodicNorm_exceptionalExchangeIntegrand_le row hL hP hY j (by linarith) hI hIP _ s)

set_option maxHeartbeats 1000000 in
theorem periodicNorm_sourceGeometry_le_exchange {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n∈I,0<n)
    (hnP : ∀ n∈I,(n.natAbs : ℝ)≤2*P) :
    ‖sourceGeometry hY L I row.adj.coeff (fun n hnI => (hn n hnI).ne')‖ ≤
      Real.exp 600000*(1+Real.log (2*Y))*
        ((P*Y/L+P)*ExchangeBudget.coefficientMass I row.adj.coeff+
          periodicExchangeIntervalSup row (P*Y/L) Y P (zero_lt_one.trans_le hY)) := by
  let A := ExchangeBudget.coefficientMass I row.adj.coeff
  let X := periodicExchangeIntervalSup row (P*Y/L) Y P (zero_lt_one.trans_le hY)
  let F := 1+Real.log (2*Y)
  let B := 10000000000000000000000*Real.exp 301200*F*(P*Y/L+P)*A
  let D := 36*Real.exp 200*F*10000000000000000*X
  have hA : 0 ≤ A := ExchangeBudget.coefficientMass_nonneg I _
  have hX : 0 ≤ X := periodicExchangeIntervalSup_nonneg row _ _ _ _
  have hF : 0 ≤ F := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y)
    dsimp [F]; linarith
  have hCY : 0 < P*Y/L := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hi := geometryExchangeIntegrand_integrable (P:=P) hL hY I row.adj.coeff hn
  have h := sixthEighthBound hi hB hD (periodicNorm_geometryExchangeIntegrand_le row hL hP hY hI hIP hn hnP)
  have he := sourceGeometry_eq_mellin hL hP hY I row.adj.coeff hn
    (fun n hnI => (hIP n hnI).1) (fun n hnI => (hIP n hnI).2)
  exact (congrArg norm he).le.trans
    (h.trans (sixthEighthConstants hF (add_nonneg hCY.le hP.le) hA hX))

set_option maxHeartbeats 1000000 in
theorem periodicInterval_mean_once_exchange {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) :
    mean L Y I row.coeff (nonzero_of_inWindow (zero_lt_one.trans_le hP) hIP) ≤
      exchangeConstant*(1+Real.log (2*Y))*
        ((L+P+P*Y/L)*P+periodicExchangeIntervalSup row (P*Y/L) Y P (zero_lt_one.trans_le hY)) := by
  let A := ExchangeBudget.coefficientMass I row.coeff
  let C := P*Y/L
  let X := periodicExchangeIntervalSup row C Y P (zero_lt_one.trans_le hY)
  let F := 1+Real.log (2*Y)
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := zero_lt_one.trans_le hY
  have hC : 0 < C := by dsimp [C]; positivity
  have hX : 0 ≤ X := periodicExchangeIntervalSup_nonneg row _ _ _ _
  have hA : 0 ≤ A := ExchangeBudget.coefficientMass_nonneg I _
  have hAm : A≤2*P := mass_le row hP hI hIP
  have hF : 0 ≤ F := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y)
    dsimp [F]; linarith
  have hn (n : ℤ) (hnI : n∈I) : 0<n := by exact_mod_cast hP0.trans_le (hIP n hnI).1
  have hnP (n : ℤ) (hnI : n∈I) : (n.natAbs : ℝ)≤2*P := by
    rw [Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hm := periodicMean_le_source_geometry row hL0 hP0 hY I hn hnP
  have hg := periodicNorm_sourceGeometry_le_exchange row hL0 hP0 hY hI hIP hn hnP
  rw [mass_adj] at hg
  have hsrc : 1000000000000000*Real.exp 301200*F*(L+P)*A ≤
      Real.exp 600000*F*(L+P)*A := by
    apply mul_le_mul_of_nonneg_right _ hA
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hF
    convert numerical_source_coefficient using 1; norm_num
  have hpoly : (L+P)*A+((C+P)*A+X) ≤4*((L+P+C)*P+X) := by
    calc
      _ = (L+2*P+C)*A+X := by ring
      _ ≤ (2*(L+P+C))*(2*P)+X := by
        gcongr
        linarith
      _ ≤ _ := by nlinarith
  calc
    _ ≤ 16*(1000000000000000*Real.exp 301200*F*(L+P)*A+
        ‖sourceGeometry hY L I row.adj.coeff (fun n hnI => (hn n hnI).ne')‖) := hm
    _ ≤ 16*(Real.exp 600000*F*(L+P)*A+Real.exp 600000*F*((C+P)*A+X)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hsrc hg) (by norm_num)
    _ = (16*Real.exp 600000*F)*((L+P)*A+((C+P)*A+X)) := by ring
    _ ≤ (16*Real.exp 600000*F)*(4*((L+P+C)*P+X)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = (64*Real.exp 600000)*F*((L+P+C)*P+X) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right numerical_once_exchange_coefficient hF

set_option maxHeartbeats 1000000 in
theorem periodicInterval_once_exchange {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y) :
    periodicIntervalSup row L Y P (zero_lt_one.trans_le hY) ≤
      exchangeConstant*(1+Real.log (2*Y))*
        ((L+P+P*Y/L)*P+periodicExchangeIntervalSup row (P*Y/L) Y P (zero_lt_one.trans_le hY)) := by
  apply periodicIntervalSup_le row L Y (zero_lt_one.trans_le hY) (zero_lt_one.trans_le hP)
  intro I hI hIP
  exact periodicInterval_mean_once_exchange row hL hP hY hI hIP

end
end Chen1715.Li.Row

end PartLiExchange

section PartLiAverage

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIMean03,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.SpectralProbe (positiveLevelRange mem_positiveLevelRange)
open Erdos287.SpectralProbe (spectralTwist ExchangeBudget.coefficientMass)
open Filter
open scoped Classical Topology ComplexConjugate

namespace Chen1715.Li.Row

noncomputable section

variable (row : Row)

set_option maxHeartbeats 1200000 in
theorem periodicRecursion_exchange_step {L P : ℝ} (hL : recursionThreshold ≤ L)
    (hP : 1 ≤ P) (hPL : P ≤ L) (hlow : P ≤ L ^ (1 - 2 * d))
    (hsmaller : ∀ i : Fin 18,
      periodicIntervalSup row (exchangedLevel L i) (recursionWeight (exchangedLevel L i) P) P
          (recursionWeight_pos (zero_lt_one.trans_le (exchangedLevel_ge_frequency
            (recursionThreshold_pos.trans_le hL) hP hlow i).1) (zero_lt_one.trans_le hP)) ≤
        averageConstant * (exchangedLevel L i) ^ (1 + 4 * d) * P) :
    periodicIntervalSup row L (recursionWeight L P) P
        (recursionWeight_pos (recursionThreshold_pos.trans_le hL) (zero_lt_one.trans_le hP)) ≤
      averageConstant * L ^ (1 + 4 * d) * P := by
  have hL2 : 2 ≤ L := recursionThreshold_ge_two.trans hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY1 := recursionWeight_ge_one hL1 hP0 hPL
  have hY0 := recursionWeight_pos hL0 hP0
  have hB := averageConstant_pos
  have hC := exchangeConstant_pos
  have hA : 0 < exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have hX : periodicExchangeIntervalSup row (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0 ≤
      (averageConstant * L ^ (1 + 4 * d) * P) *
        (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ)))) := by
    apply periodicExchangeIntervalSup_le
    intro i
    have hi := exchangedLevel_ge_frequency hL0 hP hlow i
    have hi0 := zero_lt_one.trans_le hi.1
    have hshrink := recursion_level_shrinks hL i
    have hiL : exchangedLevel L i ≤ L := by linarith
    have hYi0 := recursionWeight_pos hi0 hP0
    have hYiY := recursionWeight_mono hi0 hiL hP0
    calc
      _ ≤ (recursionWeight L P / recursionWeight (exchangedLevel L i) P) ^ (1 / 2 : ℝ) *
          periodicIntervalSup row (exchangedLevel L i) (recursionWeight (exchangedLevel L i) P) P hYi0 :=
        periodicIntervalSup_scale_of_le row _ hP0 hYi0 hYiY
      _ ≤ (recursionWeight L P / recursionWeight (exchangedLevel L i) P) ^ (1 / 2 : ℝ) *
          (averageConstant * (exchangedLevel L i) ^ (1 + 4 * d) * P) :=
        mul_le_mul_of_nonneg_left (hsmaller i) (Real.rpow_nonneg (by positivity) _)
      _ = averageConstant * ((recursionWeight L P / recursionWeight (exchangedLevel L i) P) ^
          (1 / 2 : ℝ) * (exchangedLevel L i) ^ (1 + 4 * d)) * P := by ring
      _ = averageConstant * (L ^ (1 + 4 * d) * (exchangedLevel L i / L) ^ (5 * d)) * P := by
        rw [recursion_ratio_identity hL0 hi0 hP0]
      _ ≤ averageConstant * (L ^ (1 + 4 * d) *
          (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))))) * P := by
        gcongr
        exact exchangedLevel_ratio_power hL0 i
      _ = _ := by ring
  have hF : 0 ≤ 1 + Real.log (2 * recursionWeight L P) := by
    have := Real.log_nonneg (show 1 ≤ 2 * recursionWeight L P by linarith)
    linarith
  have hrecursive : exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
      periodicExchangeIntervalSup row (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0 ≤
        (averageConstant / 2) * L ^ (1 + 4 * d) * P := by
    calc
      _ ≤ exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
          ((averageConstant * L ^ (1 + 4 * d) * P) *
            (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))))) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg hC.le hF)
      _ ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) *
          ((averageConstant * L ^ (1 + 4 * d) * P) *
            (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))))) := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (recursion_logarithmic_bound hL1 hP) hC.le)
        positivity
      _ = (exchangeConstant * (1 + 3 * Real.log (2 * L)) *
          exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ)))) *
            (averageConstant * L ^ (1 + 4 * d) * P) := by ring
      _ ≤ (1 / 2 : ℝ) * (averageConstant * L ^ (1 + 4 * d) * P) :=
        mul_le_mul_of_nonneg_right (recursion_contraction hL) (by positivity)
      _ = _ := by ring
  have honce := periodicInterval_once_exchange row hL1 hP hY1
  rw [recursion_center_identity hL0 hP0] at honce
  calc
    _ ≤ exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
        (((L + P + L ^ (1 - 2 * d)) * P) +
          periodicExchangeIntervalSup row (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0) := honce
    _ = exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
        ((L + P + L ^ (1 - 2 * d)) * P) +
        exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
          periodicExchangeIntervalSup row (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0 := by ring
    _ ≤ (averageConstant / 2) * L ^ (1 + 4 * d) * P +
        (averageConstant / 2) * L ^ (1 + 4 * d) * P := add_le_add (recursion_additive_payment hL1 hP hPL) hrecursive
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem periodicInterval_preliminary_bound_of_initial
    (hinitial : ∀ {L P Y : ℝ} (_hL : 1 ≤ L) (_hP : 1 ≤ P) (hY : 1 ≤ Y),
      periodicIntervalSup row L Y P (zero_lt_one.trans_le hY) ≤
        initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y))
    {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    periodicIntervalSup row L (recursionWeight L P) P
        (recursionWeight_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hP)) ≤
      averageConstant * L ^ (1 + 4 * d) * P := by
  have aux : ∀ n : ℕ, ∀ (L P : ℝ), ⌈L⌉₊ = n → ∀ (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      periodicIntervalSup row L (recursionWeight L P) P
          (recursionWeight_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hP)) ≤
        averageConstant * L ^ (1 + 4 * d) * P := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L P hn hL hP hPL
      have hL0 := zero_lt_one.trans_le hL
      have hP0 := zero_lt_one.trans_le hP
      have hY0 := recursionWeight_pos hL0 hP0
      have hY1 := recursionWeight_ge_one hL hP0 hPL
      have hhalf : (averageConstant / 2) * L ^ (1 + 4 * d) * P ≤
          averageConstant * L ^ (1 + 4 * d) * P := by
        gcongr
        have := averageConstant_pos
        linarith
      by_cases hsmall : L ≤ recursionThreshold
      · exact (hinitial hL hP hY1).trans
          ((initial_small_scale_payment hL hP hPL hY0.le
            (recursionWeight_le_square hL hP) hsmall).trans hhalf)
      have hlarge := le_of_not_ge hsmall
      by_cases hhigh : L ^ (1 - 2 * d) ≤ P
      · exact (hinitial hL hP hY1).trans
          ((initial_high_frequency_payment hL hP hPL hY0.le
            (recursionWeight_le_level_of_high hL0 hP0 hhigh)).trans hhalf)
      have hlow : P ≤ L ^ (1 - 2 * d) := (lt_of_not_ge hhigh).le
      apply periodicRecursion_exchange_step row hlarge hP hPL hlow
      intro i
      have hi := exchangedLevel_ge_frequency hL0 hP hlow i
      have hL2 : 2 ≤ L := recursionThreshold_ge_two.trans hlarge
      have hdec : ⌈exchangedLevel L i⌉₊ < n := by
        rw [← hn]
        exact ceil_rank_decreases hL2 (by linarith) (recursion_level_shrinks hlarge i)
      exact ih _ hdec _ _ rfl hi.1 hP hi.2
  exact aux ⌈L⌉₊ L P rfl hL hP hPL

set_option maxHeartbeats 1200000 in
theorem periodicInterval_average_bound_of_initial
    (hinitial : ∀ {L P Y : ℝ} (_hL : 1 ≤ L) (_hP : 1 ≤ P) (hY : 1 ≤ Y),
      periodicIntervalSup row L Y P (zero_lt_one.trans_le hY) ≤
        initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y))
    {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    periodicIntervalSup row L (L ^ (2 : ℕ) / P) P (by positivity) ≤
      averageConstant * L ^ (1 + 5 * d) * P := by
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := recursionWeight_pos hL0 hP0
  have hYle : recursionWeight L P ≤ L ^ (2 : ℕ) / P := by
    apply div_le_div_of_nonneg_right _ hP0.le
    have hp := Real.rpow_le_rpow_of_exponent_le hL (show 2 - 2 * d ≤ (2 : ℝ) by
      have := d_pos
      linarith)
    simpa only [Real.rpow_two] using hp
  have hratio : (L ^ (2 : ℕ) / P) / recursionWeight L P = L ^ (2 * d) := by
    have hpow : L ^ (2 : ℕ) = L ^ (2 - 2 * d) * L ^ (2 * d) := by
      calc
        _ = L ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
        _ = L ^ ((2 - 2 * d) + 2 * d) := by congr 1; ring
        _ = _ := Real.rpow_add hL0 _ _
    unfold recursionWeight
    rw [hpow]
    field_simp
  have hsqrt : ((L ^ (2 : ℕ) / P) / recursionWeight L P) ^ (1 / 2 : ℝ) = L ^ d := by
    rw [hratio, ← Real.rpow_mul hL0.le, show (2 * d) * (1 / 2 : ℝ) = d by ring]
  calc
    _ ≤ ((L ^ (2 : ℕ) / P) / recursionWeight L P) ^ (1 / 2 : ℝ) *
        periodicIntervalSup row L (recursionWeight L P) P hY0 :=
      periodicIntervalSup_scale_of_le row L hP0 hY0 hYle
    _ ≤ ((L ^ (2 : ℕ) / P) / recursionWeight L P) ^ (1 / 2 : ℝ) *
        (averageConstant * L ^ (1 + 4 * d) * P) :=
      mul_le_mul_of_nonneg_left (periodicInterval_preliminary_bound_of_initial row hinitial hL hP hPL)
        (Real.rpow_nonneg (by positivity) _)
    _ = averageConstant * (L ^ d * L ^ (1 + 4 * d)) * P := by rw [hsqrt]; ring
    _ = averageConstant * L ^ (d + (1 + 4 * d)) * P := by rw [← Real.rpow_add hL0]
    _ = _ := by congr 2; ring

set_option maxHeartbeats 1200000 in
theorem periodicInterval_average_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    periodicIntervalSup row L (L ^ 2 / P) P
      (div_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
      averageConstant * L ^ (1 + 5 * d) * P := by
  exact periodicInterval_average_bound_of_initial row
    (fun hL hP hY => periodicInterval_initial_bound row hL hP hY) hL hP hPL

end
end Chen1715.Li.Row

end PartLiAverage
