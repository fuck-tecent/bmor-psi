import Mathlib.Analysis.Complex.Exponential
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Conjectures.Erdos.P708.Part037
import Conjectures.Erdos.P708.Part039
import Conjectures.Erdos.P708.Part040
import Conjectures.Erdos.P708.Part041
import Conjectures.Erdos.P708.Part042
import Conjectures.Erdos.P708.Part043
import Conjectures.Erdos.P708.Part044

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- StampTrace.lean
section
namespace Erdos708.Stamps
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chunks : List Chunk := [page000,page001,page002,page003,page004,page005,page006,page007,page008,page009,
  page010,page011,page012,page013,page014,page015,page016,page017,page018,page019,
  page020,page021,page022,page023,page024,page025,page026,page027,page028,page029,
  page030,page031,page032,page033,page034,page035,page036,page037,page038,page039,
  page040,page041,page042,page043,page044,page045,page046,page047,page048,page049,
  page050,page051,page052,page053,page054,page055,page056,page057,page058,page059,
  page060,page061,page062,page063,page064,page065,page066,page067,page068,page069,
  page070,page071,page072,page073,page074,page075,page076,page077,page078,page079,
  page080,page081,page082,page083,page084,page085,page086,page087,page088,page089,
  page090,page091,page092,page093,page094,page095,page096,page097,page098,page099,
  page100,page101,page102,page103,page104,page105,page106,page107,page108,page109,
  page110,page111,page112,page113,page114,page115,page116,page117,page118,page119,
  page120,page121,page122,page123,page124,page125,page126,page127,page128,page129,
  page130,page131,page132,page133,page134,page135,page136,page137,page138,page139,
  page140,page141,page142,page143,page144,page145,page146,page147,page148,page149,
  page150,page151,page152,page153,page154,page155,page156,page157,page158,page159,
  page160,page161,page162,page163,page164,page165,page166,page167,page168,page169,
  page170,page171,page172,page173,page174,page175,page176,page177,page178,page179,
  page180,page181,page182,page183,page184]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def stop : State := ⟨249989,22044,118524818979253525,118524818979469050,22191⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem connected : linked initial chunks stop = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : List.Forall Chunk.good chunks :=
  And.intro page000_ok (
  And.intro page001_ok (
  And.intro page002_ok (
  And.intro page003_ok (
  And.intro page004_ok (
  And.intro page005_ok (
  And.intro page006_ok (
  And.intro page007_ok (
  And.intro page008_ok (
  And.intro page009_ok (
  And.intro page010_ok (
  And.intro page011_ok (
  And.intro page012_ok (
  And.intro page013_ok (
  And.intro page014_ok (
  And.intro page015_ok (
  And.intro page016_ok (
  And.intro page017_ok (
  And.intro page018_ok (
  And.intro page019_ok (
  And.intro page020_ok (
  And.intro page021_ok (
  And.intro page022_ok (
  And.intro page023_ok (
  And.intro page024_ok (
  And.intro page025_ok (
  And.intro page026_ok (
  And.intro page027_ok (
  And.intro page028_ok (
  And.intro page029_ok (
  And.intro page030_ok (
  And.intro page031_ok (
  And.intro page032_ok (
  And.intro page033_ok (
  And.intro page034_ok (
  And.intro page035_ok (
  And.intro page036_ok (
  And.intro page037_ok (
  And.intro page038_ok (
  And.intro page039_ok (
  And.intro page040_ok (
  And.intro page041_ok (
  And.intro page042_ok (
  And.intro page043_ok (
  And.intro page044_ok (
  And.intro page045_ok (
  And.intro page046_ok (
  And.intro page047_ok (
  And.intro page048_ok (
  And.intro page049_ok (
  And.intro page050_ok (
  And.intro page051_ok (
  And.intro page052_ok (
  And.intro page053_ok (
  And.intro page054_ok (
  And.intro page055_ok (
  And.intro page056_ok (
  And.intro page057_ok (
  And.intro page058_ok (
  And.intro page059_ok (
  And.intro page060_ok (
  And.intro page061_ok (
  And.intro page062_ok (
  And.intro page063_ok (
  And.intro page064_ok (
  And.intro page065_ok (
  And.intro page066_ok (
  And.intro page067_ok (
  And.intro page068_ok (
  And.intro page069_ok (
  And.intro page070_ok (
  And.intro page071_ok (
  And.intro page072_ok (
  And.intro page073_ok (
  And.intro page074_ok (
  And.intro page075_ok (
  And.intro page076_ok (
  And.intro page077_ok (
  And.intro page078_ok (
  And.intro page079_ok (
  And.intro page080_ok (
  And.intro page081_ok (
  And.intro page082_ok (
  And.intro page083_ok (
  And.intro page084_ok (
  And.intro page085_ok (
  And.intro page086_ok (
  And.intro page087_ok (
  And.intro page088_ok (
  And.intro page089_ok (
  And.intro page090_ok (
  And.intro page091_ok (
  And.intro page092_ok (
  And.intro page093_ok (
  And.intro page094_ok (
  And.intro page095_ok (
  And.intro page096_ok (
  And.intro page097_ok (
  And.intro page098_ok (
  And.intro page099_ok (
  And.intro page100_ok (
  And.intro page101_ok (
  And.intro page102_ok (
  And.intro page103_ok (
  And.intro page104_ok (
  And.intro page105_ok (
  And.intro page106_ok (
  And.intro page107_ok (
  And.intro page108_ok (
  And.intro page109_ok (
  And.intro page110_ok (
  And.intro page111_ok (
  And.intro page112_ok (
  And.intro page113_ok (
  And.intro page114_ok (
  And.intro page115_ok (
  And.intro page116_ok (
  And.intro page117_ok (
  And.intro page118_ok (
  And.intro page119_ok (
  And.intro page120_ok (
  And.intro page121_ok (
  And.intro page122_ok (
  And.intro page123_ok (
  And.intro page124_ok (
  And.intro page125_ok (
  And.intro page126_ok (
  And.intro page127_ok (
  And.intro page128_ok (
  And.intro page129_ok (
  And.intro page130_ok (
  And.intro page131_ok (
  And.intro page132_ok (
  And.intro page133_ok (
  And.intro page134_ok (
  And.intro page135_ok (
  And.intro page136_ok (
  And.intro page137_ok (
  And.intro page138_ok (
  And.intro page139_ok (
  And.intro page140_ok (
  And.intro page141_ok (
  And.intro page142_ok (
  And.intro page143_ok (
  And.intro page144_ok (
  And.intro page145_ok (
  And.intro page146_ok (
  And.intro page147_ok (
  And.intro page148_ok (
  And.intro page149_ok (
  And.intro page150_ok (
  And.intro page151_ok (
  And.intro page152_ok (
  And.intro page153_ok (
  And.intro page154_ok (
  And.intro page155_ok (
  And.intro page156_ok (
  And.intro page157_ok (
  And.intro page158_ok (
  And.intro page159_ok (
  And.intro page160_ok (
  And.intro page161_ok (
  And.intro page162_ok (
  And.intro page163_ok (
  And.intro page164_ok (
  And.intro page165_ok (
  And.intro page166_ok (
  And.intro page167_ok (
  And.intro page168_ok (
  And.intro page169_ok (
  And.intro page170_ok (
  And.intro page171_ok (
  And.intro page172_ok (
  And.intro page173_ok (
  And.intro page174_ok (
  And.intro page175_ok (
  And.intro page176_ok (
  And.intro page177_ok (
  And.intro page178_ok (
  And.intro page179_ok (
  And.intro page180_ok (
  And.intro page181_ok (
  And.intro page182_ok (
  And.intro page183_ok (page184_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tape := chunks.flatMap Chunk.data
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trace : run initial tape = (stop,true) := chain checked connected
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem final_cell : covers stop Erdos708.ElementaryRamp.limit = true := by decide +kernel
end Erdos708.Stamps
end

-- SlimRealKappa.lean
section
namespace Erdos708.Slim
open Real
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem real_harmonic_step (n : ℕ) :
    (harmonic (n+1):ℝ) = (harmonic n:ℝ)+1/(n+1:ℝ) := by
  rw [harmonic_succ]
  push_cast
  rw [one_div]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem real_euler_coarse (n : ℕ) (hn : 1000 ≤ n) :
    eulerMascheroniConstant ≤ (harmonic n:ℝ)-log n ∧
      (harmonic n:ℝ)-log n ≤ eulerMascheroniConstant+1/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
  rw [eulerMascheroniSeq', ite_eq_right (by omega)] at hl
  refine ⟨hl,?_⟩
  have hu := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  unfold eulerMascheroniSeq at hu
  have ht := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < ((n:ℝ)+1)/n)
  rw [Real.log_div (by positivity) hn'.ne',add_div,div_self hn'.ne'] at ht
  linarith only [hu,ht]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem actual_kappa :
    (kl:ℝ) ≤ S*Real.exp (-Real.eulerMascheroniConstant) ∧
    S*Real.exp (-Real.eulerMascheroniConstant) ≤ kh :=
  kappa_of_correction actual_series Real.strictMonoOn_log (Real.exp_pos _)
    (Real.log_exp _) (H := fun n => (harmonic n:ℝ)) (by simp)
    real_harmonic_step (euler_bracket (H := fun n => (harmonic n:ℝ)) (L := Real.log) (γ := Real.eulerMascheroniConstant) real_harmonic_step real_euler_coarse actual_local)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem actual_gamma :
    57/100 ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ 58/100 := by
  have cert : (0 < kl ∧ kl ≤ S ∧ S ≤ 2*kl) ∧ (0 < kh ∧ kh ≤ S ∧ S ≤ 2*kh) ∧
      57*S ≤ 100*lowLog S kh ∧ 100*(lowLog S kl+10000) ≤ 58*S := by decide +kernel
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩,lo,hi⟩ := cert
  have hl : 57*(S:ℝ) ≤ 100*(lowLog S kh:ℝ) := by exact_mod_cast lo
  have hu : 100*((lowLog S kl:ℝ)+10000) ≤ 58*(S:ℝ) := by exact_mod_cast hi
  have h₁ := (lowLog_bounds actual_series d e f).1
  have h₂ := (lowLog_bounds actual_series a b c).2
  have hs := Erdos708.ProductClock.Spos
  have h₃ := Real.log_le_log (by exact_mod_cast a : (0:ℝ) < kl) actual_kappa.1
  have h₄ := Real.log_le_log (mul_pos hs (Real.exp_pos _)) actual_kappa.2
  rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp] at h₃ h₄
  constructor
  · apply le_of_mul_le_mul_left _ hs
    linarith only [hl,h₁,mul_le_mul_of_nonneg_left h₄ hs.le]
  · apply le_of_mul_le_mul_left _ hs
    linarith only [hu,h₂,mul_le_mul_of_nonneg_left h₃ hs.le]
end Erdos708.Slim
end

-- SlimExponential.lean
section
namespace Erdos708.Buchstab
open Finset
private theorem coeff_eq (m j : ℕ) :
    coeff m j = (-1/(m:ℝ))^j / (j.factorial:ℝ) := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    rw [coeff,ih,pow_succ,Nat.factorial_succ]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
theorem exponential_calibrated : Calibrated (fun m => Real.exp (-1/(m:ℝ))) := by
  intro m hm ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  refine ⟨N,fun n hn => ?_⟩
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hx : |(-1:ℝ)/m| ≤ 1 := by
    rw [abs_div,abs_neg,abs_one,abs_of_pos (by linarith : (0:ℝ) < m)]
    exact one_div_le_one_div_of_le zero_lt_one hm' |>.trans (by norm_num)
  have hh : 2/ε < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hn' : 0 < (n:ℝ) := (by positivity : (0:ℝ) < 2/ε).trans hh
  have hnf : (n:ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
  have hn1 : 1 ≤ (n:ℝ) := by
    have h : 0 < n := by exact_mod_cast hn'
    exact_mod_cast h
  simp only [coeff_eq]
  rw [abs_sub_comm]
  apply (Real.exp_bound hx (by exact_mod_cast hn' : 0 < n)).trans
  apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hx))
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (n.factorial:ℝ)*n)).mpr
  push_cast
  have ha : 2 ≤ ε*(n.factorial:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp (hh.trans_le hnf)).le
  linarith only [mul_le_mul_of_nonneg_right ha hn'.le,hn1]
end Erdos708.Buchstab
end

-- SlimEulerValue.lean
section
namespace Erdos708.Buchstab
open Filter Real Topology
private theorem value_exp (n : ℕ) :
    value (fun m => Real.exp (-1/(m:ℝ))) n = Real.exp (-(harmonic n:ℝ)) := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value,ih,← Real.exp_add,harmonic_succ]
    push_cast
    congr 1
    ring
theorem actual_euler_value : EulerValue (Real.exp (-Real.eulerMascheroniConstant)) := by
  refine ⟨_,exponential_calibrated,?_⟩
  have ht := Real.tendsto_harmonic_sub_log.neg.rexp
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨N+1,fun n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hu := hN n (by omega)
  change dist (Real.exp (-((harmonic n:ℝ)-log n)))
    (Real.exp (-Real.eulerMascheroniConstant)) < ε at hu
  rw [neg_sub,sub_eq_add_neg (Real.log n),Real.exp_add,Real.exp_log hn',Real.dist_eq] at hu
  dsimp only
  rw [value_exp]
  exact hu.le
end Erdos708.Buchstab
end

-- StampActual.lean
section
namespace Erdos708.Stamps
open Erdos708.ProductClock Erdos708.ProductClock.Moment Real
open Erdos708.Slim Erdos708.Buchstab Erdos708.FloorKernels ArithmeticFunction
theorem actual {R : ℕ → ℝ}
    (D : RampData vonMangoldt (Real.exp (-eulerMascheroniConstant)) eulerMascheroniConstant R) :
    NumericalInputs (Real.exp (-eulerMascheroniConstant))
      (Signed vonMangoldt eulerMascheroniConstant)
      (trajectory vonMangoldt eulerMascheroniConstant R) :=
  assembled complete_floor D (Real.exp_pos _) (Real.log_exp _) actual_euler_value actual_kappa actual_gamma
    trace rfl final_cell
end Erdos708.Stamps
end

-- MomentConcrete.lean
section
namespace Erdos708.ElementaryRamp
open Finset Erdos708.ProductClock
noncomputable section
def finiteMoment (n : ℕ) : ℝ := ∑ p ∈ under (n+1), kFactor p
theorem finiteMoment600 : finiteMoment 600 = 0 := by
  apply sum_eq_zero
  intro p hp
  have h := (mem_filter.mp hp).1
  rw [mem_range] at h
  exact ite_eq_right (by omega)
theorem finiteMoment_step (n : ℕ) :
    finiteMoment (n+1) = finiteMoment n +
      if (n+1).Prime then kFactor (n+1) else 0 := by
  unfold finiteMoment under
  rw [range_add_one]
  by_cases hp : (n+1).Prime <;> simp [filter_insert,hp,add_comm]
theorem finiteMoment_anchor :
    (41/1000:ℝ) ≤ finiteMoment limit ∧ finiteMoment limit ≤ 43/1000 := by
  have hh : allPrimes.Nodup := enum_nodup (join all_checked linked).2.1
  have hq : allPrimes.toFinset = under (limit+1) := by
    ext q
    simp only [List.mem_toFinset, exact_labels, under, mem_filter,mem_range]
    constructor <;> rintro ⟨h1,h2⟩
    · exact ⟨by omega,h1⟩
    · exact ⟨h2,by omega⟩
  have h := K_anchor
  rw [realK,← List.sum_toFinset _ hh,hq] at h
  exact h
private theorem enclosure : LogEnclosure Real.log where
  nonneg := fun _ hp ↦ Real.log_nonneg (by exact_mod_cast hp)
  lower := fun p hp _ ↦ by
    have h : (logLo p:ℝ)/scale ≤ Real.log p :=
      (Erdos708.Slim.binary_bounds Erdos708.Slim.actual_series hp).1
    simpa only [mul_comm] using (div_le_iff₀ (by norm_num [scale,Erdos708.Slim.S])).mp h
  upper := fun p hp _ ↦ by
    have h : Real.log p ≤ (logHi p:ℝ)/scale :=
      (Erdos708.Slim.binary_bounds Erdos708.Slim.actual_series hp).2
    simpa only [mul_comm] using (le_div_iff₀ (by norm_num [scale,Erdos708.Slim.S])).mp h
open Erdos708.Slim Erdos708.ProductClock.Moment
open Erdos708.FloorKernels (tail)
theorem actual_finite_clock {κ : ℝ} (hκ : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    {n : ℕ} (hn : 600 ≤ n) (hY : n+1 ≤ limit)
    (hp : (n+1).Prime) :
    Real.log (n+1:ℕ) ≤ 1/(density n/κ) ∧
      1/(density (n+1)/κ) ≤ Real.log (n+1:ℕ)+6/100 := by
  have hm := (exact_labels (n+1)).mpr ⟨hp,hY⟩
  obtain ⟨a,b,he⟩ := List.append_of_mem hm
  have h := finite_clock_bounds enclosure hκ.1 hκ.2 he (by omega)
  have h0 : realV a = density n :=
    (realV_pre he).trans (density_prod n).symm
  have h1 : realV a*vFactor (n+1) = density (n+1) := by
    rw [h0,density,ite_eq_left hp]
    have hn0 : 0 < ((n+1:ℕ):ℝ) := by positivity
    unfold vFactor
    rw [Nat.add_sub_cancel]
    push_cast at hn0 ⊢
    have hq : (n:ℝ)/((n:ℝ)+1) = 1 - 1/((n:ℝ)+1) := by field_simp;ring
    rw [hq]
    ring
  rw [h1,h0] at h
  simpa only [one_div,inv_div] using h
theorem actual_ramp {a : ℕ → ℝ} {κ γ : ℝ} (hκ : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (he : |Signed a γ 250000| ≤ 1/1000)
    (hf : -262/1000 ≤ tail Real.log 250000 - Primitive a γ 250000 ∧
      tail Real.log 250000 - Primitive a γ 250000 ≤ -259/1000) :
    RampData a κ γ finiteMoment := by
  have J : Recip.LocalLogs Real.log := fun _ ↦ actual_log_bounds
  have ht : TableLogs Real.log := fun _ _ hp hq ↦ J _ (by omega) (by omega)
  refine ⟨finiteMoment600,(start_density J.real ht hκ).2,?_,?_,?_,?_,finiteMoment_anchor,he,hf⟩
  · intro n _ _ hp
    rw [finiteMoment_step,ite_eq_right hp,add_zero]
  · intro n hn _ hp
    rw [finiteMoment_step,ite_eq_left hp,kFactor,ite_eq_left (by omega : 600 < n+1)]
  · intro n hn h hp
    exact (actual_finite_clock hκ hn h hp).1
  · intro n hn h hp
    exact (actual_finite_clock hκ hn h hp).2
end
end Erdos708.ElementaryRamp
end
