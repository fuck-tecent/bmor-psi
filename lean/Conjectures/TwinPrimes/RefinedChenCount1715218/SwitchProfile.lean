import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

section PartSieveProfile

open Real Set MeasureTheory intervalIntegral BuchstabSwitching

namespace ChenTriangle

/-- Integer-valued enclosure arrays for the two delay-equation profiles. -/
structure ProfileData where
  grid : ℕ
  scale : ℕ
  ul : ℕ → ℕ
  uu : ℕ → ℕ
  ll : ℕ → ℕ
  lu : ℕ → ℕ

noncomputable def ProfileData.coordinate (P : ProfileData) (j : ℕ) : ℝ := (j:ℝ)/P.grid

def ProfileData.Covers (P : ProfileData) (j : ℕ) : Prop :=
  let x := P.coordinate j
  (P.ul j : ℝ)/P.scale ≤ x*buchstabF 2 x ∧ x*buchstabF 2 x ≤ (P.uu j:ℝ)/P.scale ∧
  (P.ll j : ℝ)/P.scale ≤ x*buchstabf 2 x ∧ x*buchstabf 2 x ≤ (P.lu j:ℝ)/P.scale

def ProfileData.Seed (P : ProfileData) : Prop :=
  ∀ j : ℕ, P.grid ≤ j → j ≤ 2*P.grid →
    P.ul j = 2*P.scale ∧ P.uu j = 2*P.scale ∧ P.ll j = 0 ∧ P.lu j = 0

def ProfileData.Step (P : ProfileData) (i : ℕ) : Prop :=
  let j := i-P.grid
  P.ul (i+1) ≤ P.ul i + P.ll j/(j:ℕ) ∧
  P.uu i + (P.lu (j+1)+j)/(j+1) ≤ P.uu (i+1) ∧
  P.ll (i+1) ≤ P.ll i + P.ul (j+1)/(j+1) ∧
  P.lu i + (P.uu j+j-1)/j ≤ P.lu (i+1)

theorem seed_cover {P : ProfileData} (hg : 0 < P.grid) (hS : 0 < P.scale)
    (h : P.Seed) {j : ℕ} (hj : P.grid ≤ j) (hj' : j ≤ 2*P.grid) : P.Covers j := by
  obtain ⟨hu,hv,hl,hm⟩ := h j hj hj'
  have hgrid : 0 < (P.grid:ℝ) := by exact_mod_cast hg
  have hs : 0 < (P.scale:ℝ) := by exact_mod_cast hS
  have hx : 0 < P.coordinate j := by
    unfold ProfileData.coordinate
    exact div_pos (Nat.cast_pos.mpr (hg.trans_le hj)) hgrid
  have hx' : P.coordinate j ≤ 2 := by
    apply (div_le_iff₀ hgrid).mpr
    exact_mod_cast hj'
  dsimp only [ProfileData.Covers]
  rw [hu,hv,hl,hm,buchstabF_on_zero_two 2 hx hx',buchstabf_le_two 2 hx']
  push_cast
  field_simp
  norm_num

private theorem floor_div_real {a b : ℕ} (hb : 0 < b) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  let h := Nat.div_mul_le_self a b
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  apply (le_div_iff₀ hb').mpr
  exact_mod_cast h

private theorem real_le_ceil_div {a b : ℕ} (hb : 0 < b) : (a:ℝ)/b ≤ (((a+b-1)/b:ℕ):ℝ) := by
  have h : a ≤ (a+b-1)/b*b := by
    let k := (a+b-1)/b
    have h' := Nat.lt_mul_div_succ (a+b-1) hb
    change a+b-1 < b*(k+1) at h'
    change a ≤ k*b
    rw [Nat.mul_add, mul_one, mul_comm b k] at h'
    omega
  apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
  exact_mod_cast h

private theorem normalized_rec {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y*buchstabF 2 y - x*buchstabF 2 x = ∫ t in x..y, buchstabf 2 (t-1) ∧
    y*buchstabf 2 y - x*buchstabf 2 x = ∫ t in x..y, buchstabF 2 (t-1) :=
  ⟨buchstabF_integral_eq 2 hx hxy,buchstabf_integral_eq 2 hx hxy⟩

private theorem coord_diff (P : ProfileData) (i : ℕ) :
    P.coordinate (i+1)-P.coordinate i = 1/(P.grid:ℝ) := by
  unfold ProfileData.coordinate
  push_cast
  ring

private theorem coord_sub {P : ProfileData} (hg : 0 < P.grid) {i : ℕ} (hi : P.grid ≤ i) :
    P.coordinate (i-P.grid) = P.coordinate i-1 := by
  have hn : (P.grid:ℝ) ≠ 0 := (Nat.cast_pos.mpr hg).ne'
  unfold ProfileData.coordinate
  rw [Nat.cast_sub hi, sub_div, div_self hn]

private theorem coord_pos {P : ProfileData} (hg : 0 < P.grid) {i : ℕ} (hi : 0 < i) :
    0 < P.coordinate i :=
  div_pos (by exact_mod_cast hi) (by exact_mod_cast hg)

private theorem step_cover {P : ProfileData} (hg : 0 < P.grid) (hS : 0 < P.scale)
    {i : ℕ} (hi : 2*P.grid ≤ i)
    (h : P.Step i) (h₀ : P.Covers i) (h₁ : P.Covers (i-P.grid))
    (h₂ : P.Covers (i-P.grid+1)) : P.Covers (i+1) := by
  let j := i-P.grid
  let x := P.coordinate i
  let y := P.coordinate (i+1)
  have hs : 0 < (P.scale:ℝ) := by exact_mod_cast hS
  have hg' : 0 < (P.grid:ℝ) := by exact_mod_cast hg
  have hj : 0 < j := by dsimp [j]; omega
  have h₁' : P.coordinate j = x-1 := coord_sub hg (by omega)
  have h₂' : P.coordinate (j+1) = y-1 := by
    have he : j+1 = i+1-P.grid := by dsimp [j]; omega
    rw [he]
    exact coord_sub hg (by omega)
  have hdx : y-x = 1/(P.grid:ℝ) := coord_diff P i
  have hx : 2 ≤ x := by
    apply (le_div_iff₀ hg').mpr
    exact_mod_cast hi
  have hxy : x ≤ y := by linarith [one_div_pos.mpr hg']
  have hf := buchstabf_monotoneOn (c := 2) (by norm_num)
  have hF := buchstabF_antitoneOn (c := 2) (by norm_num)
  obtain ⟨hu,hl⟩ := normalized_rec hx hxy
  have hf' : IntervalIntegrable (fun t => buchstabf 2 (t-1)) volume x y := by
    apply ContinuousOn.intervalIntegrable
    apply (buchstabf_continuousOn 2).comp (continuous_sub_right _).continuousOn
    intro t ht
    rw [uIcc_of_le hxy] at ht
    simp only [mem_Ioi]
    linarith [ht.1]
  have hF' : IntervalIntegrable (fun t => buchstabF 2 (t-1)) volume x y := by
    apply ContinuousOn.intervalIntegrable
    apply (buchstabF_continuousOn 2).comp (continuous_sub_right _).continuousOn
    intro t ht
    rw [uIcc_of_le hxy] at ht
    simp only [mem_Ioi]
    linarith [ht.1]
  have hpos (t : ℝ) (ht : x ≤ t) : t-1 ∈ Ioi (0:ℝ) := by show 0 < t-1; linarith
  have hflo := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (c := buchstabf 2 (x-1))) hf'
    (fun t ht => hf (hpos x le_rfl) (hpos t ht.1) (by linarith [ht.1]))
  have hfhi := intervalIntegral.integral_mono_on hxy hf'
    (intervalIntegrable_const (c := buchstabf 2 (y-1)))
    (fun t ht => hf (hpos t ht.1) (hpos y hxy) (by linarith [ht.2]))
  have hFlo := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (c := buchstabF 2 (y-1))) hF'
    (fun t ht => hF (hpos t ht.1) (hpos y hxy) (by linarith [ht.2]))
  have hFhi := intervalIntegral.integral_mono_on hxy hF'
    (intervalIntegrable_const (c := buchstabF 2 (x-1)))
    (fun t ht => hF (hpos x le_rfl) (hpos t ht.1) (by linarith [ht.1]))
  rw [intervalIntegral.integral_const, smul_eq_mul, hdx, ← hu] at hflo hfhi
  rw [intervalIntegral.integral_const, smul_eq_mul, hdx, ← hl] at hFlo hFhi
  have hbr (k : ℕ) (hk : 0 < k) (a : ℕ) (F : ℝ) :
      (a:ℝ)/P.scale ≤ P.coordinate k*F ↔ (a:ℝ)/k/P.scale ≤ (1/(P.grid:ℝ))*F := by
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [ProfileData.coordinate, div_right_comm, div_le_iff₀ hk']
    ring_nf
  have hbra (k : ℕ) (hk : 0 < k) (a : ℕ) (F : ℝ) :
      P.coordinate k*F ≤ (a:ℝ)/P.scale ↔ (1/(P.grid:ℝ))*F ≤ (a:ℝ)/k/P.scale := by
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [ProfileData.coordinate, div_right_comm, le_div_iff₀ hk']
    ring_nf
  obtain ⟨hA,hB,hC,hD⟩ := h₀
  obtain ⟨h₁A,h₁B,h₁C,h₁D⟩ := h₁
  obtain ⟨h₂A,h₂B,h₂C,h₂D⟩ := h₂
  obtain ⟨ha,hb,hc,hd⟩ := h
  change _ ≤ P.ul i + P.ll j/j at ha
  change P.uu i + (P.lu (j+1)+j)/(j+1) ≤ _ at hb
  change _ ≤ P.ll i + P.ul (j+1)/(j+1) at hc
  change P.lu i + (P.uu j+j-1)/j ≤ _ at hd
  change (P.ul i:ℝ)/P.scale ≤ x*buchstabF 2 x at hA
  change x*buchstabF 2 x ≤ (P.uu i:ℝ)/P.scale at hB
  change (P.ll i:ℝ)/P.scale ≤ x*buchstabf 2 x at hC
  change x*buchstabf 2 x ≤ (P.lu i:ℝ)/P.scale at hD
  have hceil (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ (((a+b-1)/b:ℕ):ℝ) := real_le_ceil_div hb
  refine ⟨?_,?_,?_,?_⟩
  · have hp := (hbr j hj _ _).mp h₁C
    rw [h₁'] at hp
    have hcast : (P.ul (i+1):ℝ)/P.scale ≤ (P.ul i:ℝ)/P.scale+((P.ll j/j:ℕ):ℝ)/P.scale := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hs.le; exact_mod_cast ha
    have hflo' := div_le_div_of_nonneg_right (floor_div_real (a := P.ll j) hj) hs.le
    change _ ≤ y*buchstabF 2 y
    linarith
  · have hp := (hbra (j+1) (by omega) _ _).mp h₂D
    rw [h₂'] at hp
    have hcast : (P.uu i:ℝ)/P.scale+(((P.lu (j+1)+j)/(j+1):ℕ):ℝ)/P.scale ≤ (P.uu (i+1):ℝ)/P.scale := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hs.le; exact_mod_cast hb
    have hc := hceil (P.lu (j+1)) (j+1) (by omega)
    rw [show P.lu (j+1)+(j+1)-1=P.lu (j+1)+j by omega] at hc
    have hc' := div_le_div_of_nonneg_right hc hs.le
    change y*buchstabF 2 y ≤ _
    linarith
  · have hp := (hbr (j+1) (by omega) _ _).mp h₂A
    rw [h₂'] at hp
    have hcast : (P.ll (i+1):ℝ)/P.scale ≤ (P.ll i:ℝ)/P.scale+((P.ul (j+1)/(j+1):ℕ):ℝ)/P.scale := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hs.le; exact_mod_cast hc
    have hflo' := div_le_div_of_nonneg_right (floor_div_real (a := P.ul (j+1)) (show 0 < j+1 by omega)) hs.le
    change _ ≤ y*buchstabf 2 y
    linarith
  · have hp := (hbra j hj _ _).mp h₁B
    rw [h₁'] at hp
    have hcast : (P.lu i:ℝ)/P.scale+(((P.uu j+j-1)/j:ℕ):ℝ)/P.scale ≤ (P.lu (i+1):ℝ)/P.scale := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hs.le; exact_mod_cast hd
    have hc' := div_le_div_of_nonneg_right (hceil (P.uu j) j hj) hs.le
    change y*buchstabf 2 y ≤ _
    linarith

theorem profile_covers {P : ProfileData} (hg : 0 < P.grid) (hS : 0 < P.scale)
    (hseed : P.Seed) (N : ℕ) (hstep : ∀ i, 2*P.grid ≤ i → i < N → P.Step i) :
    ∀ j, P.grid ≤ j → j ≤ N → P.Covers j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hN
    by_cases h₂ : j ≤ 2*P.grid
    · exact seed_cover hg hS hseed hj h₂
    · cases j with
      | zero => omega
      | succ i =>
        exact step_cover hg hS (by omega) (hstep i (by omega) (by omega))
          (ih i (by omega) (by omega) (by omega))
          (ih (i-P.grid) (by omega) (by omega) (by omega))
          (ih (i-P.grid+1) (by omega) (by omega) (by omega))

end ChenTriangle

end PartSieveProfile

section PartSieveProfileSlope

open MeasureTheory Real Set BuchstabSwitching
open scoped Topology

namespace ChenTriangle

theorem profile_lower_sub_le {x y w : ℝ} (hw : 2 ≤ w) (hx : w ≤ x) (hxy : x ≤ y) :
    buchstabf 2 y - buchstabf 2 x ≤
      (y-x)/y * (buchstabF 2 (w-1) - buchstabf 2 w) := by
  have hx₂ : 2 ≤ x := hw.trans hx
  have hy : 0 < y := by linarith
  have hf := buchstabf_monotoneOn (c := 2) (by norm_num)
  have hF := buchstabF_antitoneOn (c := 2) (by norm_num)
  have hfi : IntervalIntegrable (fun t => buchstabF 2 (t-1)) volume x y := by
    apply ContinuousOn.intervalIntegrable
    apply (buchstabF_continuousOn 2).comp (continuous_sub_right _).continuousOn
    intro t ht
    rw [uIcc_of_le hxy] at ht
    simp only [mem_Ioi]
    linarith [ht.1]
  have hint := intervalIntegral.integral_mono_on hxy hfi
    (intervalIntegrable_const (c := buchstabF 2 (w-1)))
    (fun t ht => hF (show w-1 ∈ Ioi (0:ℝ) by show 0<w-1; linarith)
      (show t-1 ∈ Ioi (0:ℝ) by show 0<t-1; linarith [ht.1]) (by linarith [ht.1]))
  rw [← buchstabf_integral_eq 2 hx₂ hxy, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hf' := hf (show w ∈ Ioi (0:ℝ) by show 0<w; linarith)
    (show x ∈ Ioi (0:ℝ) by show 0<x; linarith) hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hy]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hf')]

theorem profile_lower_sub_ge {x y w : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hw : y ≤ w) :
    (y-x)/y * (buchstabF 2 (w-1) - buchstabf 2 w) ≤
      buchstabf 2 y - buchstabf 2 x := by
  have hy : 0 < y := by linarith
  have hf := buchstabf_monotoneOn (c := 2) (by norm_num)
  have hF := buchstabF_antitoneOn (c := 2) (by norm_num)
  have hfi : IntervalIntegrable (fun t => buchstabF 2 (t-1)) volume x y := by
    apply ContinuousOn.intervalIntegrable
    apply (buchstabF_continuousOn 2).comp (continuous_sub_right _).continuousOn
    intro t ht
    rw [uIcc_of_le hxy] at ht
    simp only [mem_Ioi]
    linarith [ht.1]
  have hint := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (c := buchstabF 2 (w-1))) hfi
    (fun t ht => hF (show t-1 ∈ Ioi (0:ℝ) by show 0<t-1; linarith [ht.1])
      (show w-1 ∈ Ioi (0:ℝ) by show 0<w-1; linarith) (by linarith [ht.2]))
  rw [← buchstabf_integral_eq 2 hx hxy, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hf' := hf (show x ∈ Ioi (0:ℝ) by show 0<x; linarith)
    (show w ∈ Ioi (0:ℝ) by show 0<w; linarith) (hxy.trans hw)
  rw [div_mul_eq_mul_div, div_le_iff₀ hy]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hf')]

theorem profile_upper_sub_le {x y w : ℝ} (hw : 2 ≤ w) (hx : w ≤ x) (hxy : x ≤ y) :
    buchstabF 2 x - buchstabF 2 y ≤
      (y-x)/y * (buchstabF 2 w - buchstabf 2 (w-1)) := by
  have hx₂ : 2 ≤ x := hw.trans hx
  have hy : 0 < y := by linarith
  have hf := buchstabf_monotoneOn (c := 2) (by norm_num)
  have hF := buchstabF_antitoneOn (c := 2) (by norm_num)
  have hfi : IntervalIntegrable (fun t => buchstabf 2 (t-1)) volume x y := by
    apply ContinuousOn.intervalIntegrable
    apply (buchstabf_continuousOn 2).comp (continuous_sub_right _).continuousOn
    intro t ht
    rw [uIcc_of_le hxy] at ht
    simp only [mem_Ioi]
    linarith [ht.1]
  have hint := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (c := buchstabf 2 (w-1))) hfi
    (fun t ht => hf (show w-1 ∈ Ioi (0:ℝ) by show 0<w-1; linarith)
      (show t-1 ∈ Ioi (0:ℝ) by show 0<t-1; linarith [ht.1]) (by linarith [ht.1]))
  rw [← buchstabF_integral_eq 2 hx₂ hxy, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hF' := hF (show w ∈ Ioi (0:ℝ) by show 0<w; linarith)
    (show x ∈ Ioi (0:ℝ) by show 0<x; linarith) hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hy]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hF')]

theorem profile_upper_sub_ge {x y w : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hw : y ≤ w) :
    (y-x)/y * (buchstabF 2 w - buchstabf 2 (w-1)) ≤
      buchstabF 2 x - buchstabF 2 y := by
  have hy : 0 < y := by linarith
  have hf := buchstabf_monotoneOn (c := 2) (by norm_num)
  have hF := buchstabF_antitoneOn (c := 2) (by norm_num)
  have hfi : IntervalIntegrable (fun t => buchstabf 2 (t-1)) volume x y := by
    apply ContinuousOn.intervalIntegrable
    apply (buchstabf_continuousOn 2).comp (continuous_sub_right _).continuousOn
    intro t ht
    rw [uIcc_of_le hxy] at ht
    simp only [mem_Ioi]
    linarith [ht.1]
  have hint := intervalIntegral.integral_mono_on hxy hfi
    (intervalIntegrable_const (c := buchstabf 2 (w-1)))
    (fun t ht => hf (show t-1 ∈ Ioi (0:ℝ) by show 0<t-1; linarith [ht.1])
      (show w-1 ∈ Ioi (0:ℝ) by show 0<w-1; linarith) (by linarith [ht.2]))
  rw [← buchstabF_integral_eq 2 hx hxy, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hF' := hF (show x ∈ Ioi (0:ℝ) by show 0<x; linarith)
    (show w ∈ Ioi (0:ℝ) by show 0<w; linarith) (hxy.trans hw)
  rw [div_mul_eq_mul_div, div_le_iff₀ hy]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hF')]

end ChenTriangle

end PartSieveProfileSlope

section PartSieveFourthProfile

open MeasureTheory Real Set BuchstabSwitching

namespace ChenTriangle

theorem sieve_profile_lower_log {s : ℝ} (h₂ : 2 ≤ s) (h₄ : s ≤ 4) :
    buchstabf 2 s = 2 * Real.log (s - 1) / s := by
  have hs : 0 < s := by linarith
  have hs' : 0 < s - 1 := by linarith
  have hfun : (∫ t in (2 : ℝ)..s, buchstabF 2 (t - 1)) =
      ∫ t in (2 : ℝ)..s, 2 * (t - 1)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h₂] at ht
    change buchstabF 2 (t-1) = 2 * (t-1)⁻¹
    rw [buchstabF_on_zero_three 2 (by linarith [ht.1] : 0 < t-1) (by linarith [ht.2])]
    rw [div_eq_mul_inv]
  have hprim (t : ℝ) (ht : t ∈ uIcc (2 : ℝ) s) :
      HasDerivAt (fun t : ℝ => 2 * Real.log (t - 1)) (2 * (t - 1)⁻¹) t := by
    have ht' : 0 < t - 1 := by rw [uIcc_of_le h₂] at ht; linarith [ht.1]
    have hd := (Real.hasDerivAt_log ht'.ne').comp t ((hasDerivAt_id t).sub_const (1 : ℝ))
    simpa only [id_eq, mul_one, Function.comp_apply] using hd.const_mul (2 : ℝ)
  have hint : IntervalIntegrable (fun t : ℝ => 2 * (t - 1)⁻¹) volume 2 s := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply (continuous_sub_right (1 : ℝ)).continuousOn.inv₀
    intro t ht
    rw [uIcc_of_le h₂] at ht
    exact ne_of_gt (by linarith [ht.1])
  have hlt := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint
  have hh := buchstabf_integral_eq_from_two 2 h₂
  rw [hfun, hlt] at hh
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero, sub_zero,
    buchstabf_le_two 2 (show (2:ℝ) ≤ 2 by rfl), mul_zero, sub_zero] at hh
  apply (eq_div_iff hs.ne').mpr
  simpa only [mul_comm s, mul_zero, sub_zero] using hh

theorem sieve_profile_upper_ge_ratio {s : ℝ} (hs : 0 < s) :
    2 / s ≤ buchstabF 2 s := by
  by_cases h₃ : s ≤ 3
  · exact (buchstabF_on_zero_three 2 hs h₃).ge
  · have h₃' : (3 : ℝ) ≤ s := le_of_not_ge h₃
    have hint := buchstabF_integral_eq 2 (show (2:ℝ) ≤ 3 by norm_num) h₃'
    have hn : 0 ≤ ∫ t in (3:ℝ)..s, buchstabf 2 (t-1) :=
      intervalIntegral.integral_nonneg h₃' fun t _ =>
      buchstabf_nonneg (by norm_num : (0 : ℝ) ≤ 2) (t - 1)
    have hh := hn
    rw [← hint] at hh
    rw [buchstabF_on_zero_three 2 (by norm_num) le_rfl] at hh
    apply (div_le_iff₀ hs).mpr
    nlinarith only [hh]

theorem sieve_profile_gap_ge_ratio {s : ℝ} (hs : 1 ≤ s) (hs₅ : s ≤ 5) :
    (2 / s - 2 * max 0 (Real.log (s - 2)) / (s - 1)) ≤
      buchstabF 2 s - buchstabf 2 (s - 1) := by
  have hF := sieve_profile_upper_ge_ratio (show 0 < s by linarith)
  by_cases hs₃ : s ≤ 3
  · have h1 : 0 ≤ s - 1 := by linarith
    rw [buchstabf_le_two 2 (by linarith)]
    exact (sub_le_self _ (by positivity : 0 ≤ 2 * max 0 (Real.log (s - 2)) / (s - 1))).trans
      (by linarith)
  · rw [sieve_profile_lower_log (by linarith : 2 ≤ s - 1) (by linarith : s - 1 ≤ 4)]
    rw [show s - 1 - 1 = s - 2 by ring, max_eq_right (Real.log_nonneg (by linarith))]
    linarith

theorem sieve_profile_gap_fraction {s r : ℝ} (hs : 1 ≤ s) (hsr : s ≤ r)
    (hr₅ : r ≤ 5) (hr : 3 ≤ r) :
    (2 / s) * max 0 (1 - r * Real.log (r - 2) / (r - 1)) ≤
      buchstabF 2 s - buchstabf 2 (s - 1) := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ r - 2 by linarith)
  have hf : buchstabf 2 (s - 1) ≤ 2 * Real.log (r - 2) / (r - 1) := by
    have hrFormula := sieve_profile_lower_log (show 2 ≤ r-1 by linarith) (show r-1 ≤ 4 by linarith)
    rw [show r - 1 - 1 = r - 2 by ring] at hrFormula
    rw [← hrFormula]
    by_cases h : s - 1 ≤ 2
    · rw [buchstabf_le_two 2 h]
      exact buchstabf_nonneg (by norm_num) (r-1)
    · exact buchstabf_monotoneOn (c := 2) (by norm_num)
        (show s-1 ∈ Ioi (0:ℝ) by show 0 < s-1; linarith)
        (show r-1 ∈ Ioi (0:ℝ) by exact hr1) (by linarith)
  have hf₀ : buchstabf 2 (s - 1) ≤ buchstabF 2 s := by
    by_cases h : 0 < s-1
    · exact (buchstabf_monotoneOn (c:=2) (by norm_num) h hs0 (show s-1 ≤ s by linarith)).trans
        (buchstabf_lt_buchstabF (by norm_num) hs0).le
    · rw [buchstabf_le_two 2 (by linarith)]
      exact (buchstabF_pos (by norm_num : (0:ℝ)<2) hs0).le
  have hF := sieve_profile_upper_ge_ratio hs0
  have hc : 2 * Real.log (r - 2) / (r - 1) ≤
      (2 / s) * (r * Real.log (r - 2) / (r - 1)) := by
    have h := mul_le_mul_of_nonneg_right hsr (show 0 ≤ 2 * Real.log (r - 2) by positivity)
    have he : 2 * Real.log (r - 2) / (r - 1) =
        (s * (2 * Real.log (r - 2))) / (s * (r - 1)) := by field_simp
    rw [he, show 2 / s * (r * Real.log (r - 2) / (r - 1)) =
      (r * (2 * Real.log (r - 2))) / (s * (r - 1)) by field_simp]
    exact div_le_div_of_nonneg_right h (mul_nonneg hs0.le hr1.le)
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  apply max_le (sub_nonneg.mpr hf₀)
  nlinarith only [hf, hF, hc]

theorem sieve_profile_gap_fraction_rational {s r m : ℝ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr₅ : r ≤ 5) (hr : 3 ≤ r)
    (hlog : Real.log (r - 2) ≤ m) :
    (2 / s) * max 0 (1 - r * m / (r - 1)) ≤
      buchstabF 2 s - buchstabf 2 (s - 1) := by
  have hr₀ : 0 ≤ r := by linarith
  have hr₁ : 0 ≤ r - 1 := by linarith
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hr₀) hr₁
  have hh' : 1 - r*m/(r-1) ≤ 1 - r*Real.log (r-2)/(r-1) := by linarith
  exact (mul_le_mul_of_nonneg_left (max_le_max_left _ hh') (by positivity)).trans
    (sieve_profile_gap_fraction hs hsr hr₅ hr)

theorem sieve_profile_upper_sub_rational {s t r m : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (htr : t ≤ r) (hr₅ : r ≤ 5) (hr : 3 ≤ r)
    (hlog : Real.log (r - 2) ≤ m) :
    (2 * max 0 (1 - r*m/(r-1))) * (1/s - 1/t) ≤ buchstabF 2 s - buchstabF 2 t := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := hs0.trans_le hst
  have htr' : 0 ≤ t-s := sub_nonneg.mpr hst
  let k := max 0 (1 - r*m/(r-1))
  have hk : 0 ≤ k := le_max_left _ _
  have hi := (buchstab_intervalIntegrable_shift (buchstabf_continuousOn 2)
    (show 1 < s by linarith) (show 1 < t by linarith))
  have hr1 : 0 < r-1 := by linarith
  have hlog0 : 0 ≤ Real.log (r-2) := Real.log_nonneg (by linarith)
  have hm : 0 ≤ m := hlog0.trans hlog
  let M := 2*m/(r-1)
  have hmono (u : ℝ) (hu : u ∈ Icc s t) : buchstabf 2 (u-1) ≤ M := by
    have hfR := sieve_profile_lower_log (show 2 ≤ r-1 by linarith) (show r-1 ≤ 4 by linarith)
    rw [show r-1-1 = r-2 by ring] at hfR
    have hf : buchstabf 2 (u-1) ≤ buchstabf 2 (r-1) :=
      buchstabf_monotoneOn (c:=2) (by norm_num)
        (show u-1 ∈ Ioi (0:ℝ) by show 0<u-1; linarith [hu.1])
        (show r-1 ∈ Ioi (0:ℝ) by exact hr1) (show u-1 ≤ r-1 by linarith [hu.2])
    exact hf.trans (hfR.trans_le (by dsimp only [M]; gcongr))
  have hInt := intervalIntegral.integral_mono_on hst hi (intervalIntegrable_const (c:=M)) hmono
  rw [← buchstabF_integral_eq 2 hs hst, intervalIntegral.integral_const, smul_eq_mul] at hInt
  have hF := sieve_profile_upper_ge_ratio hs0
  have hzero : 0 ≤ buchstabF 2 s - buchstabF 2 t := sub_nonneg.mpr
    (buchstabF_antitoneOn (c:=2) (by norm_num) hs0 ht0 hst)
  by_cases h : 0 ≤ 1 - r*m/(r-1)
  · rw [max_eq_right h]
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hSM : s * M ≤ r * M := mul_le_mul_of_nonneg_right (hst.trans htr) hM
    have hb : 2 / s - M ≥ (2 / s) * (1 - r*m/(r-1)) := by
      apply (mul_le_mul_iff_right₀ hs0).mp
      calc
        s * ((2 / s) * (1 - r*m/(r-1))) = 2 - r * M := by
          dsimp only [M]
          field_simp
        _ ≤ 2 - s * M := by linarith only [hSM]
        _ = s * (2 / s - M) := by field_simp
    have hf := mul_le_mul_of_nonneg_left (hb.trans (sub_le_sub_right hF M)) htr'
    apply (mul_le_mul_iff_right₀ ht0).mp
    calc
      _ = (t-s) * (2 / s * (1 - r*m/(r-1))) := by field_simp
      _ ≤ _ := by nlinarith only [hf,hInt]
  · rw [max_eq_left (le_of_not_ge h),mul_zero,zero_mul]
    exact hzero

theorem sieve_profile_upper_sub_mixed {s t r m : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) (hr₅ : r ≤ 5) (hr : 3 ≤ r)
    (hlog : Real.log (r - 2) ≤ m) :
    (2 * max 0 (1 - r*m/(r-1))) * (1/s - 1/t) ≤ buchstabF 2 s - buchstabF 2 t := by
  let k := max 0 (1-r*m/(r-1))
  have hk0 : 0 ≤ k := le_max_left _ _
  have hk : k ≤ 1 := by
    have hlog0 := (Real.log_nonneg (show 1 ≤ r-2 by linarith)).trans hlog
    have hm : 0 ≤ m := hlog0
    have hr0 : 0 ≤ r := by linarith
    have hr1 : 0 ≤ r-1 := by linarith
    have ht : 0 ≤ r*m/(r-1) := div_nonneg (mul_nonneg hr0 hm) hr1
    exact max_le (by norm_num) (by linarith)
  have hsmall {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 3) :
      (2 * k) * (1/u - 1/v) ≤ buchstabF 2 u - buchstabF 2 v := by
    have hv0 : 0 < v := hu.trans_le huv
    have hdiff : 0 ≤ 1/u - 1/v := sub_nonneg.mpr (one_div_le_one_div_of_le hu huv)
    rw [buchstabF_on_zero_three 2 hu (huv.trans hv),buchstabF_on_zero_three 2 hv0 hv]
    calc
      _ ≤ (2*1) * (1/u - 1/v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hdiff
      _ = _ := by ring
  change (2*k) * (1/s-1/t) ≤ buchstabF 2 s - buchstabF 2 t
  by_cases ht : t ≤ 3
  · exact hsmall hs hst ht
  · by_cases hs' : 3 ≤ s
    · exact sieve_profile_upper_sub_rational (by linarith) hst htr hr₅ hr hlog
    · have h₁ := hsmall hs (le_of_not_ge hs') le_rfl
      have h₂ : (2*k) * (1/3 - 1/t) ≤ buchstabF 2 3 - buchstabF 2 t :=
        sieve_profile_upper_sub_rational (by norm_num) (le_of_not_ge ht) htr hr₅ hr hlog
      linarith only [h₁,h₂]

theorem sieve_fourth_gain_rational {A B w r m : ℝ}
    (hw : 0 < w) (hA : w < A) (hAB : A ≤ B) (hB : B ≤ (r+1)*w) (hr₅ : r ≤ 5)
    (hr : 3 ≤ r) (hlog : Real.log (r - 2) ≤ m) :
    max 0 (1 - r*m/(r-1)) * (2*(B-A)/(w*(A-w)*(B-w))) ≤
      (buchstabF 2 ((A-w)/w)-buchstabF 2 ((B-w)/w))/w^2 := by
  have hA0 : 0 < A-w := sub_pos.mpr hA
  have hB0 : 0 < B-w := sub_pos.mpr (hA.trans_le hAB)
  have hAA : 0 < (A-w)/w := div_pos hA0 hw
  have hBB : (B-w)/w ≤ r := (div_le_iff₀ hw).mpr (by linarith)
  have hAB' : (A-w)/w ≤ (B-w)/w :=
    div_le_div_of_nonneg_right (sub_le_sub_right hAB _) hw.le
  have hg := sieve_profile_upper_sub_mixed hAA hAB' hBB hr₅ hr hlog
  apply le_trans _ (div_le_div_of_nonneg_right hg (sq_nonneg w))
  apply le_of_eq
  field_simp
  ring

end ChenTriangle

end PartSieveFourthProfile

section PartSieveMarginal

open MeasureTheory Real Set Filter BuchstabSwitching intervalIntegral
open scoped Topology

namespace ChenTriangle

noncomputable def marginalSlope (h : ℝ) : ℝ :=
  (buchstabF 2 (h-1)-buchstabf 2 h)/h

noncomputable def marginalG (h : ℝ) : ℝ :=
  (h+1)*(buchstabf 2 h-buchstabF 2 (h+1))

private theorem hasDerivAt_scaled_f {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t : ℝ => t*buchstabf 2 t) (buchstabF 2 (s-1)) s := by
  let g : ℝ → ℝ := fun t => buchstabF 2 (t-1)
  have hc : ContinuousOn g (Ioi 1) :=
    (buchstabF_continuousOn 2).comp (continuous_sub_right _).continuousOn
      (fun t ht => by
        simp only [mem_Ioi] at ht ⊢
        linarith)
  have hs' : s ∈ Ioi (1:ℝ) := by show 1<s; linarith
  have hi : IntervalIntegrable g volume 2 s :=
    (hc.mono fun t ht => by
      rw [uIcc_of_le hs.le] at ht
      show 1<t
      linarith [ht.1]).intervalIntegrable
  have hI := integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc s hs')
    (hc.continuousAt (Ioi_mem_nhds hs'))
  have h': HasDerivAt (fun t => 2*buchstabf 2 2 + ∫ x in 2..t, g x) (g s) s := by
    convert (hasDerivAt_const s (2*buchstabf 2 2)).add hI using 1
    simp
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  have he := buchstabf_integral_eq 2 le_rfl (le_of_lt ht)
  dsimp [g] at he ⊢
  linarith

private theorem hasDerivAt_scaled_F {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t : ℝ => t*buchstabF 2 t) (buchstabf 2 (s-1)) s := by
  let g : ℝ → ℝ := fun t => buchstabf 2 (t-1)
  have hc : ContinuousOn g (Ioi 1) :=
    (buchstabf_continuousOn 2).comp (continuous_sub_right _).continuousOn
      (fun t ht => by
        simp only [mem_Ioi] at ht ⊢
        linarith)
  have hs' : s ∈ Ioi (1:ℝ) := by show 1<s; linarith
  have hi : IntervalIntegrable g volume 2 s :=
    (hc.mono fun t ht => by
      rw [uIcc_of_le hs.le] at ht
      show 1<t
      linarith [ht.1]).intervalIntegrable
  have hI := integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc s hs')
    (hc.continuousAt (Ioi_mem_nhds hs'))
  have h': HasDerivAt (fun t => 2*buchstabF 2 2 + ∫ x in 2..t, g x) (g s) s := by
    convert (hasDerivAt_const s (2*buchstabF 2 2)).add hI using 1
    simp
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  have he := buchstabF_integral_eq 2 le_rfl (le_of_lt ht)
  dsimp [g] at he ⊢
  linarith

theorem marginalSlope_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (buchstabf 2) (marginalSlope s) s := by
  have hs' : s ≠ 0 := by linarith
  have hd := (hasDerivAt_scaled_f hs).div (hasDerivAt_id s) hs'
  have he : ((buchstabF 2 (s-1)*s-s*buchstabf 2 s*1)/s^2) = marginalSlope s := by
    unfold marginalSlope
    field_simp
  change HasDerivAt (fun t : ℝ => (t*buchstabf 2 t)/t)
    ((buchstabF 2 (s-1)*s-s*buchstabf 2 s*1)/s^2) s at hd
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  have ht' : t ≠ 0 := by linarith [show 2<t from ht]
  field_simp

theorem marginalG_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt marginalG ((s+1)*marginalSlope s) s := by
  have hh := (hasDerivAt_scaled_F (show 2<s+1 by linarith)).comp s
    ((hasDerivAt_id s).add_const (1:ℝ))
  have hf := ((hasDerivAt_id s).add_const (1:ℝ)).mul (marginalSlope_deriv hs)
  convert hf.sub hh using 1
  · funext t
    simp only [marginalG,Pi.sub_apply,Pi.mul_apply,Function.comp_apply,id_eq]
    ring
  · simp

theorem marginalG_continuous : ContinuousOn marginalG (Ioi 1) := by
  unfold marginalG
  apply (continuousOn_id.add continuousOn_const).mul
  apply (buchstabf_continuousOn 2).mono (fun t ht => by
    simp only [mem_Ioi] at ht ⊢; linarith) |>.sub
  exact (buchstabF_continuousOn 2).comp (continuous_add_const _).continuousOn
    (fun t ht => by simp only [mem_Ioi] at ht ⊢; linarith)

theorem marginalSlope_continuous : ContinuousOn marginalSlope (Ioi 1) := by
  unfold marginalSlope
  apply ContinuousOn.div _ continuousOn_id (fun t ht => by
    simp only [mem_Ioi] at ht
    exact (show 0<t by linarith).ne')
  apply ContinuousOn.sub
  · exact (buchstabF_continuousOn 2).comp (continuous_sub_right _).continuousOn
      (fun t ht => by simp only [mem_Ioi] at ht ⊢; linarith)
  · exact (buchstabf_continuousOn 2).mono (fun t ht => by
      simp only [mem_Ioi] at ht ⊢; linarith)

theorem marginalSlope_nonneg {s : ℝ} (hs : 2 ≤ s) : 0 ≤ marginalSlope s := by
  unfold marginalSlope
  apply div_nonneg _ (by linarith)
  apply sub_nonneg.mpr
  have hex := buchstabf_lt_buchstabF (c:=2) (s:=s) (by norm_num) (by linarith)
  refine hex.le.trans (buchstabF_antitoneOn (c:=2) (by norm_num) ?_ ?_ (by linarith))
  all_goals simp only [mem_Ioi]; linarith

theorem marginal_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ h in a..b, (h+1)*marginalSlope h) = marginalG b-marginalG a := by
  have hbox : Icc a b ⊆ Ioi (1:ℝ) := by
    intro x hx
    show 1<x
    linarith [hx.1]
  apply integral_eq_sub_of_hasDerivAt_of_le hab (marginalG_continuous.mono hbox)
    (fun t ht => marginalG_deriv (ha.trans_lt ht.1))
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (continuousOn_id.add continuousOn_const).mul (marginalSlope_continuous.mono hbox)

noncomputable def marginalZ (A z : ℝ) : ℝ :=
  marginalSlope (A/z-1)/z^3

theorem marginal_z_integral {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hA : 3*b ≤ A) :
    (∫ z in a..b, marginalZ A z) =
      (marginalG (A/a-1)-marginalG (A/b-1))/A^2 := by
  have hA' : 0 < A := by linarith
  let g : ℝ → ℝ := fun z => A/z-1
  have hz {x : ℝ} (hx : x ∈ Icc a b) : 0 < x := ha.trans_le hx.1
  have hx {x : ℝ} (hx : x ∈ Icc a b) : 1 < g x := by
    have hh := (le_div_iff₀ (hz hx)).mpr (show 3*x ≤ A by linarith [hx.2])
    dsimp [g]
    linarith
  have hc : ContinuousOn g (Icc a b) :=
    (continuousOn_const.div continuousOn_id (fun x hx => (hz hx).ne')).sub continuousOn_const
  have hd : ContinuousOn (fun x => -marginalG (g x)/A^2) (Icc a b) :=
    ((marginalG_continuous.comp hc (fun _ hx' => hx hx')).neg).div_const _
  have he (x : ℝ) (ht : x ∈ Ioo a b) :
      HasDerivAt (fun x => -marginalG (g x)/A^2) (marginalZ A x) x := by
    have h0 : 0 < x := ha.trans ht.1
    have ht' : 2 < g x := by
      have hh := (lt_div_iff₀ h0).mpr (show 3*x < A by linarith [ht.2])
      dsimp [g]
      linarith
    have h₁ : HasDerivAt g (-A/x^2) x := by
      convert (((hasDerivAt_const x A).div (hasDerivAt_id x) h0.ne').sub_const 1) using 1
      · rfl
      · simp
    have hg := ((marginalG_deriv ht').comp x h₁).neg.div_const (A^2)
    convert hg using 1
    · rfl
    · unfold marginalZ
      dsimp [g]
      field_simp
      ring
  have hi : IntervalIntegrable (marginalZ A) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (marginalSlope_continuous.comp hc (fun _ hx' => hx hx')).div
      (continuousOn_id.pow _) (fun x hx => pow_ne_zero _ (hz hx).ne')
  have h := integral_eq_sub_of_hasDerivAt_of_le hab hd he hi
  simpa only [g,neg_div,sub_neg_eq_add,neg_add_eq_sub,← sub_div] using h

end ChenTriangle

end PartSieveMarginal

section PartSieveFourthMarginal

open MeasureTheory Real Set Filter BuchstabSwitching intervalIntegral
open scoped Topology

namespace ChenTriangle

noncomputable def fourthSlope (v : ℝ) : ℝ :=
  let s := 1/v-1
  (buchstabF 2 s - buchstabf 2 (s-1))/(s*v^3)

noncomputable def fourthPrimitive (v : ℝ) : ℝ :=
  (1/v) * (buchstabF 2 (1/v-1) - buchstabf 2 (1/v))

private theorem fourth_scaled_F_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t*buchstabF 2 t) (buchstabf 2 (s-1)) s := by
  let g : ℝ → ℝ := fun t => buchstabf 2 (t-1)
  have hs' : s ∈ Ioi (1 : ℝ) := by show 1 < s; linarith
  have hc : ContinuousOn g (Ioi 1) :=
    (buchstabf_continuousOn 2).comp (continuous_sub_right _).continuousOn
      (fun t ht => by simp only [mem_Ioi] at ht ⊢; linarith)
  have hi : IntervalIntegrable g volume 2 s := (hc.mono fun t ht => by
    rw [uIcc_of_le hs.le] at ht
    show 1 < t
    linarith [ht.1]).intervalIntegrable
  have hI := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc s hs')
    (hc.continuousAt (Ioi_mem_nhds hs'))
  have h' : HasDerivAt (fun t => 2*buchstabF 2 2 + ∫ x in 2..t, g x) (g s) s := by
    convert (hasDerivAt_const s (2*buchstabF 2 2)).add hI using 1
    simp
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  have he := buchstabF_integral_eq 2 le_rfl ht.le
  dsimp [g] at he ⊢
  linarith

theorem fourth_F_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (buchstabF 2) ((buchstabf 2 (s-1)-buchstabF 2 s)/s) s := by
  by_cases h : 2 < s
  · have hd := (fourth_scaled_F_deriv h).div (hasDerivAt_id s) hs.ne'
    have he : ((buchstabf 2 (s-1)*s-s*buchstabF 2 s*1)/s^2) =
        (buchstabf 2 (s-1)-buchstabF 2 s)/s := by field_simp
    change HasDerivAt (fun t => (t * buchstabF 2 t)/t) _ s at hd
    rw [show id s = s from rfl, he] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht
    have ht' : t ≠ 0 := ne_of_gt (show 0<t from ht)
    field_simp
  · have hs3 : s < 3 := by linarith
    have hf : buchstabf 2 (s-1) = 0 := buchstabf_le_two 2 (by linarith)
    rw [hf,buchstabF_on_zero_three 2 hs hs3.le]
    have hd := (hasDerivAt_const s (2:ℝ)).div (hasDerivAt_id s) hs.ne'
    convert hd.congr_of_eventuallyEq (f:=fun t : ℝ => 2/t) ?_ using 1
    · simp only [id_eq]
      field_simp
    · filter_upwards [Ioo_mem_nhds hs hs3] with t ht
      exact buchstabF_on_zero_three 2 ht.1 ht.2.le

set_option maxHeartbeats 1000000 in
theorem fourthPrimitive_deriv {v : ℝ} (hv : 0 < v) (hv' : v < 1/2) :
    HasDerivAt fourthPrimitive (fourthSlope v) v := by
  let s := 1/v-1
  have hs : 1 < s := by
    dsimp [s]
    have hh : 2 < 1/v := (lt_div_iff₀ hv).mpr (by linarith)
    linarith
  have hs0 : 0 < s := by linarith
  have h' : HasDerivAt (fun t : ℝ => (t+1)*(buchstabF 2 t-buchstabf 2 (t+1)))
      ((s+1)*((buchstabf 2 (s-1)-buchstabF 2 s)/s)) s := by
    have hF := ((hasDerivAt_id s).add_const (1 : ℝ)).mul (fourth_F_deriv hs0)
    have hf := ((hasDerivAt_id s).add_const (1 : ℝ)).mul
      ((marginalSlope_deriv (show 2<s+1 by linarith)).comp s
        ((hasDerivAt_id s).add_const (1 : ℝ)))
    convert hF.sub hf using 1
    · funext t
      simp only [id_eq,Pi.sub_apply,Pi.mul_apply,Function.comp_apply]
      ring
    · simp only [id_eq, Function.comp_apply, marginalSlope, mul_one]
      rw [show s+1-1=s by ring]
      field_simp
      ring
  have hdiv : HasDerivAt (fun t : ℝ => 1/t-1) (-1/v^2) v := by
    simpa only [Pi.div_apply,id_eq,zero_mul,one_mul,zero_sub] using
      (((hasDerivAt_const v (1:ℝ)).div (hasDerivAt_id v) hv.ne').sub_const 1)
  convert h'.comp v hdiv using 1
  · funext t
    simp only [Function.comp_apply,fourthPrimitive]
    rw [sub_add_cancel]
  · dsimp [fourthSlope,s]
    have hs' : 1/v-1 ≠ 0 := hs0.ne'
    field_simp [hs']
    ring

theorem fourthPrimitive_nonneg {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    0 ≤ fourthPrimitive v := by
  have h : 2 ≤ 1/v := (le_div_iff₀ hv).mpr (by linarith)
  have hz := marginalSlope_nonneg h
  unfold fourthPrimitive marginalSlope at *
  have hm := mul_nonneg hz (show 0 ≤ 1/v by positivity)
  rwa [div_mul_cancel₀ _ (by positivity : 1/v ≠ 0), ← mul_nonneg_iff_of_pos_left (by positivity : 0 < 1/v)] at hm

theorem fourthSlope_nonneg {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    0 ≤ fourthSlope v := by
  have h : 2 ≤ 1/v := (le_div_iff₀ hv).mpr (by linarith)
  let s := 1/v-1
  have hs : 0 < s := by dsimp [s]; linarith
  have hf : buchstabf 2 (s-1) ≤ buchstabF 2 s := by
    by_cases h₀ : 0 < s-1
    · exact (buchstabf_monotoneOn (c:=2) (by norm_num) h₀ hs (sub_le_self s zero_le_one)).trans
        (buchstabf_lt_buchstabF (by norm_num) hs).le
    · rw [buchstabf_le_two 2 (by linarith)]
      exact (buchstabF_pos (by norm_num) hs).le
  unfold fourthSlope
  exact div_nonneg (sub_nonneg.mpr hf) (mul_nonneg hs.le (by positivity))

theorem fourthSlope_continuousOn {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1/2) :
    ContinuousOn fourthSlope (Icc a b) := by
  have hv₀ (v : ℝ) (hv : v ∈ Icc a b) : 0 < v := ha.trans_le hv.1
  have hv₁ (v : ℝ) (hv : v ∈ Icc a b) : 1 ≤ 1/v-1 := by
    have hz : 2 ≤ 1/v := (le_div_iff₀ (hv₀ v hv)).mpr (by linarith [hv.2])
    linarith
  have hrec : ContinuousOn (fun v : ℝ => 1/v) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun v hv => (hv₀ v hv).ne')
  have harg : ContinuousOn (fun v : ℝ => 1/v-1) (Icc a b) :=
    hrec.sub continuousOn_const
  have hF : ContinuousOn (fun v : ℝ => buchstabF 2 (1/v-1)) (Icc a b) :=
    (buchstabF_continuousOn 2).comp harg (fun v hv => by
      show 0 < 1/v-1
      linarith [hv₁ v hv])
  have hf2 : ContinuousOn (fun v : ℝ => buchstabf 2 (1/v-2)) (Icc a b) := by
    have hc : ContinuousOn (fun v : ℝ => max 1 (1/v-2)) (Icc a b) :=
      continuous_max.comp_continuousOn (continuousOn_const.prodMk (hrec.sub continuousOn_const))
    apply ((buchstabf_continuousOn 2).comp hc (fun v _ => zero_lt_one.trans_le
      (le_max_left (1:ℝ) (1/v-2)))).congr
    intro v _
    change buchstabf 2 (1/v-2) = buchstabf 2 (max 1 (1/v-2))
    by_cases h : 1 ≤ 1/v-2
    · rw [max_eq_right h]
    · have h' : 1/v-2 ≤ 2 := by linarith
      rw [max_eq_left (le_of_not_ge h), buchstabf_le_two 2 h',
        buchstabf_le_two 2 (by norm_num : (1:ℝ) ≤ 2)]
  have hh : ContinuousOn (fun v : ℝ =>
      (buchstabF 2 (1/v-1)-buchstabf 2 (1/v-2))/((1/v-1)*v^3))
      (Icc a b) :=
    (hF.sub hf2).div (harg.mul (continuousOn_id.pow 3)) (fun v hv => by
      change (1/v-1)*v^3 ≠ 0
      exact mul_ne_zero (by linarith [hv₁ v hv]) (pow_ne_zero _ (hv₀ v hv).ne'))
  apply hh.congr
  intro v _
  simp only [fourthSlope, sub_sub, show (1:ℝ)+1=2 by norm_num]

theorem fourthSlope_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    (∫ v in a..b, fourthSlope v) = fourthPrimitive b-fourthPrimitive a := by
  have hv₀ (v : ℝ) (hv : v ∈ Icc a b) : 0 < v := ha.trans_le hv.1
  have hv₁ (v : ℝ) (hv : v ∈ Icc a b) : 1 ≤ 1/v-1 := by
    have hz : 2 ≤ 1/v := (le_div_iff₀ (hv₀ v hv)).mpr (by linarith [hv.2])
    linarith
  have hrec : ContinuousOn (fun v : ℝ => 1/v) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun v hv => (hv₀ v hv).ne')
  have harg : ContinuousOn (fun v : ℝ => 1/v-1) (Icc a b) :=
    hrec.sub continuousOn_const
  have hF : ContinuousOn (fun v : ℝ => buchstabF 2 (1/v-1)) (Icc a b) :=
    (buchstabF_continuousOn 2).comp harg (fun v hv => by
      show 0 < 1/v-1
      linarith [hv₁ v hv])
  have hf0 : ContinuousOn (fun v : ℝ => buchstabf 2 (1/v)) (Icc a b) :=
    (buchstabf_continuousOn 2).comp hrec (fun v hv => by
      show 0 < 1/v
      linarith [hv₁ v hv])
  have hp : ContinuousOn fourthPrimitive (Icc a b) :=
    hrec.mul (hF.sub hf0)
  have hs := fourthSlope_continuousOn ha hb
  exact integral_eq_sub_of_hasDerivAt_of_le hab hp (fun v hv =>
    fourthPrimitive_deriv (ha.trans hv.1) (hv.2.trans_le hb))
    (hs.intervalIntegrable_of_Icc hab)

theorem fourthSlope_integral_le_marginal {a b h : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/h) (hh : 2 ≤ h) :
    (∫ v in a..b, fourthSlope v) ≤ h^2 * marginalSlope h := by
  have hh0 : 0 < h := by linarith
  have hb' : 1/h ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hh
  have ha' : a ≤ 1/2 := ((hab.trans hb).trans hb')
  have he : fourthPrimitive (1/h) = h^2*marginalSlope h := by
    rw [fourthPrimitive,marginalSlope,one_div,one_div,inv_inv]
    field_simp
  have h₁ := fourthSlope_integral (ha.trans_le hab) hb hb'
  have h₂ := intervalIntegral.integral_nonneg (μ:=volume) hb
    (fun v hv => fourthSlope_nonneg ((ha.trans_le hab).trans_le hv.1) (hv.2.trans hb'))
  rw [h₁,he] at h₂
  rw [fourthSlope_integral ha hab (hb.trans hb')]
  linarith [fourthPrimitive_nonneg ha ha']

theorem log_one_add_rational_upper {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    let y := x/(2+x)
    Real.log (1+x) ≤ 2 * ((∑ i ∈ Finset.range n, y^(2*i+1)/(2*i+1)) +
      y^(2*n+1)/(1-y^2)) := by
  let y := x/(2+x)
  have hy : 0 ≤ y := div_nonneg hx (by linarith)
  have hy₁ : y < 1 := (div_lt_iff₀ (by linarith : 0 < 2+x)).mpr (by linarith)
  have eq : (1+y)/(1-y) = 1+x := by
    dsimp [y]
    field_simp
    ring
  have hb := Real.log_div_le_sum_range_add hy hy₁ n
  rw [eq] at hb
  dsimp only
  linarith

theorem fourthSlope_rational_lower {v r m : ℝ}
    (hv : 0 < v) (hv' : v ≤ 1/2) (hsr : 1/v-1 ≤ r)
    (hr : 3 ≤ r) (hr₅ : r ≤ 5) (hm : Real.log (r-2) ≤ m) :
    (27/2) * max 0 (1-r*m/(r-1)) ≤ fourthSlope v := by
  let s := 1/v-1
  have hs : 1 ≤ s := by
    have hd : 2 ≤ 1/v := (le_div_iff₀ hv).mpr (by linarith)
    dsimp [s]
    linarith
  have hs0 : 0 < s := by linarith
  let K := max 0 (1-r*m/(r-1))
  have hK : 0 ≤ K := le_max_left _ _
  have h := sieve_profile_gap_fraction_rational hs hsr hr₅ hr hm
  have hp : v*(1-v)^2 ≤ 4/27 := by
    nlinarith [mul_nonneg (show 0 ≤ 4/3-v by linarith) (sq_nonneg (v-1/3))]
  have hprod : 0 < v*(1-v)^2 := mul_pos hv (sq_pos_of_pos (by linarith))
  change _ ≤ (buchstabF 2 s-buchstabf 2 (s-1))/(s*v^3)
  have hlo : (2/s)*K/(s*v^3) ≤ _ := div_le_div_of_nonneg_right h (by positivity)
  refine le_trans ?_ hlo
  have he : (2/s)*K/(s*v^3) = (2/(v*(1-v)^2))*K := by
    have h1 : 1-v ≠ 0 := by linarith
    dsimp [s]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hprod).mpr (by linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (27:ℝ)/2 by norm_num)]))
    hK

end ChenTriangle

end PartSieveFourthMarginal

section PartSieveFourthLinear

open Real Set BuchstabSwitching

namespace ChenTriangle

private theorem fourth_log_quotient_upper {z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1) :
    Real.log ((1+z)/(1-z)) ≤ 2*(z+z^3/(3*(1-z^2))) := by
  let g : ℝ → ℝ := fun t =>
    Real.log (1+t)-Real.log (1-t)-2*t-2*t^3/(3*(1-z^2))
  have hz₂ : 0 < 1-z^2 := by nlinarith
  have hd (t : ℝ) (ht : t ∈ Icc 0 z) :
      HasDerivAt g (2/(1-t^2)-2-2*t^2/(1-z^2)) t := by
    have hpos : 0 < 1+t := by linarith [ht.1]
    have hneg : 0 < 1-t := by linarith [ht.2]
    have h1 := ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).log hpos.ne'
    have h2 := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log hneg.ne'
    have h3 := (hasDerivAt_id t).const_mul (2:ℝ)
    have h4 := (((hasDerivAt_id t).pow 3).const_mul (2:ℝ)).div_const (3*(1-z^2))
    convert ((h1.sub h2).sub h3).sub h4 using 1
    · simp only [g,id_eq]
      rfl
    · simp only [id_eq,Pi.add_apply,Pi.sub_apply,zero_add,zero_sub,mul_one,Nat.cast_ofNat]
      have he : 1-t^2 ≠ 0 := by nlinarith only [mul_pos hpos hneg]
      field_simp [hpos.ne',hneg.ne',he,hz₂.ne']
      ring
  have hc : ContinuousOn g (Icc 0 z) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hg : AntitoneOn g (Icc 0 z) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 z) hc
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' := (interior_subset ht : t ∈ Icc 0 z)
    have hp : 0 < 1-t^2 := by
      nlinarith [mul_pos (show 0 < 1+t by linarith [ht'.1]) (show 0 < 1-t by linarith [ht'.2])]
    have htz : t^2 ≤ z^2 := sq_le_sq' (by linarith [ht'.1]) ht'.2
    have hb : 2*t^2/(1-t^2) ≤ 2*t^2/(1-z^2) :=
      div_le_div_of_nonneg_left (by positivity) hz₂ (by linarith)
    have hdef : 2/(1-t^2)-2 = 2*t^2/(1-t^2) := by
      field_simp
      ring
    rw [hdef]
    exact sub_nonpos.mpr hb
  have h := hg (show 0 ∈ Icc 0 z from ⟨le_rfl,hz⟩)
    (show z ∈ Icc 0 z from ⟨hz,le_rfl⟩) hz
  have hg0 : g 0 = 0 := by norm_num [g]
  rw [hg0] at h
  dsimp only [g] at h
  rw [Real.log_div (by linarith : 1+z ≠ 0) (by linarith : 1-z ≠ 0)]
  rw [mul_add]
  rw [mul_div_assoc (2:ℝ) (z^3) (3*(1-z^2))] at h
  linarith only [h]

private theorem fourth_linear_poly {v : ℝ} (hv : 1/5 ≤ v) (hv' : v ≤ 1/4) :
    let w := 1-2*v
    let a := 1-4*v
    let d := w^2-a^2
    0 ≤ 2*(3*w^2*d-2*(1-v)*(3*a*d+a^3)) -
      (270*(v-1/5))*(v*(1-v)^2)*(3*w^2*d) := by
  let t := 20*v-4
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : 0 ≤ 1-t := by dsimp [t]; linarith
  have hp : 0 ≤ (114688000*(1-t)^8 +
      680071168*t*(1-t)^7 + 1634949120*t^2*(1-t)^6 +
      2081228800*t^3*(1-t)^5 + 1605520000*t^4*(1-t)^4 +
      927360000*t^5*(1-t)^3 + 508725000*t^6*(1-t)^2 +
      217875000*t^7*(1-t) + 42656250*t^8) / 2240000000 := by positivity
  dsimp only
  have eq : v = (t+4)/20 := by dsimp [t]; ring
  rw [eq]
  convert hp using 1
  ring

set_option maxHeartbeats 1200000 in
theorem fourthSlope_ge_linear {v : ℝ} (hv : 1/5 ≤ v) (hv' : v ≤ 1/4) :
    270*(v-1/5) ≤ fourthSlope v := by
  let w := 1-2*v
  let a := 1-4*v
  let d := w^2-a^2
  let z := a/w
  let s := 1/v-1
  let m := 2*(z+z^3/(3*(1-z^2)))
  have hv₀ : 0 < v := by linarith
  have hw : 0 < w := by dsimp [w]; linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have haz : a < w := by dsimp [a,w]; linarith
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_pos (sub_pos.mpr haz) (add_pos_of_pos_of_nonneg hw ha)]
  have hz : 0 ≤ z := div_nonneg ha hw.le
  have hz' : z < 1 := (div_lt_one hw).mpr haz
  have h3 : 3 ≤ s := by
    dsimp [s]
    have h := (le_div_iff₀ hv₀).mpr (show 4*v ≤ 1 by linarith)
    linarith
  have h4 : s ≤ 4 := by
    dsimp [s]
    have h := (div_le_iff₀ hv₀).mpr (show 1 ≤ 5*v by linarith)
    linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s-1 := by linarith
  have hv1 : 0 < 1-v := by linarith
  have hzden : 0 < 1-z := by linarith
  have hs_form : s = (1-v)/v := by dsimp [s]; field_simp
  have hs_sub : s-1 = w/v := by rw [hs_form]; dsimp [w]; field_simp; ring
  have hz_sub : 1-z^2 = d/w^2 := by
    dsimp only [z,d]
    field_simp
  have hlogEq : (1+z)/(1-z) = s-2 := by
    have hw_a : w-a ≠ 0 := (sub_pos.mpr haz).ne'
    calc
      _ = (w+a)/(w-a) := by
        apply (div_eq_div_iff hzden.ne' hw_a).mpr
        dsimp only [z]
        field_simp
      _ = _ := by
        apply (div_eq_iff hw_a).mpr
        dsimp only [s,w,a]
        field_simp
        ring
  have hm : Real.log (s-2) ≤ m := by
    rw [← hlogEq]
    exact fourth_log_quotient_upper hz hz'
  have hg := sieve_profile_gap_fraction_rational (show 1 ≤ s by linarith) le_rfl
    (show s ≤ 5 by linarith) h3 hm
  have hh := div_le_div_of_nonneg_right hg (show 0 ≤ s*v^3 by positivity)
  change _ ≤ (buchstabF 2 s-buchstabf 2 (s-1))/(s*v^3)
  refine le_trans ?_ hh
  have hreplace : (2/s)*(1-s*m/(s-1))/(s*v^3) ≤
      (2/s)*max 0 (1-s*m/(s-1))/(s*v^3) := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)
  refine le_trans ?_ hreplace
  have hden : 0 < (v*(1-v)^2)*(3*w^2*d) := by positivity
  have hEq : (2/s)*(1-s*m/(s-1))/(s*v^3) =
      2*(3*w^2*d-2*(1-v)*(3*a*d+a^3))/((v*(1-v)^2)*(3*w^2*d)) := by
    dsimp only [m]
    rw [hz_sub,show z=a/w by rfl,hs_sub,hs_form]
    field_simp [hv₀.ne',hw.ne',hd.ne',hv1.ne']
  rw [hEq]
  exact (le_div_iff₀ hden).mpr (by linarith only [fourth_linear_poly hv hv'])

theorem fourthSlope_ge_constant {v : ℝ} (hv : 1/4 ≤ v) (hv' : v ≤ 1/2) :
    27/2 ≤ fourthSlope v := by
  have h : 1/v-1 ≤ 3 := by
    have hh := (div_le_iff₀ (show (0:ℝ)<v by linarith)).mpr (show 1 ≤ 4*v by linarith)
    linarith
  simpa using fourthSlope_rational_lower (show 0<v by linarith) hv' h
    (show (3:ℝ) ≤ 3 by norm_num) (show (3:ℝ) ≤ 5 by norm_num)
    (m:=0) (by norm_num)

end ChenTriangle

end PartSieveFourthLinear

section PartSieveFourthResidual

open MeasureTheory intervalIntegral Set

namespace ChenTriangle

theorem fourthResidual_indicator (failedThird failedSafe failedFourth : Bool)
    (hsub : failedSafe = true → failedThird = true) :
    let m : ℝ := if failedThird then 1 else 0
    let m₀ : ℝ := if failedSafe then 1 else 0
    let m₄ : ℝ := if failedThird && failedFourth then 1 else 0
    let m₀₄ : ℝ := if failedSafe && failedFourth then 1 else 0
    m-m₀-m₄+m₀₄ = if failedThird && !failedSafe && !failedFourth then 1 else 0 := by
  cases failedThird <;> cases failedSafe <;> cases failedFourth <;> simp_all

theorem fourthResidual_le {a b g m m₀ : ℝ} (hab : a ≤ b)
    (H L B D : ℝ → ℝ)
    (hL : IntervalIntegrable L volume a b)
    (hLB : IntervalIntegrable (fun v => L v * B v) volume a b)
    (hH : IntervalIntegrable (fun v => H v * (m-m₀-B v+D v)) volume a b)
    (horder : ∀ v ∈ Icc a b, 0 ≤ L v ∧ L v ≤ H v)
    (hgain : ∀ v ∈ Icc a b, 0 ≤ m-m₀-B v+D v)
    (hinter : ∀ v ∈ Icc a b, 0 ≤ D v) :
    let j := ∫ v in a..b, L v
    g*m - (∫ v in a..b, H v * (m-m₀-B v+D v)) ≤
      (g-j)*m+j*m₀+(∫ v in a..b, L v * B v) := by
  let j := ∫ v in a..b, L v
  have hInt : IntervalIntegrable (fun v => L v * (m-m₀-B v)) volume a b := by
    have h := (hL.mul_const (m-m₀)).sub hLB
    simpa only [mul_sub] using h
  have hcomp (v : ℝ) (hv : v ∈ Icc a b) :
      L v * (m-m₀-B v) ≤ H v * (m-m₀-B v+D v) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hinter v hv)) (horder v hv).1).trans
      (mul_le_mul_of_nonneg_right (horder v hv).2 (hgain v hv))
  have hbound := intervalIntegral.integral_mono_on hab hInt hH hcomp
  simp_rw [mul_sub (L _) (m-m₀) (B _)] at hbound
  rw [intervalIntegral.integral_sub (hL.mul_const _) hLB,
    intervalIntegral.integral_mul_const] at hbound
  dsimp only
  change j * (m-m₀) - _ ≤ _ at hbound
  linarith only [hbound]

theorem fourthResidual_base_nonneg {u a b : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ u/(1-u))
    (L : ℝ → ℝ) (hL : IntervalIntegrable L volume a b)
    (hminor : ∀ v ∈ Icc a b, L v ≤ fourthSlope v) :
    0 ≤ marginalSlope (1/u-1)/u^3 -
      (∫ v in a..b, L v)/(u*(1-u)^2) := by
  let h := 1/u-1
  have hh : 2 ≤ h := by
    dsimp [h]
    have he : 3 ≤ 1/u := (le_div_iff₀ hu).mpr (by linarith)
    linarith
  have hup : u/(1-u) = 1/h := by
    dsimp [h]
    have hu1 : 1-u ≠ 0 := by linarith
    field_simp
  rw [hup] at hb
  have hb' : b ≤ 1/2 := hb.trans (one_div_le_one_div_of_le (by norm_num) hh)
  have hf : IntervalIntegrable fourthSlope volume a b :=
    (fourthSlope_continuousOn ha hb').intervalIntegrable_of_Icc hab
  have hbnd := (intervalIntegral.integral_mono_on hab hL hf hminor).trans
    (fourthSlope_integral_le_marginal ha hab hb hh)
  have hp : 0 < u*(1-u)^2 := mul_pos hu (sq_pos_of_pos (by linarith))
  apply sub_nonneg.mpr
  refine (div_le_iff₀ hp).mpr ?_
  convert hbnd using 1
  dsimp [h]
  have hu1 : (1-u) ≠ 0 := by linarith
  field_simp

end ChenTriangle

end PartSieveFourthResidual

section PartSieveFourthMoments

open MeasureTheory Real Set intervalIntegral

namespace ChenTriangle

noncomputable def fourthMomentPrimitive (a b c : ℝ) (i : Fin 3) (y : ℝ) : ℝ :=
  if i = 0 then c*Real.log y+(b+c)*y+(a+b)*y^2/2+a*y^3/3
  else if i = 1 then c*y+b*y^2/2+a*y^3/3
  else a*y^3/3+(b-a)*y^2/2+(c-b+a)*(y-Real.log (1+y))

private theorem fourthMoment_at_zero (a b c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fourthMomentPrimitive a b c 0)
      ((a*y^2+b*y+c)*(1+y)/y) y := by
  have hl := (Real.hasDerivAt_log hy.ne').const_mul c
  have h1 := (hasDerivAt_id y).const_mul (b+c)
  have h2 := (((hasDerivAt_id y).pow 2).const_mul (a+b)).div_const (2:ℝ)
  have h3 := (((hasDerivAt_id y).pow 3).const_mul a).div_const (3:ℝ)
  convert ((hl.add h1).add h2).add h3 using 1
  · funext t
    simp [fourthMomentPrimitive]
  · simp only [id_eq,Nat.cast_ofNat,mul_one]
    field_simp
    ring

private theorem fourthMoment_at_one (a b c y : ℝ) :
    HasDerivAt (fourthMomentPrimitive a b c 1) (a*y^2+b*y+c) y := by
  have h1 := (hasDerivAt_id y).const_mul c
  have h2 := (((hasDerivAt_id y).pow 2).const_mul b).div_const (2:ℝ)
  have h3 := (((hasDerivAt_id y).pow 3).const_mul a).div_const (3:ℝ)
  convert (h1.add h2).add h3 using 1
  · funext t
    simp [fourthMomentPrimitive]
  · simp only [id_eq,Nat.cast_ofNat,mul_one]
    ring

private theorem fourthMoment_at_two (a b c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fourthMomentPrimitive a b c 2) ((a*y^2+b*y+c)*y/(1+y)) y := by
  have h1 := (((hasDerivAt_id y).pow 3).const_mul a).div_const (3:ℝ)
  have h2 := (((hasDerivAt_id y).pow 2).const_mul (b-a)).div_const (2:ℝ)
  have hl := ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)).log
    (show 1+y ≠ 0 by linarith)
  have h3 := ((hasDerivAt_id y).sub hl).const_mul (c-b+a)
  convert (h1.add h2).add h3 using 1
  · funext t
    simp [fourthMomentPrimitive]
  · simp only [id_eq,Nat.cast_ofNat,mul_one,Pi.add_apply,zero_add]
    field_simp
    ring

set_option maxHeartbeats 1000000 in
theorem fourthMoment_deriv (a b c : ℝ) (i : Fin 3) {u : ℝ} (hu : 0 < u) (hu₁ : u < 1) :
    HasDerivAt (fun x => fourthMomentPrimitive a b c i (x/(1-x)))
      ((a*(u/(1-u))^2+b*(u/(1-u))+c)*u^i.val/(u*(1-u)^2)) u := by
  let y := u/(1-u)
  have hy : 0 < y := div_pos hu (by linarith)
  have hu' : 1-u ≠ 0 := by linarith
  have hd : HasDerivAt (fun x : ℝ => x/(1-x)) (1/(1-u)^2) u := by
    have h := (hasDerivAt_id u).div
      ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)) hu'
    convert h using 1
    · funext x
      rfl
    · change 1/(1-u)^2 = (1*(1-u)-u*(0-1))/(1-u)^2
      ring
  fin_cases i
  · have hd₀ := (fourthMoment_at_zero a b c hy).comp u hd
    convert hd₀ using 1
    · rfl
    · change (a*y^2+b*y+c)*u^0/(u*(1-u)^2) =
        ((a*y^2+b*y+c)*(1+y)/y)*(1/(1-u)^2)
      dsimp [y]
      field_simp
      ring
  · have hd₁ := (fourthMoment_at_one a b c y).comp u hd
    convert hd₁ using 1
    · rfl
    · change (a*y^2+b*y+c)*u^1/(u*(1-u)^2) =
        (a*y^2+b*y+c)*(1/(1-u)^2)
      rw [pow_one]
      field_simp
  · have hd₂ := (fourthMoment_at_two a b c hy).comp u hd
    convert hd₂ using 1
    · rfl
    · change (a*y^2+b*y+c)*u^2/(u*(1-u)^2) =
        ((a*y^2+b*y+c)*y/(1+y))*(1/(1-u)^2)
      have hY : 1+y ≠ 0 := by linarith
      have he : y/(1+y)=u := by
        apply (div_eq_iff hY).mpr
        dsimp [y]
        field_simp
        ring
      rw [mul_div_assoc (a*y^2+b*y+c) y (1+y),he]
      field_simp

theorem fourthMoment_integral (a b c : ℝ) (i : Fin 3) {l h : ℝ}
    (hl : 0 < l) (hlh : l ≤ h) (hh : h < 1) :
    (∫ u in l..h, (a*(u/(1-u))^2+b*(u/(1-u))+c)*u^i.val/(u*(1-u)^2)) =
      fourthMomentPrimitive a b c i (h/(1-h)) -
      fourthMomentPrimitive a b c i (l/(1-l)) := by
  have h0 (u : ℝ) (hu : u ∈ Icc l h) : 0 < u := hl.trans_le hu.1
  have h1 (u : ℝ) (hu : u ∈ Icc l h) : u < 1 := hu.2.trans_lt hh
  have hp : ContinuousOn (fun x => fourthMomentPrimitive a b c i (x/(1-x))) (Icc l h) :=
    fun u hu => (fourthMoment_deriv a b c i (h0 u hu) (h1 u hu)).continuousAt.continuousWithinAt
  have hyr : ContinuousOn (fun u : ℝ => u/(1-u)) (Icc l h) :=
    continuousOn_id.div (continuous_const.sub continuous_id).continuousOn
      (fun u hu => sub_ne_zero.mpr (ne_of_gt (h1 u hu)))
  have hpol : ContinuousOn (fun u : ℝ => a*(u/(1-u))^2+b*(u/(1-u))+c) (Icc l h) :=
    ((continuousOn_const.mul (hyr.pow 2)).add (continuousOn_const.mul hyr)).add continuousOn_const
  have hf : ContinuousOn (fun u : ℝ =>
      (a*(u/(1-u))^2+b*(u/(1-u))+c)*u^i.val/(u*(1-u)^2)) (Icc l h) := by
    refine (hpol.mul (continuousOn_id.pow _)).div
      (continuousOn_id.mul ((continuous_const.sub continuous_id).continuousOn.pow 2)) ?_
    intro u hu
    change u*(1-u)^2 ≠ 0
    exact mul_ne_zero (h0 u hu).ne' (pow_ne_zero _ (sub_ne_zero.mpr (h1 u hu).ne'))
  exact integral_eq_sub_of_hasDerivAt_of_le hlh hp (fun u hu =>
    fourthMoment_deriv a b c i (hl.trans hu.1) (hu.2.trans hh))
    (hf.intervalIntegrable_of_Icc hlh)

end ChenTriangle

namespace ChenTriangle

open MeasureTheory intervalIntegral

/-- The mass, first moment, and secant moment of a linear density on the unit interval. -/
theorem fourth_linear_density_moments (a b : ℝ) :
    (∫ t in (0:ℝ)..1, a+b*t) = a+b/2 ∧
    (∫ t in (0:ℝ)..1, t*(a+b*t)) = a/2+b/3 ∧
    (∫ t in (0:ℝ)..1, t*(1-t)*(a+b*t)) = (a+b/2)/6 := by
  have h0 : IntervalIntegrable (fun _ : ℝ => a) volume 0 1 := intervalIntegrable_const
  have h1 : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => t^2) volume 0 1 :=
    (continuous_id.pow _).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun t : ℝ => t^3) volume 0 1 :=
    (continuous_id.pow _).intervalIntegrable _ _
  have i1 : (∫ t in (0:ℝ)..1, t) = 1/2 := by
    convert (integral_pow (a:=(0:ℝ)) (b:=(1:ℝ)) (n:=1)) using 1 <;> norm_num
  have i2 : (∫ t in (0:ℝ)..1, t^2) = 1/3 := by
    rw [integral_pow]
    norm_num
  have i3 : (∫ t in (0:ℝ)..1, t^3) = 1/4 := by
    rw [integral_pow]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_add h0 (h1.const_mul _),intervalIntegral.integral_const,
      smul_eq_mul,intervalIntegral.integral_const_mul,i1]
    ring
  · have eq (t : ℝ) : t*(a+b*t) = a*t+b*t^2 := by ring
    simp_rw [eq]
    rw [intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,i1,i2]
    ring
  · have eq (t : ℝ) : t*(1-t)*(a+b*t) = (a*t+(b-a)*t^2)-b*t^3 := by ring
    simp_rw [eq]
    rw [intervalIntegral.integral_sub ((h1.const_mul _).add (h2.const_mul _)) (h3.const_mul _),
      intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,i1,i2,i3]
    ring

end ChenTriangle

end PartSieveFourthMoments

section PartSieveFourthWeight

open MeasureTheory Set intervalIntegral

namespace ChenTriangle

noncomputable def fourthMinor (v : ℝ) : ℝ :=
  270*max 0 (min v (1/4)-1/5)

theorem fourthMinor_nonneg (v : ℝ) : 0 ≤ fourthMinor v := by
  exact mul_nonneg (by norm_num) (le_max_left _ _)

theorem fourthMinor_continuous : Continuous fourthMinor := by
  have hmin : Continuous (fun v : ℝ => min v (1/4)) :=
    continuous_min.comp (continuous_id.prodMk continuous_const)
  have hmax : Continuous (fun v : ℝ => max 0 (min v (1/4)-1/5)) :=
    continuous_max.comp (continuous_const.prodMk (hmin.sub continuous_const))
  have hc : Continuous (fun _ : ℝ => (270:ℝ)) := continuous_const
  exact hc.mul hmax

theorem fourthMinor_le_slope {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    fourthMinor v ≤ fourthSlope v := by
  by_cases h : v ≤ 1/5
  · unfold fourthMinor
    rw [max_eq_left (by linarith [min_le_left v (1/4 : ℝ)])]
    simpa using fourthSlope_nonneg hv hv'
  · by_cases h' : v ≤ 1/4
    · unfold fourthMinor
      rw [min_eq_left h',max_eq_right (by linarith)]
      exact fourthSlope_ge_linear (le_of_not_ge h) h'
    · unfold fourthMinor
      rw [min_eq_right (le_of_not_ge h')]
      norm_num
      exact fourthSlope_ge_constant (le_of_not_ge h') hv'

theorem fourthMinor_integral {b : ℝ} (hb : 1/5 ≤ b) :
    (∫ v in (1 / 5 : ℝ)..b, fourthMinor v) =
      135*(min (1/4) b-1/5)^2+(27/2)*max 0 (b-1/4) := by
  have hlo {c : ℝ} (hc₁ : 1/5 ≤ c) (hc₂ : c ≤ 1/4) :
      (∫ v in (1/5:ℝ)..c, fourthMinor v) = 135*(c-1/5)^2 := by
    have hi : (∫ v in (1/5:ℝ)..c, fourthMinor v) =
        ∫ v in (1/5:ℝ)..c, 270*(v-1/5) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hc₁] at hv
      unfold fourthMinor
      rw [min_eq_left (hv.2.trans hc₂),max_eq_right (sub_nonneg.mpr hv.1)]
    rw [hi]
    have hD (v : ℝ) : HasDerivAt (fun x : ℝ => 135*(x-1/5)^2) (270*(v-1/5)) v := by
      convert (((hasDerivAt_id v).sub_const (1/5:ℝ)).pow 2).const_mul 135 using 1
      · funext x
        simp only [Pi.pow_apply,id_eq]
      · simp only [id_eq,Nat.cast_ofNat,mul_one]
        ring
    have hc : Continuous (fun v : ℝ => 270*(v-1/5)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hD v) (hc.intervalIntegrable (1/5) c)]
    ring
  have hhi {c : ℝ} (hc : 1/4 ≤ c) :
      (∫ v in (1/4:ℝ)..c, fourthMinor v) = (27/2)*(c-1/4) := by
    have hh : (∫ v in (1/4:ℝ)..c, fourthMinor v) = ∫ _ in (1/4:ℝ)..c, (27/2:ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hc] at hv
      unfold fourthMinor
      rw [min_eq_right hv.1]
      norm_num
    rw [hh,intervalIntegral.integral_const,smul_eq_mul]
    ring
  by_cases hh : b ≤ 1/4
  · rw [hlo hb hh,min_eq_right hh,max_eq_left (sub_nonpos.mpr hh),mul_zero,add_zero]
  · have hh' : 1/4 ≤ b := le_of_not_ge hh
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (fourthMinor_continuous.intervalIntegrable (a:=1/5) (b:=1/4))
      (fourthMinor_continuous.intervalIntegrable (a:=1/4) (b:=b)),
      hlo (by norm_num : (1/5:ℝ) ≤ 1/4) le_rfl,hhi hh',
      min_eq_left hh',max_eq_right (sub_nonneg.mpr hh')]

noncomputable def fourthJHigh (u : ℝ) : ℝ :=
  ((27/2)*max 0 (u/(1-u)-1/4))/(u*(1-u)^2)

noncomputable def fourthJLow (u : ℝ) : ℝ :=
  (135*(max 0 (min (1/4) (u/(1-u))-1/5))^2)/(u*(1-u)^2)

theorem fourthWeight_base_nonneg {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3) :
    0 ≤ marginalSlope (1/u-1)/u^3-fourthJHigh u-fourthJLow u := by
  let b := u/(1-u)
  have hu₁ : 0 < 1-u := by linarith
  by_cases hb : 1/5 ≤ b
  · have hr := fourthResidual_base_nonneg hu hu' (by norm_num : (0:ℝ)<1/5) hb le_rfl
      fourthMinor (fourthMinor_continuous.intervalIntegrable (1/5) b)
      (fun v hv => fourthMinor_le_slope
        ((by norm_num : (0:ℝ)<1/5).trans_le hv.1) (hv.2.trans
          ((div_le_iff₀ hu₁).mpr (by linarith))))
    rw [fourthMinor_integral hb] at hr
    have hmax : max 0 (min (1/4) b-1/5) = min (1/4) b-1/5 :=
      max_eq_right (sub_nonneg.mpr (le_min (by norm_num) hb))
    unfold fourthJHigh fourthJLow
    change 0 ≤ marginalSlope (1/u-1)/u^3 -
      (27/2)*max 0 (b-1/4)/(u*(1-u)^2) -
      135*(max 0 (min (1/4) b-1/5))^2/(u*(1-u)^2)
    rw [hmax]
    rw [add_div] at hr
    linarith only [hr]
  · have hb₁ : b ≤ 1/4 := by linarith
    have hh : 2 ≤ 1/u-1 := by
      have hf := (le_div_iff₀ hu).mpr (show 3*u ≤ 1 by linarith)
      linarith
    unfold fourthJHigh fourthJLow
    change 0 ≤ marginalSlope (1/u-1)/u^3 -
      (27/2)*max 0 (b-1/4)/(u*(1-u)^2) -
      135*(max 0 (min (1/4) b-1/5))^2/(u*(1-u)^2)
    rw [min_eq_right hb₁,max_eq_left (sub_nonpos.mpr hb₁),
      max_eq_left (by linarith),mul_zero,zero_div,sub_zero]
    norm_num
    exact div_nonneg (marginalSlope_nonneg (by simpa only [one_div] using hh)) (by positivity)

end ChenTriangle

end PartSieveFourthWeight

section PartSieveMarginalGrid

open MeasureTheory Set Real intervalIntegral BuchstabSwitching

namespace ChenTriangle

theorem marginalSlope_antitone : AntitoneOn marginalSlope (Ici 2) := by
  intro x hx y hy hxy
  have hx' : 2 ≤ x := hx
  have hy' : 2 ≤ y := hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hm := buchstabf_monotoneOn (c:=2) (by norm_num)
    (show x ∈ Ioi 0 from hx0) (show y ∈ Ioi 0 from hy0) hxy
  have ha := buchstabF_antitoneOn (c:=2) (by norm_num)
    (show x-1 ∈ Ioi 0 by show 0<x-1; linarith)
    (show y-1 ∈ Ioi 0 by show 0<y-1; linarith) (by linarith : x-1≤y-1)
  have hpos : 0 ≤ buchstabF 2 (y-1)-buchstabf 2 y := by
    have h := marginalSlope_nonneg hy'
    unfold marginalSlope at h
    simpa only [zero_mul] using (le_div_iff₀ hy0).mp h
  unfold marginalSlope
  exact (div_le_div_of_nonneg_left hpos hx0 hxy).trans
    (div_le_div_of_nonneg_right (by linarith) hx0.le)

theorem marginalZ_continuousOn {A : ℝ} :
    ContinuousOn (marginalZ A) (Ioc 0 (A/3)) := by
  have hp (x : ℝ) (hx : x∈Ioc 0 (A/3)) : x ≠ 0 := hx.1.ne'
  have hc : ContinuousOn (fun x : ℝ => A/x-1) (Ioc 0 (A/3)) :=
    (continuousOn_const.div continuousOn_id hp).sub continuousOn_const
  apply ContinuousOn.div ((marginalSlope_continuous.comp hc) ?_)
    (continuousOn_id.pow _) (fun x hx => pow_ne_zero _ (hp x hx))
  intro x hx
  have he := (le_div_iff₀ hx.1).mpr (show 3*x ≤ A by linarith [hx.2])
  show 1 < A/x-1
  linarith

theorem marginalZ_nonneg {A z : ℝ} (hz : 0 < z) (hA : 3*z ≤ A) :
    0 ≤ marginalZ A z := by
  unfold marginalZ
  have he := (le_div_iff₀ hz).mpr hA
  exact div_nonneg (marginalSlope_nonneg (by linarith)) (by positivity)

/-- A central sample on an interval of size d is bounded by integrating
the profile over its right half and bounding the slow monomial separately. -/
theorem marginal_midpoint_cell {A a b x : ℝ}
    (ha : 0 < a) (hx : a ≤ x) (hxb : x ≤ b) (hA : 3*b ≤ A) :
    (b-x)*(x/b)^3*marginalZ A x ≤
      (marginalG (A/x-1)-marginalG (A/b-1))/A^2 := by
  have h0 : 0 < x := ha.trans_le hx
  have hb : 0 < b := h0.trans_le hxb
  have hp : 0 < A := by linarith
  have hxs (y : ℝ) (hy : y∈Icc x b) : 0<y := h0.trans_le hy.1
  have hhi (y : ℝ) (hy : y∈Icc x b) : y≤A/3 := by linarith [hy.2]
  have hi : IntervalIntegrable (marginalZ A) volume x b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxb]
    exact marginalZ_continuousOn.mono fun y hy => ⟨hxs y hy,hhi y hy⟩
  have hright (y : ℝ) (hy : y∈Icc x b) :
      (x/b)^3*marginalZ A x ≤ marginalZ A y := by
    have hy0 := hxs y hy
    have hxs' : A/y-1≤A/x-1 := sub_le_sub_right (div_le_div_of_nonneg_left hp.le h0 hy.1) _
    have hAx := (le_div_iff₀ h0).mpr (show 3*x≤A by linarith)
    have hAy := (le_div_iff₀ hy0).mpr (show 3*y≤A by linarith [hy.2])
    have hsx : 2 ≤ A/x-1 := by linarith
    have hsy : 2 ≤ A/y-1 := by linarith
    have ht := marginalSlope_antitone hsy hsx hxs'
    have hxe : (x/b)^3*marginalZ A x = marginalSlope (A/x-1)/b^3 := by
      unfold marginalZ
      field_simp
    rw [hxe]
    unfold marginalZ
    refine (div_le_div_of_nonneg_right ht (by positivity : 0≤b^3)).trans ?_
    exact div_le_div_of_nonneg_left (marginalSlope_nonneg hsy) (by positivity)
      (pow_le_pow_left₀ hy0.le hy.2 3)
  have h := integral_mono_on hxb intervalIntegrable_const hi hright
  rw [intervalIntegral.integral_const,smul_eq_mul,marginal_z_integral h0 hxb hA] at h
  simpa [mul_assoc] using h

/-- A coarse h-band has certified total mass from two endpoint values.
Use the asserted majorant only on the subinterval where the aperture is active. -/
theorem marginal_weighted_cell {A a b K : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hA : 3*b ≤ A) {w : ℝ → ℝ}
    (hw : ∀ z ∈ Icc a b, w z ≤ K)
    (hw' : IntervalIntegrable (fun z => w z * marginalZ A z) volume a b) :
    (∫ z in a..b, w z * marginalZ A z) ≤
      K * (marginalG (A/a-1)-marginalG (A/b-1))/A^2 := by
  have hi : IntervalIntegrable (marginalZ A) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact marginalZ_continuousOn.mono fun z h => ⟨ha.trans_le h.1,by
      linarith [h.2]⟩
  have hr := intervalIntegral.integral_mono_on hab hw' (hi.const_mul K) (fun z hz =>
    mul_le_mul_of_nonneg_right (hw z hz) (marginalZ_nonneg (ha.trans_le hz.1)
      (by linarith [hz.2])))
  rw [intervalIntegral.integral_const_mul, marginal_z_integral ha hab hA] at hr
  simpa only [mul_div_assoc] using hr

/-- Enlarge the numerator parameter downwards before evaluating the
endpoint difference, so long as the smaller parameter still allows h≥2. -/
theorem marginalZ_le_of_lower_parameter {A A' z : ℝ} (hz : 0 < z)
    (h₀ : 3*z ≤ A') (h₁ : A' ≤ A) : marginalZ A z ≤ marginalZ A' z := by
  unfold marginalZ
  apply div_le_div_of_nonneg_right _ (by positivity : 0≤z^3)
  have hx := (le_div_iff₀ hz).mpr h₀
  have hxx := div_le_div_of_nonneg_right h₁ hz.le
  exact marginalSlope_antitone (show 2 ≤ A'/z-1 by linarith)
    (show 2 ≤ A/z-1 by linarith) (by linarith)

theorem marginal_G_two : marginalG 2 = -2 := by
  unfold marginalG
  rw [buchstabf_le_two 2 le_rfl]
  norm_num [buchstabF_on_zero_three 2 (show 0<(3:ℝ) by norm_num) (le_refl 3)]

theorem marginalG_mono : MonotoneOn marginalG (Ici 2) := by
  intro a ha b hb hab
  have h := marginal_integral ha hab
  have hi : 0 ≤ ∫ h in a..b, (h+1)*marginalSlope h :=
    intervalIntegral.integral_nonneg hab (fun h hh =>
    mul_nonneg (by linarith [show 2≤a from ha,hh.1])
      (marginalSlope_nonneg ((show 2≤a from ha).trans hh.1)))
  linarith

end ChenTriangle

end PartSieveMarginalGrid

section PartSieveMarginalBins

open MeasureTheory Set Real intervalIntegral

namespace ChenTriangle

/-- At a fixed residual parameter A, use an outward closed h-band.
The original z interval can be arbitrarily fine. -/
theorem marginal_h_band {A a b l r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hl2 : 2 ≤ l) (hl : l ≤ A/b-1) (hr : A/a-1 ≤ r) :
    (∫ z in a..b, marginalZ A z) ≤ (marginalG r-marginalG l)/A^2 := by
  have hb := ha.trans_le hab
  have hA : 3*b ≤ A := (le_div_iff₀ hb).mp (show 3≤A/b by linarith)
  have hA' : 0 ≤ A := by linarith
  have hy : A/b-1 ≤ A/a-1 :=
    sub_le_sub_right (div_le_div_of_nonneg_left hA' ha hab) _
  have h1 := marginalG_mono (show l ∈ Ici 2 from hl2)
    (show A/b-1 ∈ Ici 2 from hl2.trans hl) hl
  have h2 := marginalG_mono (show A/a-1 ∈ Ici 2 from hl2.trans (hl.trans hy))
    (show r ∈ Ici 2 from hl2.trans (hl.trans (hy.trans hr))) hr
  rw [marginal_z_integral ha hab hA]
  exact div_le_div_of_nonneg_right (sub_le_sub h2 h1) (sq_nonneg _)

/-- In h coordinates an upper bound for the angle and pair mass applies
to the full interval between two evaluated G endpoints. -/
theorem weighted_h_band {a b K : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : ∀ h ∈ Icc a b, w h ≤ K)
    (hwi : IntervalIntegrable (fun h => w h * ((h+1)*marginalSlope h)) volume a b) :
    (∫ h in a..b, w h * ((h+1)*marginalSlope h)) ≤ K*(marginalG b-marginalG a) := by
  have hi : IntervalIntegrable (fun h => (h+1)*marginalSlope h) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_id.add continuousOn_const).mul
      (marginalSlope_continuous.mono (fun h hh => by
        show 1<h
        linarith [hh.1]))
  have hm := intervalIntegral.integral_mono_on hab hwi (hi.const_mul K) (fun h hh =>
    mul_le_mul_of_nonneg_right (hw h hh) (mul_nonneg (by linarith [hh.1])
      (marginalSlope_nonneg (ha.trans hh.1))))
  rwa [intervalIntegral.integral_const_mul, marginal_integral ha hab] at hm

/-- Majorize a weighted z integral inside a residual-parameter interval
by one endpoint parameter and an entire h-band. -/
theorem marginal_box_majorant {A A' a b K l r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hl2 : 2 ≤ l)
    (hl : l ≤ A'/b-1) (hr : A'/a-1 ≤ r)
    (hA : A' ≤ A) (hK : 0 ≤ K) {w : ℝ → ℝ}
    (hw : ∀ z ∈ Icc a b, w z ≤ K)
    (hwi : IntervalIntegrable (fun z => w z*marginalZ A z) volume a b) :
    (∫ z in a..b, w z * marginalZ A z) ≤
      K*(marginalG r-marginalG l)/(A')^2 := by
  have hb := ha.trans_le hab
  have hA' : 3*b ≤ A' := (le_div_iff₀ hb).mp (show 3≤A'/b by linarith)
  have hi : IntervalIntegrable (marginalZ A') volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact marginalZ_continuousOn.mono (fun z hz => ⟨ha.trans_le hz.1, by
      linarith [hz.2]⟩)
  have hm := intervalIntegral.integral_mono_on hab hwi (hi.const_mul K) (fun z hz => by
    have hz0 := ha.trans_le hz.1
    have hz1 : 3*z ≤ A' := by linarith [hz.2]
    exact (mul_le_mul_of_nonneg_right (hw z hz) (marginalZ_nonneg hz0 (hz1.trans hA))).trans
      (mul_le_mul_of_nonneg_left (marginalZ_le_of_lower_parameter hz0 hz1 hA) hK))
  rw [intervalIntegral.integral_const_mul] at hm
  exact hm.trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (marginal_h_band ha hab hl2 hl hr) hK)

end ChenTriangle

end PartSieveMarginalBins

section PartSieveMarginalWeighted

open MeasureTheory Set Real intervalIntegral

namespace ChenTriangle

/-- Weighted form of the same change of variable. It allows the geometric
and angular factors to be bounded on a coarse grid in the h coordinate. -/
theorem marginal_z_weighted {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hA : 0 < A) (w : ℝ → ℝ) :
    (∫ z in a..b, w z*marginalZ A z) =
      (∫ h in (A/b-1)..(A/a-1), w (A/(h+1))*((h+1)*marginalSlope h))/A^2 := by
  let H : ℝ → ℝ := fun z => A/z-1
  let G : ℝ → ℝ := fun h => w (A/(h+1))*((h+1)*marginalSlope h)
  have hc : ContinuousOn H (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_const.div continuousOn_id
      (fun z (hz : z ∈ Icc a b) => (ha.trans_le hz.1).ne')).sub continuousOn_const
  have hd (z : ℝ) (hz : z ∈ Ioo (min a b) (max a b)) :
      HasDerivAt H (-A/z^2) z := by
    rw [min_eq_left hab,max_eq_right hab] at hz
    have h0 : z ≠ 0 := (ha.trans hz.1).ne'
    convert (((hasDerivAt_const z A).div (hasDerivAt_id z) h0).sub_const 1) using 1
    · rfl
    · simp
  have hsgn (z : ℝ) (hz : z ∈ Ioo (min a b) (max a b)) : -A/z^2 ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg z)
  have h := integral_deriv_smul_comp_of_deriv_nonpos (g := G) hc hd hsgn
  simp only [smul_eq_mul,Function.comp_apply] at h
  have hi : (∫ z in a..b, (-A/z^2)*G (H z)) =
      -A^2 * (∫ z in a..b, w z*marginalZ A z) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab] at hz
    have hz' := (ha.trans_le hz.1).ne'
    have hh : H z+1 = A/z := by dsimp [H]; ring
    have hz'' : A/(H z+1)=z := by rw [hh]; field_simp
    unfold G marginalZ
    dsimp only
    rw [hz'',hh]
    dsimp [H]
    field_simp
  rw [hi,integral_symm (a := H b) (b := H a)] at h
  have heq : (∫ z in a..b, w z*marginalZ A z)*A^2 =
      ∫ h in (A/b-1)..(A/a-1), w (A/(h+1))*((h+1)*marginalSlope h) := by
    change -A^2 * (∫ z in a..b, w z*marginalZ A z) =
      -(∫ h in (A/b-1)..(A/a-1), w (A/(h+1))*((h+1)*marginalSlope h)) at h
    linarith
  exact (eq_div_iff (pow_ne_zero _ hA.ne')).mpr heq

end ChenTriangle

end PartSieveMarginalWeighted

section PartSieveMarginalLevel

open MeasureTheory Set Real intervalIntegral BuchstabSwitching

namespace ChenTriangle

theorem f_profile_level_integral {P z C D : ℝ}
    (hz : 0 < z) (hC : P+3*z ≤ C) (hCD : C ≤ D) :
    (buchstabf 2 ((D-P)/z-1)-buchstabf 2 ((C-P)/z-1))/z =
      ∫ L in C..D, marginalZ (L-P) z * z := by
  let H : ℝ → ℝ := fun L => (L-P)/z-1
  have hH (x : ℝ) (hx : x∈Icc C D) : H x ∈ Ioi (1:ℝ) := by
    have h := (le_div_iff₀ hz).mpr (show 3*z≤x-P by linarith [hx.1])
    show 1 < (x-P)/z-1
    linarith
  have hc : ContinuousOn H (Icc C D) :=
    ((continuous_sub_right _).continuousOn.div_const _).sub continuousOn_const
  have hc' : ContinuousOn (fun x => buchstabf 2 (H x)/z) (Icc C D) :=
    ((buchstabf_continuousOn 2).comp hc (fun x hx =>
      mem_Ioi.mpr (zero_lt_one.trans (mem_Ioi.mp (hH x hx))))).div_const _
  have hi : IntervalIntegrable (fun L => marginalZ (L-P) z * z) volume C D := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hCD]
    change ContinuousOn (fun L => marginalSlope (H L)/z^3*z) (Icc C D)
    exact ((marginalSlope_continuous.comp hc hH).div_const _).mul continuousOn_const
  have hderiv (x : ℝ) (hx : x ∈ Ioo C D) :
      HasDerivAt (fun x => buchstabf 2 (H x)/z) (marginalZ (x-P) z*z) x := by
    have hH2 : 2 < H x := by
      have h := (lt_div_iff₀ hz).mpr (show 3*z<x-P by linarith [hx.1])
      dsimp [H]
      linarith
    have hg : HasDerivAt H (1/z) x := by
      simpa only [id_eq] using (((hasDerivAt_id x).sub_const P).div_const z).sub_const 1
    have h := ((marginalSlope_deriv hH2).comp x hg).div_const z
    convert h using 1
    · rfl
    · unfold marginalZ
      dsimp [H]
      field_simp
  have h' := integral_eq_sub_of_hasDerivAt_of_le hCD hc' hderiv hi
  rw [h']
  exact sub_div _ _ _

end ChenTriangle

end PartSieveMarginalLevel

section PartSieveMarginalMoments

open MeasureTheory intervalIntegral Set BuchstabSwitching

namespace ChenTriangle

noncomputable def marginalU (u : ℝ) : ℝ := marginalZ 1 u

theorem marginal_u_mass {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    (∫ u in a..b, marginalU u) = marginalG (1/a-1)-marginalG (1/b-1) := by
  unfold marginalU
  simpa using marginal_z_integral (A:=1) ha hab (by linarith : 3*b≤1)

theorem marginal_u_first {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    (∫ u in a..b, u*marginalU u) =
      buchstabf 2 (1/a-1)-buchstabf 2 (1/b-1) := by
  unfold marginalU
  rw [marginal_z_weighted ha hab (by norm_num : (0:ℝ)<1) (fun t => t)]
  have hb₀ : 0 < b := ha.trans_le hab
  have h₂ : 2 ≤ 1/b-1 := by
    have h := (le_div_iff₀ hb₀).mpr (show 3*b≤1 by linarith)
    linarith
  have hxy : 1/b-1 ≤ 1/a-1 := by
    exact sub_le_sub_right (div_le_div_of_nonneg_left zero_le_one ha hab) _
  rw [one_pow,div_one]
  have hf (t : ℝ) (ht : t∈Icc (1/b-1) (1/a-1)) : 1<t := by
    linarith [ht.1]
  have hi : IntervalIntegrable marginalSlope volume (1/b-1) (1/a-1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    apply marginalSlope_continuous.mono
    exact fun t ht => hf t ht
  calc
    _ = ∫ h in (1/b-1)..(1/a-1), marginalSlope h := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hxy] at ht
      have he : t+1 ≠ 0 := by linarith [hf t ht]
      field_simp
    _ = _ := by
      apply integral_eq_sub_of_hasDerivAt_of_le hxy
        ((buchstabf_continuousOn 2).mono (fun t ht => by show 0<t; linarith [hf t ht])) _ hi
      exact fun t ht => marginalSlope_deriv (h₂.trans_lt ht.1)

private theorem marginal_u_integrable {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1/3) :
    IntervalIntegrable marginalU volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  unfold marginalU
  exact marginalZ_continuousOn.mono fun t ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩

set_option maxHeartbeats 500000 in
/-- Bound a center moment by a secant line on a subinterval. -/
theorem marginal_u_second_cell {a b c : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1/3) :
    (∫ u in a..b, (u-c)^2*marginalU u) ≤
      (a+b-2*c)*(buchstabf 2 (1/a-1)-buchstabf 2 (1/b-1)) +
      (c^2-a*b)*(marginalG (1/a-1)-marginalG (1/b-1)) := by
  have hm : ContinuousOn marginalU (Icc a b) := by
    unfold marginalU
    exact marginalZ_continuousOn.mono fun t ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩
  have hi₀ := marginal_u_integrable ha hab hb
  have hi₁ : IntervalIntegrable (fun t => t*marginalU t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_id.mul hm
  have hi₂ : IntervalIntegrable (fun t => (t-c)^2*marginalU t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact ((continuous_sub_right _).continuousOn.pow _).mul hm
  have hr : ∀ t∈Icc a b, (t-c)^2*marginalU t ≤
      (a+b-2*c)*(t*marginalU t)+(c^2-a*b)*marginalU t := by
    intro t ht
    have h₀ := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    have h₁ : 0 ≤ marginalU t :=
      marginalZ_nonneg (A:=1) (ha.trans_le ht.1) (by linarith [ht.2])
    have he : (t-c)^2 ≤ (a+b-2*c)*t+(c^2-a*b) := by nlinarith
    have ht' := mul_le_mul_of_nonneg_right he h₁
    convert ht' using 1
    ring
  have h := intervalIntegral.integral_mono_on hab hi₂
    ((hi₁.const_mul _).add (hi₀.const_mul _)) hr
  rw [integral_add (hi₁.const_mul _) (hi₀.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,marginal_u_first ha hab hb,marginal_u_mass ha hab hb] at h
  exact h

end ChenTriangle

end PartSieveMarginalMoments

section PartSieveEndpoint

open MeasureTheory Set
open scoped ENNReal

namespace ChenTriangle

noncomputable def endpointLeft (M : Measure ℝ) (W m : ℝ) : ℝ :=
  W*(1-m)-((∫ _, (1:ℝ) ∂M)-(∫ x, x ∂M))

noncomputable def endpointRight (M : Measure ℝ) (W m : ℝ) : ℝ :=
  W*m-(∫ x, x ∂M)

noncomputable def endpointExtend (M : Measure ℝ) (W m : ℝ) : Measure ℝ :=
  M + ENNReal.ofReal (endpointLeft M W m) • Measure.dirac 0 +
    ENNReal.ofReal (endpointRight M W m) • Measure.dirac 1

theorem endpointExtend_compl_unit (M : Measure ℝ) (W m : ℝ)
    (hM : M (Icc (0:ℝ) 1)ᶜ = 0) :
    endpointExtend M W m (Icc (0:ℝ) 1)ᶜ = 0 := by
  have hs : MeasurableSet (Icc (0:ℝ) 1)ᶜ := measurableSet_Icc.compl
  simp [endpointExtend,add_apply,hM,hs]

theorem endpointExtend_integrable {M : Measure ℝ} {W m : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f M) : Integrable f (endpointExtend M W m) := by
  have h0 : Integrable f (Measure.dirac (0:ℝ)) := integrable_dirac (by simp)
  have h1 : Integrable f (Measure.dirac (1:ℝ)) := integrable_dirac (by simp)
  exact (hf.add_measure (h0.smul_measure ENNReal.ofReal_ne_top)).add_measure
    (h1.smul_measure ENNReal.ofReal_ne_top)

theorem endpointExtend_integral {M : Measure ℝ} {W m : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f M) (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (∫ x, f x ∂endpointExtend M W m) =
      (∫ x, f x ∂M)+endpointLeft M W m*f 0+endpointRight M W m*f 1 := by
  have h0 : Integrable f (ENNReal.ofReal (endpointLeft M W m) • Measure.dirac (0:ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable f (ENNReal.ofReal (endpointRight M W m) • Measure.dirac (1:ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [endpointExtend,integral_add_measure (hf.add_measure h0) h1,
    integral_add_measure hf h0]
  simp [ENNReal.toReal_ofReal hl, ENNReal.toReal_ofReal hr, smul_eq_mul]

theorem endpointExtend_integral_le {M : Measure ℝ} {W m : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f M) (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m)
    (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1) :
    (∫ x, f x ∂M) ≤ ∫ x, f x ∂endpointExtend M W m := by
  rw [endpointExtend_integral hf hl hr]
  linarith only [mul_nonneg hl h0,mul_nonneg hr h1]

theorem endpointExtend_mass {M : Measure ℝ} {W m : ℝ}
    (hM : Integrable (fun _ : ℝ => (1:ℝ)) M)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (∫ _, (1:ℝ) ∂endpointExtend M W m) = W := by
  rw [endpointExtend_integral hM hl hr]
  unfold endpointLeft endpointRight
  ring

theorem endpointExtend_moment {M : Measure ℝ} {W m : ℝ}
    (hM : Integrable (fun x : ℝ => x) M)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (∫ x, x ∂endpointExtend M W m) = W*m := by
  rw [endpointExtend_integral hM hl hr]
  unfold endpointRight
  ring

theorem endpointExtend_secant {M : Measure ℝ} {W m : ℝ}
    (hM : Integrable (fun x : ℝ => x*(1-x)) M)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (∫ x, x*(1-x) ∂endpointExtend M W m) = ∫ x, x*(1-x) ∂M := by
  rw [endpointExtend_integral hM hl hr]
  ring

set_option maxHeartbeats 1200000 in
theorem endpointExtend_variance {M : Measure ℝ} {W m : ℝ}
    (hM : Integrable (fun _ : ℝ => (1:ℝ)) M) (hX : Integrable (fun x : ℝ => x) M)
    (hQ : Integrable (fun x : ℝ => x*(1-x)) M)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (∫ x, (x-m)^2 ∂endpointExtend M W m) = W*m*(1-m) - (∫ x, x*(1-x) ∂M) := by
  let M' := endpointExtend M W m
  have h₁ : Integrable (fun _ : ℝ => (1:ℝ)) M' := endpointExtend_integrable hM
  have h₂ : Integrable (fun x : ℝ => x) M' := endpointExtend_integrable hX
  have h₃ : Integrable (fun x : ℝ => x*(1-x)) M' := endpointExtend_integrable hQ
  have hp : (fun x : ℝ => (x-m)^2) =
      fun x => ((1-2*m)*x+m^2*1)-x*(1-x) := by
    funext x
    ring
  rw [hp]
  change (∫ x, ((1-2*m)*x + m^2*1) - x*(1-x) ∂M') = _
  have hsum : Integrable (fun x : ℝ => (1-2*m)*x+m^2*1) M' :=
    (h₂.const_mul (1-2*m)).add (h₁.const_mul (m^2))
  rw [integral_sub hsum h₃,integral_add (h₂.const_mul (1-2*m)) (h₁.const_mul (m^2)),
    integral_const_mul,integral_const_mul]
  dsimp only [M']
  rw [endpointExtend_moment hX hl hr, endpointExtend_mass hM hl hr,endpointExtend_secant hQ hl hr]
  ring

theorem endpointExtend_variance_le {M : Measure ℝ} {W m r : ℝ}
    (hM : Integrable (fun _ : ℝ => (1:ℝ)) M) (hX : Integrable (fun x : ℝ => x) M)
    (hQ : Integrable (fun x : ℝ => x*(1-x)) M)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m)
    (hq : (1-r)*(W*m*(1-m)) ≤ ∫ x, x*(1-x) ∂M) :
    (∫ x, (x-m)^2 ∂endpointExtend M W m) ≤ r*(W*m*(1-m)) := by
  rw [endpointExtend_variance hM hX hQ hl hr]
  nlinarith only [hq]

end ChenTriangle

end PartSieveEndpoint

section PartSieveMarginalTail

open MeasureTheory intervalIntegral BuchstabSwitching

namespace ChenTriangle

theorem marginalG_nonpos {s : ℝ} (hs : 2 ≤ s) : marginalG s ≤ 0 := by
  have h0 : 0 < s := by linarith
  have h1 : 0 < s+1 := by linarith
  have hf := buchstabf_monotoneOn (c:=2) (by norm_num)
    (show s∈Set.Ioi 0 from h0) (show s+1∈Set.Ioi 0 from h1)
    (by linarith : s ≤ s+1)
  have hl := buchstabf_lt_buchstabF (c:=2) (s:=s+1) (by norm_num) h1
  exact mul_nonpos_of_nonneg_of_nonpos h1.le (sub_nonpos.mpr (hf.trans hl.le))

/-- The remaining profile measure above the last table endpoint is at
most an explicit factorial bound. -/
theorem marginal_tail_mass {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : (n:ℝ) ≤ b) :
    (∫ h in (n:ℝ)..b, (h+1)*marginalSlope h) ≤
      2*((n:ℝ)+1)/(n.factorial:ℝ) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hF := buchstabF_antitoneOn (c:=2) (by norm_num)
    (show (n:ℝ)∈Set.Ioi 0 from hn₀)
    (show (n:ℝ)+1∈Set.Ioi 0 by show 0<(n:ℝ)+1; positivity)
    (by linarith : (n:ℝ)≤(n:ℝ)+1)
  have sep := sieve_profile_gap hn (s := (n:ℝ)) le_rfl
  have hnpos : 0 ≤ (n:ℝ)+1 := by positivity
  rw [marginal_integral hn' hb]
  have hgn := marginalG_nonpos (hn'.trans hb)
  have h' := mul_le_mul_of_nonneg_left
    (show buchstabF 2 ((n:ℝ)+1)-buchstabf 2 (n:ℝ) ≤ 2/(n.factorial:ℝ) by linarith)
    hnpos
  unfold marginalG at hgn ⊢
  rw [← mul_div_assoc, mul_comm ((n:ℝ)+1) 2] at h'
  linarith

end ChenTriangle

end PartSieveMarginalTail
