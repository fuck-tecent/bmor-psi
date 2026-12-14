import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

section PartSieveProfile

open Real Set MeasureTheory intervalIntegral BuchstabSwitching

namespace Tri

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

end Tri

end PartSieveProfile

section PartSieveProfileSlope

open MeasureTheory Real Set BuchstabSwitching
open scoped Topology

namespace Tri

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

end Tri

end PartSieveProfileSlope

section PartSieveFourthProfile

open MeasureTheory Real Set BuchstabSwitching

namespace Tri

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

end Tri

end PartSieveFourthProfile

section PartSieveMarginal

open MeasureTheory Real Set Filter BuchstabSwitching intervalIntegral
open scoped Topology

namespace Tri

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

end Tri

end PartSieveMarginal

section PartSieveFourthMarginal

open MeasureTheory Real Set Filter BuchstabSwitching intervalIntegral
open scoped Topology

namespace Tri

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

end Tri

end PartSieveFourthMarginal
