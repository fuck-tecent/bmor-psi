import Conjectures.Legendre.RedAExactDivisorModel.CertCurveCachePilotHi
import Conjectures.Legendre.RedAExactDivisorModel.CertCurveCachePilotLo
import Conjectures.Legendre.RedAExactDivisorModel.CertCurveCacheReserve
import Conjectures.Legendre.RedAExactDivisorModel.CertExtraCache
import Conjectures.Legendre.RedAExactDivisorModel.CertHighCost
import Conjectures.Legendre.RedAExactDivisorModel.Harmonic
import Conjectures.Legendre.RedAExactDivisorModel.Toggle

section PartCertLowReal

open Finset

namespace LegendreFloor.RedA.Cert

noncomputable section

def loW : ℕ → ℝ := gradeLimit 280 (Ico 1 126)

def centerField (p : ProjectionData) (h y : ℕ) (i s : ℕ) : ℝ :=
  if i ≤ 9 ∧ s ≤ 395 then p.m (i+h) (s+y) * p.pilot i s + p.extra i s h y else 0

def riskField (p : ProjectionData) (h y : ℕ) (i s : ℕ) : ℝ :=
  if i ≤ 9 ∧ s ≤ 395 then p.r (i+h) (s+y) * |p.pilot i s| else 0

def centerScan (p : ProjectionData) (h y : ℕ) : GradeField :=
  expShifts 9 (fun a => -loW a) 1 125 (maskVisible 280 y (expShifts 9 loW 1 125 (centerField p h y)))

def riskScan (p : ProjectionData) (h y : ℕ) : GradeField :=
  maskVisible 280 y (riskField p h y) + absoluteForward 9 395 280 y loW (Ico 1 126) (riskField p h y) 126

theorem centerField_supported (p : ProjectionData) (h y : ℕ) : GradeSupported 9 395 (centerField p h y) := by
  intro i s hs
  rw [centerField, ite_eq_right (by omega)]

theorem riskField_supported (p : ProjectionData) (h y : ℕ) : GradeSupported 9 395 (riskField p h y) := by
  intro i s hs
  rw [riskField, ite_eq_right (by omega)]

private theorem loW_outside {i : ℕ} (hi : i ∉ Ico 1 126) : loW i = 0 := by
  simp [loW,gradeLimit,hi]

private theorem cellWeights_loW : cellWeights loW (Ico 1 126) = loW := by
  funext i
  by_cases hi : i ∈ Ico 1 126
  · simp [cellWeights,hi]
  · simp [cellWeights,hi,loW_outside hi]

private theorem cellWeights_neg_loW : cellWeights (fun a => -loW a) (Ico 1 126) = fun a => -loW a := by
  funext i
  by_cases hi : i ∈ Ico 1 126
  · simp [cellWeights,hi]
  · simp [cellWeights,hi,loW_outside hi]

theorem loW_nonneg (i : ℕ) : 0 ≤ loW i := by
  by_cases hi : i ∈ Ico 1 126
  · have hi' := mem_Ico.mp hi
    have hi1 : 0 < i := by omega
    have hu : i+1 ≠ 280 := by omega
    rw [loW, gradeLimit, ite_eq_left hi, gradeUpper, ite_eq_right hu, sub_nonneg]
    apply Real.log_le_log _ (gradeLower_mono 280 (Nat.le_succ i))
    unfold gradeLower
    positivity
  · rw [loW_outside hi]

theorem centerScan_eq_convolve (p : ProjectionData) (h y : ℕ) :
    centerScan p h y = gradeConvolve 9 395 (fun a => -loW a)
      (maskVisible 280 y (gradeConvolve 9 395 loW (centerField p h y))) := by
  unfold centerScan
  rw [expShifts_eq_gradeConvolve _ _ _ (centerField_supported p h y), cellWeights_loW]
  rw [expShifts_eq_gradeConvolve _ _ _ (maskVisible_supported (gradeConvolve_supported _ (centerField_supported p h y))),
    cellWeights_neg_loW]

theorem centerScan_invisible (p : ProjectionData) {h y i s : ℕ} (hv : 280 ≤ s+y) :
    centerScan p h y i s = 0 := by
  rw [centerScan_eq_convolve]
  unfold gradeConvolve
  refine sum_eq_zero fun j _ => sum_eq_zero fun a _ => ?_
  have hv' : ¬ s+a+y < 280 := by omega
  simp [maskVisible,hv']

theorem riskScan_invisible (p : ProjectionData) {h y i s : ℕ} (hv : 280 ≤ s+y) :
    riskScan p h y i s = 0 := by
  unfold riskScan
  change maskVisible 280 y (riskField p h y) i s +
    absoluteForward 9 395 280 y loW (Ico 1 126) (riskField p h y) 126 i s = 0
  rw [absoluteForward_invisible _ _ _ _ hv, maskVisible, ite_eq_right (not_lt_of_ge hv), add_zero]

private theorem centerField_eq {p : ProjectionData} (hN : p.N = 9) (hT : p.T = 395) (hR : p.R ≤ 395)
    (h y i s : ℕ) : centerField p h y i s = p.m (i+h) (s+y) * p.pilot i s + p.extra i s h y := by
  unfold centerField
  split_ifs with hI
  · rfl
  have hp : p.pilot i s = 0 := by
    apply ite_eq_right
    omega
  have he : p.extra i s h y = 0 := by
    unfold ProjectionData.extra
    refine sum_eq_zero fun f _ => sum_eq_zero fun v _ => ?_
    have hc : ¬ (i ≤ p.N ∧ p.K ≤ s + (y+v) ∧ s + (y+v) ≤ p.T) := by omega
    simp [ProjectionData.correction,hc]
  rw [hp,he,mul_zero,add_zero]

private theorem riskField_eq {p : ProjectionData} (hN : p.N = 9) (hR : p.R ≤ 395)
    (h y i s : ℕ) : riskField p h y i s = p.r (i+h) (s+y) * |p.pilot i s| := by
  unfold riskField
  split_ifs with hI
  · rfl
  have hp : p.pilot i s = 0 := by
    apply ite_eq_right
    omega
  rw [hp,abs_zero,mul_zero]

theorem lowSlice_le_scans {p : ProjectionData}
    (hN : p.N = 9) (hT : p.T = 395) (hK : p.K = 280) (hR : p.R ≤ 395)
    (hQ : p.Q = signedKernel loW) (hAbsQ : p.AbsQ = absoluteKernel loW (Ico 1 126))
    (hr : ∀ n t, 0 ≤ p.r n t) (d : ℝ) {i s h y : ℕ} (hv : s+y < 280) :
    p.lowSlice d i s h y ≤ d * centerScan p h y i s + riskScan p h y i s := by
  have hc : (∑ j ∈ range (9+1), ∑ a ∈ range (395+1),
      signedKernel loW j a (280-1-(s+y)) * centerField p h y (i+j) (s+a)) = centerScan p h y i s := by
    rw [centerScan_eq_convolve]
    exact signedKernel_eq_operators loW (centerField_supported p h y) hv
  have ha : (∑ j ∈ range (9+1), ∑ a ∈ range (395+1),
      absoluteKernel loW (Ico 1 126) j a (280-1-(s+y)) * riskField p h y (i+j) (s+a)) ≤ riskScan p h y i s := by
    have hs : 280-1-(s+y) = 280-1-s-y := by omega
    rw [hs]
    exact absoluteKernel_scan_passes_le (riskField_supported p h y)
      (fun j a => by rw [riskField_eq hN hR]; exact mul_nonneg (hr _ _) (abs_nonneg _)) loW_nonneg
      (fun _ hi => loW_outside hi) (fun _ hi => (mem_Ico.mp hi).2) hv
  have he : p.lowSlice d i s h y =
      d * (∑ j ∈ range (9+1), ∑ a ∈ range (395+1),
        signedKernel loW j a (280-1-(s+y)) * centerField p h y (i+j) (s+a)) +
        (∑ j ∈ range (9+1), ∑ a ∈ range (395+1),
          absoluteKernel loW (Ico 1 126) j a (280-1-(s+y)) * riskField p h y (i+j) (s+a)) := by
    simp only [ProjectionData.lowSlice, hN,hT,hK,hQ,hAbsQ]
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
    rw [centerField_eq hN hT hR, riskField_eq hN hR]
    rw [show i+h+j = i+j+h by omega, show s+y+a = s+a+y by omega]
    ring
  calc
    p.lowSlice d i s h y = d * centerScan p h y i s +
        (∑ j ∈ range (9+1), ∑ a ∈ range (395+1),
          absoluteKernel loW (Ico 1 126) j a (280-1-(s+y)) * riskField p h y (i+j) (s+a)) := by
      rw [he, hc]
    _ ≤ _ := add_le_add (le_refl (d * centerScan p h y i s)) ha

end
end LegendreFloor.RedA.Cert

end PartCertLowReal

section PartCertLowInstance

namespace LegendreFloor.RedA.Cert

noncomputable section

theorem instance_lowSlice_le_scans (d : ℝ) {i s h y : ℕ} (hv : s+y < 280) :
    instanceData.lowSlice d i s h y ≤
      d * centerScan instanceData h y i s + riskScan instanceData h y i s :=
  lowSlice_le_scans rfl rfl rfl rfl_le_reserve rfl rfl instanceRules.radius d hv
where
  rfl_le_reserve : instanceData.R ≤ 395 := by decide

theorem centerScan_eq_alt (p : ProjectionData) (h y : ℕ) :
    centerScan p h y = alt (expShifts 9 loW 1 125
      (alt (maskVisible 280 y (expShifts 9 loW 1 125 (centerField p h y))))) := by
  unfold centerScan
  exact expShifts_neg 9 loW 1 125 _

end
end LegendreFloor.RedA.Cert

end PartCertLowInstance

section PartCertInitialPackCore

namespace LegendreFloor.RedA.Cert

open LegendreFloor.Pack

private def packInitialBlock (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => if n = 0 then 0 else f a % (2 ^ bits)
  | depth + 1, a, n =>
      if n ≤ 1 then
        if n = 0 then 0 else f a % (2 ^ bits)
      else
        let k := n / 2
        glue bits k (packInitialBlock f depth a k) (packInitialBlock f depth (a+k) (n-k))

private theorem holds_initialLeaf (f : ℕ → ℕ) (a n : ℕ) (hn : n ≤ 1) :
    Holds bits n (if n = 0 then 0 else f a % (2 ^ bits))
      (fun i => f (a+i) % (2 ^ bits)) := by
  have hword : f a % (2 ^ bits) < 2 ^ bits := Nat.mod_lt _ (Nat.two_pow_pos _)
  interval_cases n
  · simp [Holds]
  · simpa [Holds] using hword

private theorem holds_initialBlock (f : ℕ → ℕ) (depth a n : ℕ) (hn : n ≤ 2 ^ depth) :
    Holds bits n (packInitialBlock f depth a n) (fun i => f (a+i) % (2 ^ bits)) := by
  induction depth generalizing a n with
  | zero =>
      simpa only [packInitialBlock] using holds_initialLeaf f a n (by simpa using hn)
  | succ depth ih =>
      rw [packInitialBlock]
      split
      next hsmall => exact holds_initialLeaf f a n hsmall
      next =>
        let k := n / 2
        have hkn : k ≤ n := Nat.div_le_self _ _
        have hn' : n ≤ 2 ^ depth * 2 := by simpa only [pow_succ] using hn
        have hk : k ≤ 2 ^ depth := by dsimp [k]; omega
        have hl : n - k ≤ 2 ^ depth := by dsimp [k]; omega
        have hg := (ih a k hk).glue (ih (a+k) (n-k) hl)
        have hh := hg.congr (g := fun i => f (a+i) % (2 ^ bits)) (by
          intro i hi
          split
          · rfl
          · rw [show a + k + (i - k) = a + i by omega])
        simpa only [Nat.add_sub_of_le hkn] using hh

/-- Pack the cell values into 128-bit words using balanced concatenation. -/
def packInitial (f : ℕ → ℕ → ℕ) : ℕ :=
  packInitialBlock (fun p => f (p / pitch) (p % pitch)) 12 0 cells

theorem holds_packInitial (f : ℕ → ℕ → ℕ) :
    Holds bits cells (packInitial f) (fun p => f (p / pitch) (p % pitch) % (2 ^ bits)) := by
  simpa only [packInitial, zero_add] using
    holds_initialBlock (fun p => f (p / pitch) (p % pitch)) 12 0 cells (by decide)

theorem packInitial_digit_mod (f : ℕ → ℕ → ℕ) {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395) :
    planeDigit (packInitial f) i s = f i s % (2 ^ bits) := by
  have hdiv : slot i s / pitch = i := by
    unfold slot pitch
    omega
  have hmod : slot i s % pitch = s := by
    unfold slot pitch
    omega
  simpa only [planeDigit, hdiv, hmod] using (holds_packInitial f).digit_eq (slot_lt hi hs)

theorem packInitial_digit (f : ℕ → ℕ → ℕ) {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395)
    (h : f i s < 2 ^ bits) : planeDigit (packInitial f) i s = f i s := by
  rw [packInitial_digit_mod f hi hs]
  exact Nat.mod_eq_of_lt h

end LegendreFloor.RedA.Cert

end PartCertInitialPackCore

section PartCertInitial

namespace LegendreFloor.RedA.Cert

def initCenterWith (pos : Bool) (mid pin b c : ℕ) : ℕ :=
  if pos then
    bias + b + ceilDiv (unit*mid*pin) (2*RedGrid.T*nodeDen) -
      unit*mid/(2*RedGrid.T) - c*pin/nodeDen
  else
    bias + ceilDiv (unit*mid) (2*RedGrid.T) + ceilDiv (c*pin) nodeDen -
      b - unit*mid*pin/(2*RedGrid.T*nodeDen)

def initRiskWith (spread pin : ℕ) : ℕ :=
  bias + ceilDiv (unit * spread * ((pin-nodeDen)+(nodeDen-pin))) (2*RedGrid.T*nodeDen)

def initCenter (pos : Bool) (h y i s : ℕ) : ℕ :=
  let t := s+y
  initCenterWith pos (pilotHi (i+h) t + pilotLo (i+h) t) (uNat i s)
    (if pos then extraBHi i h t (s/140) else extraBLo i h t (s/140))
    (if pos then extraCLo i h t else extraCHi i h t)

def initRisk (h y i s : ℕ) : ℕ :=
  initRiskWith (pilotHi (i+h) (s+y) - pilotLo (i+h) (s+y)) (uNat i s)

noncomputable section

private theorem inst_extraModel : ExtraModel instanceData :=
  ⟨rfl,rfl,rfl,rfl,instance_reserve,rfl⟩

private theorem instance_pilot (i s : ℕ) :
    instanceData.pilot i s = (uNat i s : ℝ)/(nodeDen : ℝ)-1 := by
  change (if i ≤ 9 ∧ s ≤ 297 then u i s else 0) = u i s
  split
  · rfl
  · rename_i h
    exact (u_eq_zero h).symm

private theorem curve_den_pos : (0 : ℝ) < RedGrid.T := by norm_num [RedGrid.T]

private theorem unit_eq : unit = weightScale := rfl

private theorem cast_tsub_ge (a b : ℕ) : (a : ℝ)-b ≤ (a-b : ℕ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast h)

private theorem rounded_products (mid pin b c : ℕ) :
    (unit : ℝ)*mid*pin/(2*RedGrid.T*nodeDen) ≤ (ceilDiv (unit*mid*pin) (2*RedGrid.T*nodeDen) : ℝ) ∧
    ((unit*mid*pin/(2*RedGrid.T*nodeDen) : ℕ) : ℝ) ≤ (unit : ℝ)*mid*pin/(2*RedGrid.T*nodeDen) ∧
    (unit : ℝ)*mid/(2*RedGrid.T) ≤ (ceilDiv (unit*mid) (2*RedGrid.T) : ℝ) ∧
    ((unit*mid/(2*RedGrid.T) : ℕ) : ℝ) ≤ (unit : ℝ)*mid/(2*RedGrid.T) ∧
    (c : ℝ)*pin/nodeDen ≤ (ceilDiv (c*pin) nodeDen : ℝ) ∧
    ((b*pin/nodeDen : ℕ) : ℝ) ≤ (b : ℝ)*pin/nodeDen := by
  have hT : 0 < 2*RedGrid.T := by decide
  have hd : 0 < 2*RedGrid.T*nodeDen := by decide
  have hN : 0 < nodeDen := by decide
  exact ⟨by simpa only [Nat.cast_mul,Nat.cast_ofNat] using le_cast_ceilDiv (x := unit*mid*pin) hd,
    by simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_div_le (m := unit*mid*pin) (n := 2*RedGrid.T*nodeDen) (α := ℝ)),
    by simpa only [Nat.cast_mul,Nat.cast_ofNat] using le_cast_ceilDiv (x := unit*mid) hT,
    by simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_div_le (m := unit*mid) (n := 2*RedGrid.T) (α := ℝ)),
    by simpa only [Nat.cast_mul,Nat.cast_ofNat] using le_cast_ceilDiv (x := c*pin) hN,
    by simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_div_le (m := b*pin) (n := nodeDen) (α := ℝ))⟩

theorem initCenter_bound (pos : Bool) (h y i s : ℕ) (hi : i ≤ 9) (hs : s ≤ 395) :
    (bias : ℝ) + (unit : ℝ) *
      (if pos then centerField instanceData h y i s else -centerField instanceData h y i s) ≤
      (initCenter pos h y i s : ℝ) := by
  let t := s+y
  let pin := uNat i s
  let mid := pilotHi (i+h) t + pilotLo (i+h) t
  let bL := extraBLo i h t (s/140)
  let bH := extraBHi i h t (s/140)
  let cL := extraCLo i h t
  let cH := extraCHi i h t
  let B := extraB instanceData i h t (s/140)
  let C := extraC instanceData i h t
  have hctr : (unit : ℝ)*centerField instanceData h y i s =
      (unit : ℝ)*mid*pin/(2*RedGrid.T*nodeDen) - (unit : ℝ)*mid/(2*RedGrid.T) +
        (unit : ℝ)*B - (unit : ℝ)*C*(pin/nodeDen : ℝ) := by
    rw [centerField, ite_eq_left ⟨hi,hs⟩, extra_split instanceData rfl, instance_pilot]
    change (unit : ℝ) * (((pilotLo (i+h) t : ℝ)+(pilotHi (i+h) t : ℝ))/2/RedGrid.T *
      ((pin : ℝ)/nodeDen-1) + (B-C*((pin : ℝ)/nodeDen-1+1))) = _
    dsimp only [mid]
    push_cast
    field_simp [curve_den_pos.ne',nodeDen_pos.ne']
    ring
  have hB := inst_extraModel.extraB_bounds i h t (s/140)
  have hC := inst_extraModel.extraC_bounds i h t
  change (bL : ℝ)/(weightScale : ℝ) ≤ B ∧ B ≤ (bH : ℝ)/(weightScale : ℝ) at hB
  change (cL : ℝ)/(weightScale : ℝ) ≤ C ∧ C ≤ (cH : ℝ)/(weightScale : ℝ) at hC
  rw [← unit_eq,div_le_iff₀ unit_pos,le_div_iff₀ unit_pos] at hB hC
  rw [mul_comm B] at hB
  rw [mul_comm C] at hC
  have hPin : 0 ≤ (pin : ℝ)/nodeDen := by positivity
  have hCL := mul_le_mul_of_nonneg_right hC.1 hPin
  have hCH := mul_le_mul_of_nonneg_right hC.2 hPin
  rw [← mul_div_assoc (cL : ℝ)] at hCL
  rw [← mul_div_assoc (cH : ℝ)] at hCH
  cases pos
  · obtain ⟨_,hmul,hmid,_,hc,_⟩ := rounded_products mid pin cL cH
    simp only [Bool.false_eq_true,ite_false]
    rw [mul_neg, hctr]
    change _ ≤ ((bias + ceilDiv (unit*mid) (2*RedGrid.T) + ceilDiv (cH*pin) nodeDen -
      bL - unit*mid*pin/(2*RedGrid.T*nodeDen) : ℕ) : ℝ)
    apply le_trans _ (cast_tsub_ge _ _)
    have hs₀ := cast_tsub_ge (bias + ceilDiv (unit*mid) (2*RedGrid.T) + ceilDiv (cH*pin) nodeDen) bL
    push_cast only [Nat.cast_add] at hs₀
    linarith only [hB.1, hCH, hmul, hmid, hc, hs₀]
  · obtain ⟨hmul,_,_,hmid,_,hc⟩ := rounded_products mid pin cL cH
    simp only [ite_true]
    rw [hctr]
    change _ ≤ ((bias + bH + ceilDiv (unit*mid*pin) (2*RedGrid.T*nodeDen) -
      unit*mid/(2*RedGrid.T) - cL*pin/nodeDen : ℕ) : ℝ)
    apply le_trans _ (cast_tsub_ge _ _)
    have hs₀ := cast_tsub_ge (bias + bH + ceilDiv (unit*mid*pin) (2*RedGrid.T*nodeDen))
      (unit*mid/(2*RedGrid.T))
    push_cast only [Nat.cast_add] at hs₀
    linarith only [hB.2, hCL, hmul, hmid, hc, hs₀]

private theorem cast_abs_sub (a b : ℕ) :
    |(a : ℝ)-b| = (((a-b)+(b-a) : ℕ) : ℝ) := by
  rcases le_total a b with h | h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr h'), Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.mpr h'), Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

theorem initRisk_bound (h y i s : ℕ) (hi : i ≤ 9) (hs : s ≤ 395) :
    (bias : ℝ) + (unit : ℝ)*riskField instanceData h y i s ≤ (initRisk h y i s : ℝ) := by
  let spread := pilotHi (i+h) (s+y)-pilotLo (i+h) (s+y)
  let pin := uNat i s
  let delta := (pin-nodeDen)+(nodeDen-pin)
  have ha : |(pin : ℝ)/nodeDen-1| = (delta : ℝ)/nodeDen := by
    rw [div_sub_one nodeDen_pos.ne', abs_div, abs_of_pos nodeDen_pos, cast_abs_sub]
  rw [riskField, ite_eq_left ⟨hi,hs⟩, instance_pilot]
  change _ + (unit : ℝ)*((spread : ℝ)/2/RedGrid.T * |(pin : ℝ)/nodeDen-1|) ≤ _
  rw [ha]
  have he : (unit : ℝ)*((spread : ℝ)/2/RedGrid.T*((delta : ℝ)/nodeDen)) =
      ((unit*spread*delta : ℕ) : ℝ)/((2*RedGrid.T*nodeDen : ℕ) : ℝ) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    field_simp [curve_den_pos.ne',nodeDen_pos.ne']
  rw [he]
  refine (add_le_add_right (le_cast_ceilDiv (by decide : 0 < 2*RedGrid.T*nodeDen)) _).trans_eq ?_
  exact (Nat.cast_add bias (ceilDiv (unit*spread*delta) (2*RedGrid.T*nodeDen))).symm

end
end LegendreFloor.RedA.Cert

end PartCertInitial

section PartCertInitialRange

open Finset

namespace LegendreFloor.RedA.Cert

private theorem ceilDiv_le_of_le_mul {a b d : ℕ} (h : a ≤ b*d) : ceilDiv a d ≤ b := by
  have hdiv : a/d ≤ b := Nat.div_le_of_le_mul (by simpa only [mul_comm d b] using h)
  unfold ceilDiv
  split
  · simpa only [add_zero] using hdiv
  · rename_i hr
    have hlt : a/d < b := lt_of_le_of_ne hdiv (fun he => by
      have hd := Nat.div_add_mod a d
      rw [he, mul_comm d b] at hd
      omega)
    omega

private theorem sumNatIco_upper (a b M : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ Ico a b, f i ≤ M) :
    sumNatIco a b f ≤ (b-a)*M := by
  rw [sumNatIco_eq]
  exact (sum_le_sum hf).trans_eq (by simp [Nat.card_Ico])

private theorem log_fold_upper (i M : ℕ) (l : List ℕ)
    (h : ∀ k ∈ l, (2*weightScale)/logTermDen i k ≤ M) (a : ℕ) :
    l.foldl (fun s k => s + (2 * weightScale) / logTermDen i k) a ≤ a + l.length*M := by
  induction l generalizing a with
  | nil => simp
  | cons k l ih =>
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul]
    have hk := h k (List.mem_cons_self)
    calc
      _ ≤ (a + (2*weightScale)/logTermDen i k) + l.length*M :=
        ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
      _ ≤ (a+M) + l.length*M := Nat.add_le_add_right (Nat.add_le_add_left hk _) _
      _ = _ := by ac_rfl

private theorem wiHi_upper (v : ℕ) : wiHi 280 126 280 v ≤ 2^56 := by
  have hlog : logWeight v ≤ 18*(2*weightScale) := by
    unfold logWeight
    simpa only [List.length_range,zero_add] using
      log_fold_upper v (2*weightScale) (List.range 18) (fun _ _ => Nat.div_le_self _ _) 0
  unfold wiHi wiLo
  split
  ·
    have h1 : (if v+1 = 280 then 562809262827 else (0:ℕ)) ≤ 562809262827 := by split <;> omega
    have h2 : (if v+1 = 280 then 20 else (19:ℕ)) ≤ 20 := by split <;> omega
    have ht : 18*(2*weightScale) + 562809262827 + 20 ≤ 2^56 := by decide
    omega
  · exact Nat.zero_le _

private theorem rawHigh_two {w : ℕ → ℕ} (hw : ∀ v, w v ≤ 2^56) (v : ℕ) :
    highRaw w 2 v ≤ 280*(2^56*2^56) := by
  unfold highRaw
  refine (sumNatIco_upper _ _ _ _ fun a _ => Nat.mul_le_mul (hw a) (hw (v-a))).trans ?_
  gcongr
  exact (Nat.sub_le _ _).trans (min_le_left _ _)

private theorem rawHigh_three {w : ℕ → ℕ} (hw : ∀ v, w v ≤ 2^56) (v : ℕ) :
    highRaw w 3 v ≤ 280*(2^56*(280*(2^56*2^56))) := by
  unfold highRaw
  refine (sumNatIco_upper _ _ _ _ fun a _ => Nat.mul_le_mul (hw a) (rawHigh_two hw (v-a))).trans ?_
  gcongr
  exact (Nat.sub_le _ _).trans (min_le_left _ _)

private theorem highWHi_upper {f : ℕ} (hf : f < 4) (v : ℕ) : highWHi f v ≤ 2^96 := by
  interval_cases f
  · change (if v = 0 then weightScale else 0) ≤ 2^96
    split <;> decide
  · exact (wiHi_upper v).trans (by decide)
  · apply ceilDiv_le_of_le_mul
    exact (Nat.mul_le_mul_right weightScale (rawHigh_two wiHi_upper v)).trans (by decide)
  · apply ceilDiv_le_of_le_mul
    exact (Nat.mul_le_mul_right weightScale (rawHigh_three wiHi_upper v)).trans (by decide)

private theorem reserveNat_upper (j h t : ℕ) : reserveNat j h t ≤ 2^38 := by
  unfold reserveNat
  split
  · exact curveReserve_le_constant _ _
  · exact Nat.zero_le _

private theorem extraNumerator_upper (t M : ℕ) (F : ℕ → ℕ → ℕ)
    (hF : ∀ f < 4, ∀ v, F f v ≤ M) : extraNumerator t F ≤ 4*(396*M) := by
  unfold extraNumerator
  refine (sumNatIco_upper 0 4 (396*M) _ ?_).trans_eq (by simp)
  intro f hf
  refine (sumNatIco_upper _ _ M _ (fun v _ => hF f (mem_Ico.mp hf).2 v)).trans ?_
  gcongr
  exact (Nat.sub_le _ _).trans ((min_le_right _ _).trans (Nat.sub_le _ _))

private theorem extraBHi_upper (j h t b : ℕ) : extraBHi j h t b ≤ 2^115 := by
  apply ceilDiv_le_of_le_mul
  apply (extraNumerator_upper t (2^96*2^38*(2*nodeDen)) _ ?_).trans (by decide)
  intro f hf v
  exact Nat.mul_le_mul (Nat.mul_le_mul (highWHi_upper hf v) (reserveNat_upper _ _ _))
    (zBinNat_le _ _ _ _)

private theorem extraCHi_upper (j h t : ℕ) : extraCHi j h t ≤ 2^114 := by
  apply ceilDiv_le_of_le_mul
  apply (extraNumerator_upper t (2^96*2^38) _ ?_).trans (by decide)
  intro f hf v
  exact Nat.mul_le_mul (highWHi_upper hf v) (reserveNat_upper _ _ _)

theorem initCenter_lt_bits (pos : Bool) (h y i s : ℕ) : initCenter pos h y i s < 2^bits := by
  let mid := pilotHi (i+h) (s+y) + pilotLo (i+h) (s+y)
  let pin := uNat i s
  have hm : mid ≤ 2^74 := (Nat.add_le_add (pilotHi_le_constant _ _) ((pilotLo_le_pilotHi _ _).trans
    (pilotHi_le_constant _ _))).trans (by decide)
  have hp : pin ≤ 2*nodeDen := uNat_le _ _
  have hmid : ceilDiv (unit*mid) (2*RedGrid.T) ≤ 2^100 :=
    ceilDiv_le_of_le_mul ((Nat.mul_le_mul_left _ hm).trans (by decide))
  have hprod : ceilDiv (unit*mid*pin) (2*RedGrid.T*nodeDen) ≤ 2^100 :=
    ceilDiv_le_of_le_mul ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hp).trans (by decide))
  have hC : ceilDiv (extraCHi i h (s+y)*pin) nodeDen ≤ 2^115 :=
    ceilDiv_le_of_le_mul ((Nat.mul_le_mul (extraCHi_upper _ _ _) hp).trans (by decide))
  cases pos
  · change _ - _ - _ < _
    refine ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans_lt ?_
    exact (Nat.add_le_add (Nat.add_le_add_left hmid _) hC).trans_lt (by decide)
  · change _ - _ - _ < _
    refine ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans_lt ?_
    exact (Nat.add_le_add (Nat.add_le_add_left (extraBHi_upper _ _ _ _) _) hprod).trans_lt (by decide)

theorem initRisk_lt_bits (h y i s : ℕ) : initRisk h y i s < 2^bits := by
  let spread := pilotHi (i+h) (s+y)-pilotLo (i+h) (s+y)
  let pin := uNat i s
  have hm : spread ≤ 2^73 := (Nat.sub_le _ _).trans (pilotHi_le_constant _ _)
  have hp : pin-nodeDen + (nodeDen-pin) ≤ 3*nodeDen := by
    have h₁ := Nat.sub_le pin nodeDen
    have h₂ := Nat.sub_le nodeDen pin
    have h₃ : pin ≤ 2*nodeDen := uNat_le _ _
    omega
  have hprod : ceilDiv (unit*spread*(pin-nodeDen+(nodeDen-pin))) (2*RedGrid.T*nodeDen) ≤ 2^100 :=
    ceilDiv_le_of_le_mul ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hp).trans (by decide))
  exact (Nat.add_le_add_left hprod _).trans_lt (by decide)

end LegendreFloor.RedA.Cert

end PartCertInitialRange

section PartCertCurveCache



end PartCertCurveCache

section PartCertInitialPack

namespace LegendreFloor.RedA.Cert

private def startCenterCell (pos : Bool) (h y : ℕ)
    (B : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (i s : ℕ) : ℕ :=
  let t := s + y
  let mid := fastPilotHi (i+h) t + fastPilotLo (i+h) t
  let pin := uNat i s
  if t < 396 then
    initCenterWith pos mid pin (readExtraB pos (B i (s/140)) t) (readExtraC (!pos) (C i) t)
  else initCenterWith pos mid pin 0 0

/-- Initial center plane from the repeated extra terms supplied as packed words. -/
def startCenterWith (pos : Bool) (h y : ℕ) (B : ℕ → ℕ → ℕ) (C : ℕ → ℕ) : ℕ :=
  packInitial (startCenterCell pos h y B C)

def startCenter (pos : Bool) (h y : ℕ) : ℕ :=
  startCenterWith pos h y (fun i b => packedExtraB pos i h b)
    (fun i => packedExtraC (!pos) i h)

def startRisk (h y : ℕ) : ℕ :=
  packInitial fun i s => initRiskWith
    (fastPilotHi (i+h) (s+y) - fastPilotLo (i+h) (s+y)) (uNat i s)

private theorem startCenterCell_eq (pos : Bool) (h y : ℕ)
    (B : ℕ → ℕ → ℕ) (C : ℕ → ℕ) {i s : ℕ}
    (hB : B i (s/140) = packedExtraB pos i h (s/140))
    (hC : C i = packedExtraC (!pos) i h) :
    startCenterCell pos h y B C i s = initCenter pos h y i s := by
  unfold startCenterCell initCenter
  dsimp only
  rw [fastPilotHi_eq, fastPilotLo_eq]
  by_cases ht : s+y < 396
  · rw [ite_eq_left ht, hB, hC]
    cases pos
    · simp only [Bool.not_false, Bool.false_eq_true, ite_false,
        readExtraBLo_eq ht, readExtraCHi_eq ht]
    · simp only [Bool.not_true, ite_true, readExtraBHi_eq ht, readExtraCLo_eq ht]
  · rw [ite_eq_right ht]
    have ht' : 396 ≤ s+y := Nat.le_of_not_gt ht
    cases pos
    · simp only [Bool.false_eq_true, ite_false, extraBLo_eq_zero ht', extraCHi_eq_zero ht']
    · simp only [ite_true, extraBHi_eq_zero ht', extraCLo_eq_zero ht']

theorem startCenterWith_digit_mod (pos : Bool) (h y : ℕ)
    (B : ℕ → ℕ → ℕ) (C : ℕ → ℕ) {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395)
    (hB : B i (s/140) = packedExtraB pos i h (s/140))
    (hC : C i = packedExtraC (!pos) i h) :
    planeDigit (startCenterWith pos h y B C) i s = initCenter pos h y i s % (2 ^ bits) := by
  rw [startCenterWith, packInitial_digit_mod _ hi hs, startCenterCell_eq pos h y B C hB hC]

theorem startCenter_digit_mod (pos : Bool) (h y : ℕ) {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395) :
    planeDigit (startCenter pos h y) i s = initCenter pos h y i s % (2 ^ bits) :=
  startCenterWith_digit_mod pos h y _ _ hi hs rfl rfl

theorem startRisk_digit_mod (h y : ℕ) {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395) :
    planeDigit (startRisk h y) i s = initRisk h y i s % (2 ^ bits) := by
  rw [startRisk, packInitial_digit_mod _ hi hs, initRisk]
  simp only [fastPilotHi_eq, fastPilotLo_eq]

theorem startCenterWith_digit (pos : Bool) (h y : ℕ)
    (B : ℕ → ℕ → ℕ) (C : ℕ → ℕ) {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395)
    (hB : B i (s/140) = packedExtraB pos i h (s/140))
    (hC : C i = packedExtraC (!pos) i h) :
    planeDigit (startCenterWith pos h y B C) i s = initCenter pos h y i s := by
  rw [startCenterWith_digit_mod pos h y B C hi hs hB hC, Nat.mod_eq_of_lt (initCenter_lt_bits _ _ _ _ _)]

theorem startCenter_digit (pos : Bool) (h y : ℕ) {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395) :
    planeDigit (startCenter pos h y) i s = initCenter pos h y i s :=
  startCenterWith_digit pos h y _ _ hi hs rfl rfl

theorem startRisk_digit (h y : ℕ) {i s : ℕ} (hi : i ≤ 9) (hs : s ≤ 395) :
    planeDigit (startRisk h y) i s = initRisk h y i s := by
  rw [startRisk_digit_mod h y hi hs, Nat.mod_eq_of_lt (initRisk_lt_bits _ _ _ _)]

theorem startCenterWith_covers (pos : Bool) (h y : ℕ)
    (B : ℕ → ℕ → ℕ) (C : ℕ → ℕ)
    (hB : ∀ i ≤ 9, ∀ b ≤ 2, B i b = packedExtraB pos i h b)
    (hC : ∀ i ≤ 9, C i = packedExtraC (!pos) i h) :
    Covers (startCenterWith pos h y B C)
      (fun i s => if pos then centerField instanceData h y i s else -centerField instanceData h y i s) := by
  intro i s hi hs
  rw [startCenterWith_digit pos h y B C hi hs (hB i hi _ (by omega)) (hC i hi)]
  exact initCenter_bound pos h y i s hi hs

theorem startCenter_covers (pos : Bool) (h y : ℕ) :
    Covers (startCenter pos h y)
      (fun i s => if pos then centerField instanceData h y i s else -centerField instanceData h y i s) :=
  startCenterWith_covers pos h y _ _ (fun _ _ _ _ => rfl) (fun _ _ => rfl)

theorem startRisk_covers (h y : ℕ) : Covers (startRisk h y) (riskField instanceData h y) := by
  intro i s hi hs
  rw [startRisk_digit h y hi hs]
  exact initRisk_bound h y i s hi hs

end LegendreFloor.RedA.Cert

end PartCertInitialPack
