import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.UpperHeight
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.FinalGeometry
namespace KcShift95
open Filter
noncomputable section

lemma eventually_logsmall (A r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, Real.log y^A ≤ c*y^r := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop A hr).bound hc,eventually_ge_atTop (1:ℝ)] with y h hy
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hy) _),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _)] using h

lemma eventually_residual (q r : ℝ) (hr : r < 1) :
    ∀ᶠ H : ℕ in atTop, (H:ℝ)^r ≤ (H:ℝ)*Real.log (H:ℝ)^(-q) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_logsmall q (1-r) 1 (by linarith) one_pos),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))] with H hp hH
  have hH0 : (0:ℝ) < H := (Real.exp_pos 1).trans_le hH
  have hL : 0 < Real.log (H:ℝ) := by linarith [(Real.le_log_iff_exp_le hH0).mpr hH]
  rw [Real.rpow_neg hL.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
  calc
    _ ≤ (H:ℝ)^r*(H:ℝ)^(1-r) := mul_le_mul_of_nonneg_left (by simpa using hp) (by positivity)
    _ = _ := by rw [← Real.rpow_add hH0,show r+(1-r)=1 by ring,Real.rpow_one]

lemma short_lower {x l L γ : ℝ} (hx : 0 ≤ x) (hl : 0 < l) (hL : 0 < L)
    (h : Real.sqrt (x*l) ≤ l*L^(γ+1/2)) :
    x*L^(-(2*γ+1)) ≤ l := by
  have hs : x*l ≤ (l*L^(γ+1/2))^2 := by
    rw [← Real.sq_sqrt (mul_nonneg hx hl.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h _
  rw [mul_pow,pow_two (L^(γ+1/2)),← Real.rpow_add hL,show γ+1/2+(γ+1/2)=2*γ+1 by ring] at hs
  have hxl : x ≤ l*L^(2*γ+1) := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [show x*l ≤ (l*L^(2*γ+1))*l from hs.trans_eq (by ring)]
  rw [Real.rpow_neg hL.le,← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hL _)]
  exact hxl

def farCut (x L g : ℝ) : ℝ := (⌊x*L^(-g)⌋₊:ℝ)+1/2
def midCut (x : ℝ) : ℝ := (⌊x/2⌋₊:ℝ)+1/2

lemma midCut_bounds {x : ℝ} (hx : 2 ≤ x) :
    x/4 ≤ midCut x ∧ midCut x ≤ 3*x/4 := by
  have h := Nat.sub_one_lt_floor (x/2)
  have h' := Nat.floor_le (show 0 ≤ x/2 by linarith)
  unfold midCut
  constructor <;> linarith

theorem cutoff_eventually (g d : ℝ) (hg : 0 < g) (hd : 0 < d) (hdg : d ≤ g) (N : ℤ) :
    ∀ᶠ x : ℝ in atTop,
      let H := analyticH x
      let L := Real.log (H:ℝ)
      let b := farCut x L g
      (H:ℝ)^((3:ℝ)/4) ≤ x*L^(-d) ∧ x*L^(-d) ≤ 3*x/4 ∧
      4*(H:ℝ)^((3:ℝ)/4) ≤ b ∧ (N.natAbs:ℝ) ≤ (H:ℝ)^((3:ℝ)/4) ∧
      b ≤ x/8 ∧ b+(N.natAbs:ℝ) ≤ 3*(x*L^(-g)) ∧
      x*L^(-g-1) ≤ b/4 := by
  have hreal : Tendsto (fun x : ℝ => (analyticH x:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp analyticH_tendsto
  have hlog := Real.tendsto_log_atTop.comp hreal
  filter_upwards [eventually_ge_atTop (4:ℝ),
    hreal.eventually (eventually_logsmall g (1/4) (1/32) (by norm_num) (by norm_num)),
    hlog.eventually_ge_atTop (8:ℝ),
    ((tendsto_rpow_atTop hg).comp hlog).eventually_ge_atTop (16:ℝ),
    ((tendsto_rpow_atTop hd).comp hlog).eventually_ge_atTop (2:ℝ),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp hreal).eventually_ge_atTop (N.natAbs:ℝ)]
    with x hx hsmall hL hg16 hd2 hN
  dsimp only [Function.comp_apply] at hsmall hL hg16 hd2 hN
  obtain ⟨_,hxH,hHx⟩ := analyticH_bounds (by linarith : 2 ≤ x)
  let H := (analyticH x:ℝ)
  let L := Real.log H
  let η := x*L^(-g)
  have hH1 : 1 ≤ H := by unfold H; linarith
  have hH0 : 0 < H := by linarith
  have hL0 : 0 < L := by unfold L; linarith
  have hL1 : 1 ≤ L := by unfold L; linarith
  have hx0 : 0 ≤ x := by linarith
  have hη : 8*H^((3:ℝ)/4) ≤ η := by
    unfold η
    rw [Real.rpow_neg hL0.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
    have hm := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 8*H^((3:ℝ)/4) by positivity)
    calc _ ≤ (8*H^((3:ℝ)/4))*(1/32*H^((1:ℝ)/4)) := hm
         _ = H/4 := by rw [show 8*H^((3:ℝ)/4)*(1/32*H^((1:ℝ)/4)) =
             (8/32)*(H^((3:ℝ)/4)*H^((1:ℝ)/4)) by ring,
             ← Real.rpow_add hH0,show (3:ℝ)/4+1/4=1 by norm_num,Real.rpow_one]; ring
         _ ≤ x := by unfold H; linarith
  have hη1 : 1 ≤ η := by
    have hh := Real.one_le_rpow hH1 (by norm_num : (0:ℝ)≤3/4)
    linarith
  have small_inv {a c : ℝ} (hc : 0 < c) (h : c ≤ L^a) : L^(-a) ≤ 1/c := by
    rw [Real.rpow_neg hL0.le,← one_div]
    exact one_div_le_one_div_of_le hc h
  have hηup : η ≤ x/16 := by
    simpa [η,div_eq_mul_inv] using mul_le_mul_of_nonneg_left (small_inv (by norm_num : (0:ℝ)<16) hg16) hx0
  have hb1 := Nat.sub_one_lt_floor η
  have hb2 := Nat.floor_le (show 0 ≤ η by linarith)
  have hlarger := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL1 (show -g ≤ -d by linarith)) hx0
  have hsm := mul_le_mul_of_nonneg_left (small_inv (by norm_num : (0:ℝ)<2) hd2) hx0
  have hb0 : η/2 ≤ farCut x L g := by unfold farCut; change η/2 ≤ (⌊η⌋₊:ℝ)+1/2; linarith
  have hη2 : farCut x L g ≤ 2*η := by unfold farCut; change (⌊η⌋₊:ℝ)+1/2 ≤ 2*η; linarith
  have hp : x*L^(-g-1) ≤ η/8 := by
    rw [show -g-1 = -g+(-1) by ring,Real.rpow_add hL0,Real.rpow_neg_one,← mul_assoc]
    change η*L⁻¹ ≤ η/8
    have hh : L⁻¹ ≤ (8:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) (show 8 ≤ L from hL)
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hh (show 0 ≤ η by linarith)
  change H^((3:ℝ)/4) ≤ x*L^(-d) ∧ x*L^(-d) ≤ 3*x/4 ∧
    4*H^((3:ℝ)/4) ≤ farCut x L g ∧ _ ∧ _ ∧ _ ∧ _
  exact ⟨by linarith [Real.rpow_nonneg hH0.le ((3:ℝ)/4)], by linarith,
    by linarith,hN,by linarith,by linarith,by linarith⟩
end
end KcShift95
