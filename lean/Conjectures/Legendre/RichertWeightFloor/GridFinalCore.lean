import Mathlib
import Conjectures.Legendre.RichertWeightFloor.ProfileCenterNumber

section GridFinalCorePart

open Finset Filter

namespace LegendreFloor.Sieve

def gridScale : ℕ := 2^48

def gridRatNum (i : ℕ) : ℕ := 12*i*(i+1)+1

def gridRatDen (i : ℕ) : ℕ := 6*i*(i+1)*(2*i+1)

def gridCost (K i : ℕ) : ℕ :=
  gridScale * (K*gridRatNum i - 2*gridRatDen i) / (K*gridRatDen i) + 1

def gridFold (K S : ℕ) (U : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let i := K/8 + j
    gridFold K S U j + (8*S + U i)*gridCost K i

def gridTotal (K S : ℕ) (U : ℕ → ℕ) : ℕ := gridFold K S U (K/2-K/8)

def gridCheck (K S : ℕ) (U : ℕ → ℕ) (l : ℕ) : Bool :=
  decide (3*56145948356*(l*gridScale + gridTotal K S U) + 4*100000000000*S*gridScale <
          3*56145948356*8*S*gridScale)

end LegendreFloor.Sieve

end GridFinalCorePart

section GridFinalCheckPart

open Finset Filter

namespace LegendreFloor.Sieve
noncomputable section

theorem gridScale_pos : 0 < gridScale := by unfold gridScale; positivity

theorem grid_check_gap {K S l : ℕ} {U : ℕ → ℕ}
    (hS : 0 < S) (hc : gridCheck K S U l = true) :
    4/3 < center * (8 - (l:ℝ)/S) -
      center * ((gridTotal K S U:ℝ) / ((S:ℝ) * gridScale)) := by
  have hSr : 0 < (S:ℝ) := by exact_mod_cast hS
  have hT : 0 < (gridScale:ℝ) := by exact_mod_cast gridScale_pos
  have h : (3:ℝ)*56145948356*((l:ℝ)*gridScale + gridTotal K S U) +
      4*100000000000*S*gridScale < 3*56145948356*8*S*gridScale := by
    unfold gridCheck at hc
    exact_mod_cast of_decide_eq_true hc
  let d := 8 - (l:ℝ)/S - (gridTotal K S U:ℝ) / ((S:ℝ)*gridScale)
  have hp : (4:ℝ)/3 < (56145948356 / 100000000000)*d := by
    unfold d
    field_simp
    linarith only [h]
  have hd : 0 ≤ d := by linarith only [hp]
  exact hp.trans_le ((mul_le_mul_of_nonneg_right center_lower hd).trans_eq (by unfold d; ring))

theorem grid_cost_mul {K S i : ℕ} (hS : 0 < S) (U : ℕ → ℕ) :
    center * (1/(1/8) + (U i:ℝ)/S) * ((gridCost K i:ℝ) / gridScale) =
    center * (((8*S + U i)*gridCost K i:ℕ):ℝ) / ((S:ℝ)*gridScale) := by
  have hSr : 0 < (S:ℝ) := by exact_mod_cast hS
  have hT : 0 < (gridScale:ℝ) := by exact_mod_cast gridScale_pos
  push_cast
  field_simp

theorem grid_initial {K : ℕ} (hK : 0 < K) (h8 : 8 ∣ K) :
    ((K/8:ℕ):ℝ)/K = 1/8 := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  rw [div_eq_div_iff hk.ne' (by norm_num), one_mul]
  exact_mod_cast Nat.div_mul_cancel h8

theorem grid_terminal {K : ℕ} (hK : 0 < K) (h8 : 8 ∣ K) :
    ((K/2:ℕ):ℝ)/K = 1/2 := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  rw [div_eq_div_iff hk.ne' (by norm_num),one_mul]
  exact_mod_cast Nat.div_mul_cancel (dvd_trans (by norm_num : 2 ∣ 8) h8)

theorem grid_segment {K i : ℕ} (hK : 0 < K) (h8 : 8 ∣ K)
    (hi : i ∈ Ico (K/8) (K/2)) :
    0 < i ∧ 1/8 ≤ (i:ℝ)/K ∧ (i:ℝ)/K < ((i:ℝ)+1)/K ∧ ((i:ℝ)+1)/K ≤ 1/2 := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  have h₁ := grid_initial hK h8
  have h₂ := grid_terminal hK h8
  have h₃ : 1/8 ≤ (i:ℝ)/K := by
    rw [← h₁]
    gcongr
  have h₄ : 0 < (i:ℝ) / K := by linarith
  have h₅ : 0 < (i:ℝ) := (div_pos_iff_of_pos_right hk).mp h₄
  refine ⟨by exact_mod_cast h₅,h₃,div_lt_div_of_pos_right (by linarith) hk,?_⟩
  rw [← h₂]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hb) hk.le

end
end LegendreFloor.Sieve

end GridFinalCheckPart

section GridFinalLogPart

open Set

namespace LegendreFloor.Sieve

noncomputable section

private theorem log_symmetric_upper {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1+x)/(1-x)) ≤ 2*x + 2*x^3/(3*(1-x^2)) := by
  let F (y : ℝ) : ℝ := y^3/(3*(1-y^2)) - ((1/2 : ℝ)*Real.log ((1+y)/(1-y)) - y)
  let G (y : ℝ) : ℝ := 2*y^4/(3*(1-y^2)^2)
  have hder (y : ℝ) (hy : y ∈ Set.Icc 0 x) : HasDerivAt F (G y) y := by
    have hy1 : y < 1 := hy.2.trans_lt hx1
    have hy0 : -1 < y := by linarith [hy.1]
    have hdl : 0 < 1-y := by linarith
    have hdr : 0 < 1+y := by linarith
    have hd : 1 - y^2 ≠ 0 := (show 0 < 1-y^2 by nlinarith [mul_pos hdl hdr]).ne'
    have hlog : HasDerivAt
        (fun y : ℝ => (1/2 : ℝ)*Real.log ((1+y)/(1-y)) - y) (y^2/(1-y^2)) y := by
      simpa using Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range 1 hy0 hy1
    have hp := (hasDerivAt_pow 3 y).div (((hasDerivAt_pow 2 y).const_sub 1).const_mul 3)
      (mul_ne_zero (by norm_num) hd)
    refine (hp.sub hlog).congr_deriv ?_
    dsimp [G]
    field_simp
    ring
  have hmono : MonotoneOn F (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hder y (interior_subset hy)).hasDerivWithinAt) (fun y _ => by dsimp [G]; positivity)
  have hb := hmono ⟨le_rfl,hx0⟩ ⟨hx0,le_rfl⟩ hx0
  have hh : F 0 = 0 := by norm_num [F]
  rw [hh] at hb
  change 0 ≤ x^3/(3*(1-x^2)) - ((1/2 : ℝ)*Real.log ((1+x)/(1-x)) - x) at hb
  rw [mul_div_assoc]
  linarith

theorem grid_ratio_upper {i : ℕ} (hi : 0 < i) :
    Real.log (((i:ℝ)+1)/(i:ℝ)) ≤ (gridRatNum i : ℝ)/(gridRatDen i : ℝ) := by
  have hiR : (0:ℝ) < (i:ℝ) := by exact_mod_cast hi
  let x : ℝ := 1/(2*(i:ℝ)+1)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := by
    dsimp [x]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have harg : (1+x)/(1-x) = ((i:ℝ)+1)/(i:ℝ) := by
    dsimp [x]
    field_simp; ring
  have hxs : 1-x^2 = (4*(i:ℝ)*((i:ℝ)+1))/(2*(i:ℝ)+1)^2 := by
    dsimp [x]
    field_simp
    ring
  have hrhs : 2*x + 2*x^3/(3*(1-x^2)) = (gridRatNum i : ℝ)/(gridRatDen i : ℝ) := by
    rw [hxs]
    dsimp [x, gridRatNum, gridRatDen]
    push_cast
    field_simp; ring
  rw [← harg, ← hrhs]
  exact log_symmetric_upper hx0 hx1

theorem grid_cost_bound {K i : ℕ} (hK : 0 < K) (hi : 0 < i) :
    Real.log (((i:ℝ)+1)/K) - Real.log ((i:ℝ)/K) -
        2*(((i:ℝ)+1)/K-(i:ℝ)/K) ≤ (gridCost K i:ℝ)/gridScale := by
  have hkR : (0:ℝ) < (K:ℝ) := by exact_mod_cast hK
  have hiR : (0:ℝ) < (i:ℝ) := by exact_mod_cast hi
  have hd : 0 < gridRatDen i := by unfold gridRatDen; positivity
  have hdR : (0:ℝ) < (gridRatDen i:ℝ) := by exact_mod_cast hd
  have hS : 0 < gridScale := by unfold gridScale; positivity
  have hSR : (0:ℝ) < (gridScale:ℝ) := by exact_mod_cast hS
  have hcut : (K:ℝ)*(gridRatNum i:ℝ) - 2*(gridRatDen i:ℝ) ≤
      ((K * gridRatNum i - 2*gridRatDen i : ℕ):ℝ) := by
    by_cases h : 2*gridRatDen i ≤ K*gridRatNum i
    · rw [Nat.cast_sub h]
      push_cast
      exact le_rfl
    · have hh : 0 ≤ ((K * gridRatNum i - 2*gridRatDen i : ℕ):ℝ) := by positivity
      have hreal : (K:ℝ)*(gridRatNum i:ℝ) ≤ 2*(gridRatDen i:ℝ) :=
        by exact_mod_cast (le_of_not_ge h)
      linarith
  have hrnd : gridScale * (K*gridRatNum i - 2*gridRatDen i) < gridCost K i * (K*gridRatDen i) :=
    (Nat.div_lt_iff_lt_mul (mul_pos hK hd)).mp (by unfold gridCost; omega)
  have hrndR : (gridScale:ℝ) * ((K * gridRatNum i - 2*gridRatDen i : ℕ):ℝ) ≤
      (gridCost K i:ℝ) * ((K:ℝ)*(gridRatDen i:ℝ)) := by exact_mod_cast hrnd.le
  calc
    _ = Real.log (((i:ℝ)+1)/(i:ℝ)) - 2/(K:ℝ) := by
      rw [Real.log_div (by positivity) hkR.ne', Real.log_div hiR.ne' hkR.ne',
        Real.log_div (by positivity) hiR.ne']
      ring
    _ ≤ (gridRatNum i:ℝ)/(gridRatDen i:ℝ) - 2/(K:ℝ) :=
      sub_le_sub_right (grid_ratio_upper hi) _
    _ = ((K:ℝ)*(gridRatNum i:ℝ)-2*(gridRatDen i:ℝ))/((K:ℝ)*(gridRatDen i:ℝ)) := by
      field_simp
    _ ≤ ((K * gridRatNum i - 2*gridRatDen i : ℕ):ℝ)/((K:ℝ)*(gridRatDen i:ℝ)) :=
      div_le_div_of_nonneg_right hcut (mul_nonneg hkR.le hdR.le)
    _ ≤ _ := by
      apply (div_le_div_iff₀ (mul_pos hkR hdR) hSR).mpr
      linarith only [hrndR]

end

end LegendreFloor.Sieve

end GridFinalLogPart
