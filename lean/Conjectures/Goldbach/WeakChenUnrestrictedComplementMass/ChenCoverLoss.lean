import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBinsScale
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCoverEdge

/-!
# Total loss from truncating and summing the boxes

SPDX-License-Identifier: Apache-2.0
Both losses are bounded by N / (50000 * (log N)^2) separately.
These deliberately loose bounds only require eventual control.
-/
noncomputable section
namespace ChenMass.Bins
open Finset
open scoped Classical
variable {k N : ℕ}

private theorem cast_quot {K : ℕ} (h : 0 < (K:ℝ)) (n : ℕ) :
    ((n/K:ℕ):ℝ) ≤ (n:ℝ)/K :=
  (le_div_iff₀ h).mpr (by exact_mod_cast Nat.div_mul_le_self n K)

theorem edge_loss (h : Good k N) :
    (((switched N).filter (fun v => ¬ Middle N (denom k) v)).card:ℝ) ≤
      (1/50000)*(N:ℝ)/(Real.log N)^2 := by
  have hr := h.rpos
  have hl := h.logpos
  have hk : 0 < denom k := by exact_mod_cast h.dpos
  have hc := (Nat.cast_le (α := ℝ)).mpr (edge_count N (denom k) hk)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hc
  have he := cast_quot h.dpos (8*N)
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  calc
    _ ≤ ((N:ℝ)/denom k + 8*N/(denom k:ℝ))*2 :=
      hc.trans (mul_le_mul_of_nonneg_right (add_le_add (cast_quot h.dpos N) he) (by norm_num))
    _ = 18*N/(denom k:ℝ) := by ring
    _ ≤ 18*N/(R k)^3 := div_le_div_of_nonneg_left (by positivity) (by positivity) h.den_ge
    _ ≤ (1/50000)*(N:ℝ)/(R k)^2 := by
      rw [pow_succ,← div_div,div_right_comm]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hr).mpr (by
        nlinarith [h.rbig,Nat.cast_nonneg (α := ℝ) N])) (sq_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hl.le h.log_le _)

theorem box_loss (h : Good k N) {m : ℕ} (hm : m ≤ 512*(k+1)^12) :
    (m:ℝ) * (height k/(R k)^20) ≤ (1/50000)*(N:ℝ)/(Real.log N)^2 := by
  have hr := h.rpos
  have hl := h.logpos
  have hc : (m:ℝ) ≤ 512*((k:ℝ)+1)^12 := by exact_mod_cast hm
  have hb : (1024:ℝ)*4^12 ≤ (1/50000)*(R k)^6 := by
    linarith [pow_le_pow_left₀ (by norm_num) h.rbig 6]
  calc
    _ ≤ (512*(4*R k)^12)*(2*(N:ℝ)/(R k)^20) := by
      exact mul_le_mul (hc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h.k_le _) (by norm_num)))
        (div_le_div_of_nonneg_right h.height_le (by positivity))
        (by unfold height; positivity) (by positivity)
    _ = ((1024:ℝ)*4^12)*(N:ℝ)/(R k)^8 := by field_simp; ring
    _ ≤ ((1/50000)*(R k)^6)*(N:ℝ)/(R k)^8 := by gcongr
    _ = (1/50000)*(N:ℝ)/(R k)^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hl.le h.log_le _)

end ChenMass.Bins
end
