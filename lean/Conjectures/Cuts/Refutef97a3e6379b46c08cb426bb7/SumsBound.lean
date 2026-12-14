import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

namespace PreGcd
open Finset

theorem sums_bound {X W : ℕ} {C D : ℝ} (hX : 2 ≤ X) (hW : Suitable W)
    (hC : 0 < C) (hD : 0 < D)
    (hg :
      (∀ d ∈ unitsTo W X.sqrt, ((low X W d).card:ℝ) ≤
        C * ((X:ℝ)/W) * ((X:ℝ)/d)^2 * loss d / Real.log X ^ 4) ∧
      (∀ v ∈ unitsTo W X.sqrt, ∀ u ∈ unitsTo W (v-1), ((high X W u v).card:ℝ) ≤
        C * ((X:ℝ)/W) * ((X:ℝ)/v) * loss (u*v*(v-u)) / density W / Real.log X ^ 4))
    (hm :
      (∑ d ∈ unitsTo W X.sqrt, loss d / d) ≤
        D * Real.sqrt (density W) * Real.log X ∧
      (∑ v ∈ unitsTo W X.sqrt, ∑ u ∈ unitsTo W (v-1),
        loss (u*v*(v-u)) / (v:ℝ)^2) ≤
        D * density W * Real.sqrt (density W) * Real.log X) :
    (∑ d ∈ unitsTo W X.sqrt, (d:ℝ) * (low X W d).card) +
      2 * (∑ v ∈ unitsTo W X.sqrt, ∑ u ∈ unitsTo W (v-1),
        ((X:ℝ)/v) * (high X W u v).card) ≤
      3*C*D*Real.sqrt (density W) * (X:ℝ)^3 / W / Real.log X ^ 3 := by
  have hw : 0 < (W:ℝ) := by exact_mod_cast hW.1
  have hδ : 0 < density W :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hW.1) hw
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  let F := C * (X:ℝ)^3 / W / Real.log X ^ 4
  let H := C * D * Real.sqrt (density W) * (X:ℝ)^3 / W / Real.log X ^ 3
  have hF : 0 ≤ F := by unfold F; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hlo : (∑ d ∈ unitsTo W X.sqrt, (d:ℝ) * (low X W d).card) ≤ H := by
    calc
      _ ≤ F * ∑ d ∈ unitsTo W X.sqrt, loss d / d := by
        rw [mul_sum]
        refine sum_le_sum fun d hd => ?_
        have hd' : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
        refine (mul_le_mul_of_nonneg_left (hg.1 d hd) hd'.le).trans_eq ?_
        unfold F
        field_simp
      _ ≤ F * (D * Real.sqrt (density W) * Real.log X) :=
        mul_le_mul_of_nonneg_left hm.1 hF
      _ = H := by unfold F H; field_simp
  have hhi : (∑ v ∈ unitsTo W X.sqrt, ∑ u ∈ unitsTo W (v-1),
        ((X:ℝ)/v) * (high X W u v).card) ≤ H := by
    calc
      _ ≤ F / density W * ∑ v ∈ unitsTo W X.sqrt, ∑ u ∈ unitsTo W (v-1),
          loss (u*v*(v-u)) / (v:ℝ)^2 := by
        rw [mul_sum]
        refine sum_le_sum fun v hv => ?_
        rw [mul_sum]
        refine sum_le_sum fun u hu => ?_
        refine (mul_le_mul_of_nonneg_left (hg.2 v hv u hu) (by positivity)).trans_eq ?_
        unfold F
        ring
      _ ≤ F / density W * (D * density W * Real.sqrt (density W) * Real.log X) :=
        mul_le_mul_of_nonneg_left hm.2 (div_nonneg hF hδ.le)
      _ = H := by unfold F H; field_simp
  calc
    _ ≤ H + 2 * H := add_le_add hlo (mul_le_mul_of_nonneg_left hhi (by norm_num))
    _ = (1 + 2) * H := by ring
    _ ≤ 3 * H := mul_le_mul_of_nonneg_right (by norm_num) hH
    _ = _ := by unfold H; ring

end PreGcd
