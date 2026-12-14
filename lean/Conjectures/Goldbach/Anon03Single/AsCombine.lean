import Conjectures.Goldbach.Anon03Single.AsInnerSplit
import Conjectures.Goldbach.Anon03Single.AsInnerTrim
import Conjectures.Goldbach.Anon03Single.AsInnerLift

open Finset Filter ChowlaPoolTypeI
open scoped Classical
namespace ASingle.TI

/-- Even the full powerset of pool indices has size at most log H. -/
private lemma count_patterns {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) {H : ℕ}
    (hL : 1 ≤ Real.log H) (k : ℕ) :
    (((range (poolB ε H)).powersetCard (3*k)).card : ℝ) ≤ Real.log H := by
  have hs : (range (poolB ε H)).powersetCard (3*k) ⊆ (range (poolB ε H)).powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have hc := card_le_card hs
  rw [card_powerset, card_range] at hc
  have hlog := Real.log_nonneg hL
  have htwo := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hp : 0 ≤ (1/2 - ε/4 : ℝ) := by linarith
  have hfloor : (poolB ε H : ℝ) ≤ (1/2 - ε/4) * Real.log (Real.log H) / Real.log 2 :=
    Nat.floor_le (by positivity)
  calc
    _ ≤ (2:ℝ) ^ poolB ε H := by exact_mod_cast hc
    _ ≤ Real.log H := by
      apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le hL)).mp
      rw [Real.log_pow]
      exact ((le_div_iff₀ htwo).mp hfloor).trans (mul_le_of_le_one_left hlog (by linarith))

private lemma combine_budget {L X A : ℝ} (hL : 5 ≤ L) (hX : 0 ≤ X) :
    3 * (X / L^(A+10)) + L * (X / L^(A+10) + X / L^(A+10)) ≤ X / L^A := by
  have hp : 0 < L := by linarith
  have hu : 3 + 2*L ≤ L^(10:ℝ) := by
    calc
      _ ≤ L^(2:ℕ) := by nlinarith
      _ = L^(2:ℝ) := (Real.rpow_two _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc
    _ = (3 + 2*L) * (X / L^(A+10)) := by ring
    _ ≤ L^(10:ℝ) * (X / L^(A+10)) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = X / L^A := by rw [Real.rpow_add hp]; field_simp

theorem combine (one : TypeOne) (two : TypeTwo) : ASingle.Core := by
  refine inner_lift ?_
  intro ε B A he he1 hB hA
  have hA' : 0 < A + 10 := by linarith
  obtain ⟨k, hk, htwo⟩ := two he he1 hB hA'
  have hone := one he he1 hB hA' k hk
  refine ⟨k, hk, ?_⟩
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  unfold Test at hone htwo
  filter_upwards [hone, htwo, inner_trim he he1 hB hA', ht.eventually_ge_atTop 5]
    with H hfirst hsecond htr hL
  intro X h hv F σ hF hcop
  obtain ⟨hX, hle, hW, herror⟩ := htr X h hv
  have hmain := herror k F hF.bd
  have h1 := hfirst X h hv F σ hF hcop
  have h2 := hsecond X h hv F σ hF hcop
  let U := (X:ℝ) / (Real.log H)^(A+10)
  have hl : 1 ≤ Real.log (H:ℝ) := le_trans (by norm_num) hL
  have hp : 0 < Real.log (H:ℝ) := zero_lt_one.trans_le hl
  have hu : 0 ≤ U := by unfold U; positivity
  have hsmall : |trimmed ε H k X h (Zed ε H) (Cut ε H) (Wall X) F| ≤ Real.log H * (U+U) := by
    rw [inner_split hk hX hv.1 hle hW F]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ((range (poolB ε H)).powersetCard (3*k)).card • (U+U) := by
        refine sum_le_card_nsmul _ _ _ fun J hJ => ?_
        have hsup : J.sup id ≤ poolB ε H := Finset.sup_le fun j hj =>
          (mem_range.mp ((mem_powersetCard.mp hJ).1 hj)).le
        have hs : skipSet J ⊆ range (poolB ε H) := fun i hi =>
          mem_range.mpr ((mem_range.mp (mem_sdiff.mp hi).1).trans_le hsup)
        have hd : Disjoint J (skipSet J) := disjoint_sdiff
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        exact add_le_add (h1 J hJ _ hs hd) (h2 J hJ _ hs hd)
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (count_patterns he he1 hl k) (add_nonneg hu hu)
  have htriangle := abs_sub_le (realSum ε H k X h F)
    (trimmed ε H k X h (Zed ε H) (Cut ε H) (Wall X) F) 0
  simp only [sub_zero] at htriangle
  exact htriangle.trans ((add_le_add hmain hsmall).trans (combine_budget hL (Nat.cast_nonneg X)))

end ASingle.TI
