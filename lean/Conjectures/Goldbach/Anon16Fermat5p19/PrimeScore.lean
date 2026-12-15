import Conjectures.Goldbach.Anon16Fermat5p19.PrimeLog
import Conjectures.Goldbach.Anon16Fermat5p19.ArchTotal
import Mathlib.Data.Nat.Prime.Defs

namespace Fermat519.Analytic
open Real
open Fermat519.Strip

def rawScore (p m : ℕ) : ℚ :=
  (4*logLo p)/(1+(p^m:ℕ)) * max (1-(m:ℚ)*logHi p/(13*low2)) 0

def score (p m : ℕ) : ℤ := ⌊(10000000:ℚ)*rawScore p m⌋

noncomputable def primeTerm (p m : ℕ) : ℝ :=
  (4*Real.log p)/(1+(p^m:ℕ)) * tent (13*Real.log 2) ((m:ℝ)*Real.log p)

theorem score_le {p m : ℕ} (hp : 0 < p) : (score p m:ℝ)/10000000 ≤ primeTerm p m := by
  have hlo2 : 0 < (low2:ℝ) := by norm_num [low2]
  have hb2 : (low2:ℝ) ≤ Real.log 2 := by norm_num [low2] at *; linarith [Real.log_two_gt_d9]
  obtain ⟨hp0,hpl,hph⟩ := log_interval hp
  have hpl0 := hp0.trans hpl
  have hph0 := hpl0.trans hph
  have hdivide : (m:ℝ)*Real.log p/(13*Real.log 2) ≤ (m:ℝ)*(logHi p:ℝ)/(13*(low2:ℝ)) := by
    calc
      _ ≤ (m:ℝ)*(logHi p:ℝ)/(13*Real.log 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hph (by positivity))
          (mul_nonneg (by norm_num) (hlo2.le.trans hb2))
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have ht : ((max (1-(m:ℚ)*logHi p/(13*low2)) 0 : ℚ):ℝ) ≤
      tent (13*Real.log 2) ((m:ℝ)*Real.log p) := by
    push_cast
    exact max_le_max (by linarith) le_rfl
  have hr : (rawScore p m:ℝ) ≤ primeTerm p m := by
    unfold rawScore primeTerm
    push_cast
    apply mul_le_mul
    · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · simpa only [Rat.cast_max, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero] using ht
    · positivity
    · positivity
  have hf := Int.floor_le ((10000000:ℚ)*rawScore p m)
  have hf' : (score p m:ℝ) ≤ 10000000*(rawScore p m:ℝ) := by
    unfold score
    exact_mod_cast hf
  exact ((div_le_iff₀ (by norm_num : (0:ℝ) < 10000000)).mpr (by linarith)).trans hr

def groupScore (lo hi : ℕ) : ℤ :=
  ∑ p ∈ (Finset.Ico lo hi).filter (fun p => Nat.Prime p ∧ p % 19≠1),
    ∑ m ∈ (Finset.Icc 1 12).filter (fun m => p^m < 8192), score p m

end Fermat519.Analytic
