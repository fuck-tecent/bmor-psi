import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APLeftSelfCost
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APLeftSelfExact

/-!
Filtered left self-correlation for a single nonzero integral frequency.
-/
noncomputable section
namespace TDAP.Geo
open Dwork.Tau.Mean.Geom

theorem left_self (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {P H l : ℕ}, 0 < T → 0 < P → 0 < H → 0 < l →
      ∀ {β : Beta}, GoodBeta β →
      (left P H (seed T (fun x => expo (-(l:ℝ)*x)) β)).re ≤
        C * ((1+T)*l)^ε * T * (1+Real.sqrt T * Real.sqrt (l.gcd P) / P) := by
  obtain ⟨C,hC,hs⟩ := left_sum_cost ε he
  refine ⟨128000*(1+C),by positivity,?_⟩
  intro T P H l hT hP hH hl β hb
  let W := ((1+T)*l)^ε
  let V := Real.sqrt T * Real.sqrt (l.gcd P) / P
  have h₀ : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hW : 1 ≤ W :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (by linarith) h₀) he.le
  have hV : 0 ≤ V := by unfold V; positivity
  refine (left_initial_bound P hH hT hb l).trans ?_
  calc
    _ ≤ 128000*(W*T) + 128000*(C*W*T*V) := by
      have h := hs (H := H) hT hP hl
      exact add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hT.le hW)
        (by norm_num)) (mul_le_mul_of_nonneg_left h (by norm_num))
    _ ≤ 128000*(1+C)*W*T*(1+V) := by
      have hw : 0 < W := by linarith
      linarith only [show 0 ≤ C*W*T by positivity, show 0 ≤ W*T*V by positivity]

end TDAP.Geo
