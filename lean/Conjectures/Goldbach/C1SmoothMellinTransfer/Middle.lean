import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Zeros

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


variable {N m q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
  {w : ℝ → ℝ} {H T : ℝ}

lemma Stage.short_sum (s : Stage w N m H T) (hc : χ.IsPrimitive) (hq : q ≤ N) :
    Summable (atZ χ (truncZ N m w T)) ∧
    ‖∑' z, atZ χ (truncZ N m w T) z‖ ≤ H^223 := by
  have hp := s.pos
  have hh : T ≤ H^2000 := s.hiT.trans (s.hp (by decide))
  suffices Summable (atZ χ (truncZ N m w T)) ∧
      ‖∑' z, atZ χ (truncZ N m w T) z‖ ≤ T*H^202*H^20 by
    refine ⟨this.1,this.2.trans ?_⟩
    calc
      _ ≤ H*H^202*H^20 := by gcongr;exact s.hiT
      _ = _ := by ring
  refine s.low hc (s.logq hq) s.loT hh _ (by positivity) ?_
  intro z hz
  obtain ⟨his,hne⟩ := atZ_nz hz
  have ht : |z.im| ≤ T := by
    by_contra hh
    exact hne (by rw [truncZ,approx,ite_eq_right hh])
  refine ⟨his,ht,?_⟩
  rw [norm_atZ _ his,truncZ,approx,ite_eq_left ht,norm_mul,osc_norm s.np,one_mul]
  exact mul_le_mul_of_nonneg_left (s.mel_bd _) (by positivity)

lemma Stage.short_bd (s : Stage w N m H T) (hr : Hyp) (hc : χ.IsPrimitive) (hq : q ≤ N) :
    ‖short N m w T χ‖ ≤ H^223 := by
  rw [short_eq hr hc]
  exact (s.short_sum hc hq).2

def midZ (N m : ℕ) (w : ℝ → ℝ) (H T : ℝ) (z : ℂ) :=
  if |z.im| ≤ H^2000 then nl m w (H^200) z - truncZ N m w T z else 0

lemma Stage.mid_sum (s : Stage w N m H T) (hr : Hyp) (hc : χ.IsPrimitive) (hq : q ≤ N) :
    Summable (atZ χ (midZ N m w H T)) ∧
    ‖∑' z, atZ χ (midZ N m w H T) z‖ ≤ 1/H^5298 := by
  have hp := s.pos
  rw [show 1/H^5298 = H^2000*H^202*(1/H^7500) by field_simp]
  have hX : 2 ≤ H^2000 := s.two.trans (s.hp (by decide))
  refine s.low hc (s.logq hq) hX le_rfl _ (by positivity) ?_
  intro z hz
  obtain ⟨his,hne⟩ := atZ_nz hz
  have ht : |z.im| ≤ H^2000 := by
    by_contra hh
    exact hne (by rw [midZ,ite_eq_right hh])
  refine ⟨his,ht,?_⟩
  rw [norm_atZ _ his,midZ,ite_eq_left ht,truncZ]
  have he := s.tr_error z.im
  rw [hr.line hc his] at he
  exact mul_le_mul_of_nonneg_left he (by positivity)

end SmoothCOne
