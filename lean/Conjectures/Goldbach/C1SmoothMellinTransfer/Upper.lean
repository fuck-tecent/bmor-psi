import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.High
import Conjectures.Goldbach.C1SmoothMellinTransfer.Middle

open Finset Filter Topology MeasureTheory Real GoldbachR581
open scoped Classical
noncomputable section
namespace SmoothCOne


variable {N m q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
  {w : ℝ → ℝ} {H T : ℝ}

def topZ (m : ℕ) (w : ℝ → ℝ) (H : ℝ) (z : ℂ) :=
  if |z.im| ≤ H^2000 then 0 else nl m w (H^200) z

lemma Stage.top_sum (s : Stage w N m H T) (hr : Hyp) (hc : χ.IsPrimitive) (hq : q ≤ N) :
    Summable (atZ χ (topZ m w H)) ∧
    ‖∑' z, atZ χ (topZ m w H) z‖ ≤ 1/H^3774 := by
  refine s.high_sum hc (s.logq hq) _ ?_
  intro z hz
  obtain ⟨his,hne⟩ := atZ_nz hz
  have hh : ¬ |z.im| ≤ H^2000 := fun he => hne (by rw [topZ,ite_eq_left he])
  have aux {X t : ℝ} (h0 : 2 ≤ X) (h : ¬t ≤ X) : X ≤ t ∧ 0 < t := by constructor <;> linarith
  obtain ⟨ht,hi⟩ := aux s.long_lo hh
  refine ⟨hr _ χ z hc his.1 his.2.1 his.2.2, ht,?_⟩
  rw [norm_atZ _ his,topZ,ite_eq_right hh]
  have he := s.nl_cube s.fit s.np s.logN ((show (1:ℝ) ≤ 2 by norm_num).trans s.logP) hi
  rw [hr.line hc his] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  ring

lemma Stage.split_zeros (s : Stage w N m H T) (χ : DirichletCharacter ℂ q) (z : ℂ) :
    atZ χ (nl m w (H^200)) z =
      atZ χ (truncZ N m w T) z + (atZ χ (midZ N m w H T) z + atZ χ (topZ m w H) z) := by
  by_cases hh : |z.im| ≤ H^2000
  · simp only [atZ,midZ,topZ,ite_eq_left hh]
    split <;> ring
  · have ht : ¬ |z.im| ≤ T := fun h => hh ((h.trans s.hiT).trans (s.hp (by decide)))
    simp only [atZ,midZ,topZ,ite_eq_right hh,truncZ,approx,ite_eq_right ht,mul_zero,ite_self,zero_add]

lemma Stage.critical_estimate (s : Stage w N m H T) (hr : Hyp)
    (hc : χ.IsPrimitive) (hq : q ≤ N) :
    ‖(∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (tri m w (H^200))) z) /
        (rt (H^200):ℂ) - short N m w T χ‖ ≤ 1/H^3500 := by
  obtain ⟨ha,h1⟩ := s.mid_sum hr hc hq
  obtain ⟨hb,h2⟩ := s.top_sum hr hc hq
  rw [atZ_lap,tsum_congr (s.split_zeros χ),
    (s.short_sum hc hq).1.tsum_add (ha.add hb),ha.tsum_add hb,
    short_eq hr hc,add_sub_cancel_left]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans
    (s.invsum (by decide) (by decide)))

end SmoothCOne
