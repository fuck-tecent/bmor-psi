import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Product

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


def Hyp : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (z : ℂ),
    χ.IsPrimitive → 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

structure Stage (w : ℝ → ℝ) (N m : ℕ) (H T : ℝ) : Prop extends Shape w m H where
  fit : Fit H
  np : 0 < N
  logN : log (N:ℝ) = H^200
  loT : 2 ≤ T
  hiT : T ≤ H
  high : (21/2:ℝ)*m ≤ T
  fast : ∀ t, T ≤ |t| → speed m t ≤ 1/H^8000

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}

lemma Stage.nr (s : Stage w N m H T) : 0 < (N:ℝ) := by exact_mod_cast s.np
lemma Stage.expN (s : Stage w N m H T) : exp (H^200) = (N:ℝ) :=
  by rw [← s.logN,Real.exp_log s.nr]
lemma Stage.ns (s : Stage w N m H T) : rt (H^200)^2 = (N:ℝ) := by rw [rt_sq,s.expN]

lemma Big.logP (b : Big H) : 2 ≤ H^200 := b.two.trans (b.hp (by decide))

lemma Stage.logq (s : Stage w N m H T) [NeZero q] (hq : q ≤ N) :
    log (q:ℝ) ≤ H^200 := by
  rw [← s.logN]
  exact Real.log_le_log (by exact_mod_cast NeZero.pos q) (by exact_mod_cast hq)

def approx (N m : ℕ) (w : ℝ → ℝ) (T t : ℝ) : ℂ :=
  if |t| ≤ T then oscill N t * mel m w t else 0

set_option maxHeartbeats 550000 in
set_option maxRecDepth 4096 in
lemma Stage.tr_error (s : Stage w N m H T) (t : ℝ) :
    ‖nl m w (H^200) (crit t) - approx N m w T t‖ ≤ 1/H^7500 := by
  have hp := s.pos
  have he := s.nl_err s.np s.logN t
  rw [approx]
  split_ifs with h
  · exact he.trans (s.inv (by decide))
  have ht := (not_le.mp h).le
  have hg := s.mel_small (s.high.trans ht)
  have h1 : ‖oscill N t * mel m w t‖ ≤ 1/H^7982 := by
    rw [norm_mul,osc_norm s.np,one_mul]
    refine hg.trans ((mul_le_mul_of_nonneg_left (s.fast _ ht) (by positivity)).trans_eq ?_)
    field_simp
  rw [sub_zero]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he h1).trans
    (s.invsum (by decide) (by decide)))

end SmoothCOne
