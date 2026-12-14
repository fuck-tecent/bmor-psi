import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Compare

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


open DirichletCharacter
variable [NeZero N]

lemma Stage.major (s : Stage w N m H T) (hr : Hyp) (r : Rich H) :
    |actualRow N m w H 1 - N| ≤ (N:ℝ)*(1/H^3000) := by
  have hx := s.induced hr r (one_dvd _) (isPrimitive_one_level_one (R:=ℂ))
  have ht := s.short_bd hr (isPrimitive_one_level_one (R:=ℂ)) s.np
  rw [map_one,center,ite_eq_left rfl] at hx
  have hs := s.major_sq hx ht
  rw [s.ns] at hs
  have h1 : parity (1:DirichletCharacter ℂ N) = 1 := by
    rw [parity,MulChar.one_apply isUnit_one.neg,Complex.one_re]
  rw [actualRow,family_one,Finset.sum_singleton,energy,h1,one_mul]
  exact hs

lemma Stage.minor [NeZero q] (s : Stage w N m H T) (hr : Hyp) (r : Rich H)
    (hd : q ∣ N) (hq : 1 < q) :
    |actualRow N m w H q - zrow N m w T q| ≤ (q.totient:ℝ)*(1/H^3000) := by
  have hp := s.pos
  rw [actualRow,family_eq hd,zrow,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _χ ∈ atoms q, 1/H^3000 := by
      apply Finset.sum_le_sum
      intro χ hχ
      have hc : χ.IsPrimitive := (mem_filter.mp hχ).2
      have hx := s.induced hr r hd hc
      rw [center,ite_eq_right hq.ne',zero_sub] at hx
      have ht := s.short_bd hr hc (Nat.le_of_dvd s.np hd)
      rw [energy_lift,energy,energy,← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (parity_abs _)).trans (s.minor_sq hx ht)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (atoms_card _)) (by positivity)

omit [NeZero N] in
lemma Stage.zrow_le [NeZero q] (s : Stage w N m H T) (hr : Hyp) (hd : q ∣ N) :
    |zrow N m w T q| ≤ (q:ℝ)*H^446 := by
  rw [zrow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _χ ∈ atoms q, H^446 := by
      refine Finset.sum_le_sum fun χ hχ => (energy_abs χ _).trans ?_
      have hc : χ.IsPrimitive := (mem_filter.mp hχ).2
      exact (pow_le_pow_left₀ (norm_nonneg _) (s.short_bd hr hc (Nat.le_of_dvd s.np hd)) 2).trans_eq
        (by rw [← pow_mul])
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((atoms_card _).trans (Nat.totient_le _))) (by positivity)

end SmoothCOne
