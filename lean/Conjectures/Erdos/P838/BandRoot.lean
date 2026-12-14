import Conjectures.Erdos.P838.BandStart
import Conjectures.Erdos.P838.TreePotential
import Conjectures.Erdos.P838.SelectAverage

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Tree

namespace Setup

variable (C : Setup)

def success : Prop :=
  ∃ B ⊆ C.I, ∃ Y ⊆ C.S, Y.Nonempty ∧
    C.p*C.N - 4*C.p*C.η ≤ lnN Y.card ∧ lnN Y.card ≤ 2*C.p*C.L ∧
    Admissible (C.rules B) Y ∧ C.fits B

theorem blank_value_le (B : Finset ℕ) :
    value (C.rules B) C.start (C.blank.ρ B) (C.blank.D B) (C.blank.W B) ≤
      gain (C.rules B) C.base C.S := by
  have hImage : C.start.s.image (C.blank.W B) = {[]} := by
    ext W
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      simp [blank]
    · intro h
      obtain rfl : W = [] := mem_singleton.mp h
      obtain ⟨a,ha⟩ := C.d.nonempty
      exact mem_image.mpr ⟨a,ha,rfl⟩
  have hFiber : fiber C.start.s (C.blank.W B) [] = C.S := by
    ext i
    simp [blank, start]
  unfold value
  rw [hImage, sum_singleton, hFiber]
  have hUpper := worth_upper (C.rules B) C.start.μ C.base C.S C.S
  have hMass : mass C.start.μ C.S = 1 := C.start.law.total
  rw [inter_self, hMass, one_mul] at hUpper
  exact hUpper

theorem extract (hv : C.unit / 4 ≤ C.blank.V C C.start) : C.success := by
  obtain ⟨B,hBI,hB⟩ := Random.exists_selected_ge_mean C.sm.pos.le C.sm.prob
    (I := C.I) (F := C.blank.worthB C C.start)
  have hB' := hv.trans hB
  have hFits : C.fits B := by
    by_contra h
    unfold Trace.worthB at hB'
    rw [ite_eq_right h] at hB'
    exact (div_pos C.unit_pos (by norm_num)).not_ge hB'
  unfold Trace.worthB at hB'
  rw [ite_eq_left hFits] at hB'
  have hgain := hB'.trans (C.blank_value_le B)
  obtain ⟨Y,hYS,hA,hAtMost,hY⟩ := witness (C.rules B) C.base C.S
  rw [hY] at hgain
  have hYNE : Y.Nonempty := by
    apply card_pos.mp
    by_contra! hZ
    have h0 : Y.card = 0 := Nat.eq_zero_of_le_zero hZ
    rw [h0,Nat.cast_zero,mul_zero] at hgain
    exact (div_pos C.unit_pos (by norm_num)).not_ge hgain
  have hYpos : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hYNE
  have hBase : 0 < C.base := Real.exp_pos _
  have hlo := Real.log_le_log (div_pos C.unit_pos (by norm_num)) hgain
  have hhi := Real.log_le_log (mul_pos hBase hYpos) hAtMost
  rw [Real.log_div C.unit_pos.ne' (by norm_num), Real.log_mul hBase.ne' hYpos.ne'] at hlo
  rw [Real.log_mul hBase.ne' hYpos.ne', Real.log_one] at hhi
  simp only [Setup.base, Setup.unit, Real.log_exp] at hlo hhi
  have hpη : 0 ≤ C.p*C.η := mul_nonneg C.sm.pos.le C.sm.ep.le
  have hFour : Real.log 4 ≤ 2*(C.p*C.η) := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [C.sm.large]
  have hNL : C.N ≤ C.L := C.n_le
  have hpNL := mul_le_mul_of_nonneg_left hNL C.sm.pos.le
  have hpηL := mul_le_mul_of_nonneg_left C.sm.el C.sm.pos.le
  refine ⟨B,hBI,Y,hYS,hYNE,?_,?_,hA,hFits⟩
  · change _ ≤ Real.log (Y.card : ℝ)
    linarith
  · change Real.log (Y.card : ℝ) ≤ _
    linarith

theorem start_bound : C.blank.bound C C.start ≤ C.blank.V C C.start + C.unit * (1/4) := by
  have hM : C.blank.moment C C.start ≤ (C.q : ℝ)*C.H := by
    unfold Trace.moment
    calc
      _ ≤ ∑ _r ∈ C.I, (C.H : ℝ) := by
        apply sum_le_sum
        intro r hr
        rw [← C.start.avg_const (C.H : ℝ)]
        apply C.start.avg_le
        intro a ha
        simp only [blank, Real.exp_zero, one_mul]
        exact heightAt_le_of_cliques (fun T hT hCl => by exact_mod_cast C.rel_bound hr hT hCl)
      _ = _ := by simp [Setup.I,nsmul_eq_mul]
  have hBal : C.start.avg (C.blank.bal C C.start) = 0 := by
    rw [← C.start.avg_const 0]
    apply C.start.avg_congr
    intro a _
    simp [Trace.bal, C.start_log, Trace.total, blank]
  have hErr : C.blank.err C C.start ≤ initError C.p C.η C.L C.τ C.κ C.m C.T C.q C.H := by
    unfold Trace.err Trace.leftOver initError
    rw [hBal, add_zero]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact div_le_div_of_nonneg_right C.start_timePot_le (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left C.start_extraPot_le (div_nonneg (by norm_num) C.sm.ep.le)
    · exact mul_le_mul_of_nonneg_left hM C.coeff_nonneg
  have h : C.blank.err C C.start ≤ 1/4 := hErr.trans C.sm.error
  have hAdj : C.blank.adjusted C C.start = C.blank.V C C.start := by
    simp [Trace.adjusted, blank, reserve]
  rw [Trace.bound, hAdj]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h C.unit_pos.le) _

end Setup

theorem finite_of_all (h : ∀ C : Setup, C.success) : FiniteSampling := by
  intro P S step ell w L p η τ κ u m T d sm n_le dense
  exact h ⟨P,S,step,ell,w,L,p,η,τ,κ,u,m,T,d,sm,n_le,dense⟩

end Erdos838.Tree
