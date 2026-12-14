import Conjectures.Erdos.P838.TreeTrace
import Conjectures.Erdos.P838.BandProgress

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Tree

namespace Setup

variable (C : Setup)

def start : State where
  s := C.S
  μ := fun _ => (C.S.card : ℝ)⁻¹
  law := by
    have hc : 0 < (C.S.card : ℝ) := by exact_mod_cast card_pos.mpr C.d.nonempty
    exact ⟨fun _ _ => inv_pos.mpr hc, by simp [nsmul_eq_mul,hc.ne']⟩

def blank : Trace where
  t := 0
  z := fun _ _ _ => 0
  J := ∅
  W := fun _ _ => []
  ρ := fun _ _ => C.base
  D := fun _ => C.S

theorem start_log (v : Pt) : Real.log (C.start.μ v) = -C.N := by
  simp [start, Setup.N, lnN, Real.log_inv]

theorem start_entropy : entropy C.start = C.N := by
  unfold entropy
  simp only [C.start_log, C.start.avg_const, neg_neg]

theorem ready : Ready C C.start C.blank where
  sub := Subset.rfl
  mono := by simp [blank]
  nonneg := by simp [blank]
  bal := by
    intro v hv
    simp [Trace.bal, C.start_log, Trace.total, blank]
  same := by simp [blank]
  size := by simp [blank]
  bits := by simp [blank]
  rigid := by simp [blank]
  distinguish := by simp [blank]
  factor := by simp [blank, Trace.total, Setup.base]
  screen := fun _ _ _ hv _ _ => hv

theorem start_timePot_le :
    C.d.timePot C.m C.τ 0 C.start ≤ initTime C.L C.τ C.m C.q C.H := by
  have h := C.d.timePot_initial C.m C.sm.dense C.start (Subset.rfl : C.start.s ⊆ C.S)
    (C.start_entropy.trans_le C.n_le)
  refine h.trans_eq ?_
  unfold initTime Setup.q Setup.H
  ring

theorem start_extraPot_le :
    C.d.extraPot C.m C.τ C.κ C.start ≤ initExtra C.L C.τ C.κ C.m C.q C.H := by
  have h := C.d.extraPot_initial C.m C.τ C.sm.tol.le C.start (Subset.rfl : C.start.s ⊆ C.S)
    (C.start_entropy.trans_le C.n_le)
  refine h.trans_eq ?_
  unfold initExtra Setup.q Setup.H sparseK sparseClasses sparseBins
  ring

end Setup
end Erdos838.Tree
