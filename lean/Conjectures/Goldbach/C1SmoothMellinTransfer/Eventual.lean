import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Parameters

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


lemma Big.epsilon {H ε : ℝ} (h : Big H) (he : 0 < ε) (hs : 1/ε ≤ H) :
    1/H^500 ≤ ε/(H^200)^2 := by
  have hp := h.pos
  have hi : 1 ≤ ε*H^100 := by
    rw [mul_comm,← div_le_iff₀ he]
    exact hs.trans (h.hp (by decide))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (le_mul_of_one_le_left (by positivity) hi).trans_eq (by ring)

def goal (N : ℕ) (w : ℝ → ℝ) (B ε : ℝ) :=
  let L := log (N:ℝ)
  let l := log L
  let m := steps l
  |1 + rows N m w (height B l) (Kcut l) -
    (N.totient:ℝ)/(N:ℝ)^2*S N m w| ≤ ε/L^2

theorem prove_all (hr : Hyp) (w : ℝ → ℝ) (hw : Valid w) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → goal N w B ε := by
  refine ⟨1,zero_lt_one,?_⟩
  intro B hB ε he
  have h0 : ∀ᶠ l in atTop, ∀ N : ℕ, 0 < N → log N = exp l →
      |1 + rows N (steps l) w (height B l) (Kcut l) -
        (N.totient:ℝ)/(N:ℝ)^2*S N (steps l) w| ≤ ε/(log N)^2 := by
    filter_upwards [stage_eventual hw hB,rare_eventual,
      tendsto_scale.eventually (eventually_ge_atTop (∑' n, pweight n)),
      tendsto_scale.eventually (eventually_ge_atTop (1/ε))] with l hs hR h1 h2
    intro N hn hl
    let : NeZero N := ⟨hn.ne'⟩
    have s := hs N hn hl
    exact (s.total_error hr h1 (hR N hn hl)).trans
      (by rw [s.logN];exact s.epsilon he h2)
  have ht : Tendsto (fun N : ℕ => log (log (N:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually h0)
  refine ⟨max 16 n,le_max_left _ _,?_⟩
  intro N hN _
  have hp : 1 < N := by omega
  have hl : 0 < log (N:ℝ) := Real.log_pos (by exact_mod_cast hp)
  exact hn N ((le_max_right _ _).trans hN) N (by omega) (Real.exp_log hl).symm

end SmoothCOne
