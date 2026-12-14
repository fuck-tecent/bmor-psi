import Conjectures.Tfc.Remark11ExplicitOptimizer.TraceEnergy
import Conjectures.Tfc.Remark11ExplicitOptimizer.TraceMatching

/-!
# Comparing a centered ground state with the matched explicit profile

The second variation bounds the trace from above. The spectral lower
bound is applied to bounded truncations and then passed to the limit.
Their strict difference in coefficients determines the sign of the
interaction gap. The matched moments give the required denominator order.
-/

noncomputable section
open MeasureTheory
open TfcTf000.PotentialComparison TfcTf000.GroundVariation
open RemarkTrace (cut upper cut_gt_upper)

namespace TfcOptimizer
variable {N : ℕ} {α : ℝ} {u : Profile N}

theorem trace_comparison (hN : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (hu : admissible u) (hc : centered u)
    (hg : TfcTf000.IsGroundState (params N α) u)
    (hr : localTerm u = ((N:ℝ)+2)*(N-α)/(2*α*(N+1))*mass u) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Q α u ≤ Q α (rescale a b (bubble N)) := by
  let P := params N α
  have hP : P.IsAdmissible := hg.1
  have hp : p N α < 2 := by unfold p; field_simp; linarith
  obtain ⟨a,b,h1,h2,hv,hm,hl,he,hz⟩ := match_axis hN hu (explicit_value hN ha han).1
  let v := rescale a b (bubble N)
  have hv' (x : X N) : 0 < |v x| := abs_pos.mpr
    (show 0 < v x by unfold v rescale bubble; positivity).ne'
  have hV : TfcTf000.AdmissibleFunction P v := ⟨hv.1,hv.2.1⟩
  obtain ⟨A,c,h₂,hp'⟩ := image_powers (P := P) (v := v) rfl h2 (sq_pos_of_pos h1) (scaled_sq h2)
  obtain ⟨F,hF,hB,hx⟩ := make_caps hN hc ((bubble_centered N).rescale h1 h2) h2 (p N α)
  have hlo := trace_lower (P := P) (u := u) (v := v) hP h2 hg.isSolution.1 hV hv' h₂ hp'
    F hF hB hx (fun j => cap_bounds (p := p N α) hN hP.p_pos hp h2 hu hv hv' h₂ hm he hz
      (hF j) (fun y => (hB j y).1) ((hx j).mono fun x h => h.trans_le (min_le_left _ _)))
  have hi : cut N α * interaction α u - (cut N α - upper N α) * interaction α v ≤
      upper N α * interaction α u := hlo.trans (trace_upper hg hc hr h2 he)
  have hd : interaction α u ≤ interaction α v := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (cut_gt_upper ha han))
    linarith only [hi]
  have hM : 0 < mass v := (positive_moments hv).1
  have hL : 0 < localTerm v := (positive_moments hv).2
  have hD : 0 < interaction α u := hg.isPohozaevCompetitor.interaction_pos hP
  refine ⟨a,b,h1,h2,?_⟩
  change Q α u ≤ Q α v
  unfold Q
  rw [hm]
  exact div_le_div₀ (hD.trans_le hd).le hd (by positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hl
      (div_nonneg (sub_pos.mpr han).le (Nat.cast_nonneg _))) (by positivity))

end TfcOptimizer
