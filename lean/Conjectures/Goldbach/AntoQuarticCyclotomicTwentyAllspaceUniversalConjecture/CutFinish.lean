import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.CutBound
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualScale
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Extremal

/-!
Finishing the four-position argument. Fix the outer cutoff before
choosing the extra width. The low-frequency loss from shortening the
sieve is then proportional to the drop at that cutoff.

The grid and edge estimates use the adaptation of @zhengjieji's
seventh cyclotomic proof (108bb05fa) and the conductor-nine limit
argument. Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Filter Finset CMGold
open scoped Classical BigOperators

namespace Twenty
open Twenty.Aux Twenty.ConeSelection Twenty.WedgeGrid

private lemma cut_strict {d η p M V H L B : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/1000) (he : η = d / 10^12)
    (hp : 0 < p) (hv : 0 < V)
    (hm : (4-η)*p*V ≤ M) (hmiss : M^2 / V ≤ H + L)
    (h₁ : B ≤ 3*(1/10^14)*p*M)
    (h₂ : L ≤ 3*(η/3)*p*M)
    (h₃ : H - 2*d*B ≤ (4-10*η)*p*M) : False := by
  have hM : 0 < M := (mul_pos (mul_pos (by linarith only [hη']) hp) hv).trans_le hm
  have hm' : (4-η)*p*M ≤ M^2/V := by
    rw [le_div_iff₀ hv,mul_right_comm,sq]
    exact mul_le_mul_of_nonneg_right hm hM.le
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by linarith only [hη,he] : 0 ≤ 2*d)
  have h₅ := congrArg (fun a : ℝ => a*p*M) he
  have h₆ := mul_pos (mul_pos hη hp) hM
  linarith only [hm',hmiss,h₂,h₃,h₄,h₅,h₆]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem represents_of_cutSeparated {z : O} (hz : z ≠ 0)
    (h : ∀ cut : Cut, ∀ κ u : ℝ, DualBudget (cut.s/120) 1 κ u → cut.d ≤ u/100 →
      ∀ r : WedgeGrid.Margin, r.u = cut.d / 10^12 → r.cutSeparated cut z) :
    Represents z := by
  by_contra hbad
  obtain ⟨s,hs,hs',houter⟩ := low_tail_limit (show (0:ℝ) < 1/10^14 by norm_num) hz
  obtain ⟨κ,u,hu⟩ := DualBudget.exists_of_pos
    (show 0 < s/120 by positivity) (by linarith only [hs']) zero_lt_one
  have ht : 0 < Window.threshold s := by unfold Window.threshold; positivity
  have hu' := hu.width
  let cut : Cut := ⟨s,min (Window.threshold s) (u/100),hs,hs',by positivity,min_le_left _ _⟩
  have hd : 0 < cut.d := cut.drop
  let r : Margin := ⟨cut.d / 10^12,by positivity,by linarith only [cut.drop_le_one]⟩
  have hsep := h cut κ u hu (min_le_right _ _) r rfl
  have hr := r.pos
  obtain ⟨ε,he,he',hmass⟩ := mass_near_four (show 4-r.u < 4 by linarith only [hr])
  obtain ⟨θ,hθ,_,hinner⟩ := low_tail_limit (show 0 < r.u/3 by positivity) hz
  obtain ⟨Y,hY,hY',hh⟩ := (houter.and
    (hinner.and (r.cutHigh_separated cut hz hsep hθ))).exists
  obtain ⟨δ,c,C,hδ,hc,hC,hshell⟩ := scaleT_unit_grid (freezeStep_pos Y) hz he he'
  obtain ⟨t,hg,⟨q,⟨g⟩⟩,hT,hm,h₁,h₂,h₃⟩ := good_late
    (hshell.and (scaleT_log.and ((hmass (m:=freezeStep Y) (z:=z) (c:=c) (C:=C) hδ).and
      ((hY he he' hδ hc hC).and ((hY' he he' hδ hc hC).and (hh (C:=C) he he' hδ hc))))))
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  have hmiss := (le_add_of_nonneg_right (spectralGap_nonneg q g)).trans
    (missing_gap hbad q g)
  rw [totalLoss_split q g θ] at hmiss
  exact cut_strict (d:=cut.d) hr r.small rfl (q.density_pos hT.1)
    (by positivity : (0:ℝ) < Fintype.card (q.Δ g.n)) (hm q g) hmiss
    (h₁ hg q g) (h₂ hg q g) (h₃ q g)

end Twenty
