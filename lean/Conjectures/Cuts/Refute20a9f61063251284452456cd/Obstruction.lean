import Conjectures.Cuts.Refute20a9f61063251284452456cd.Target
import Conjectures.Cuts.Refute20a9f61063251284452456cd.WindowCount
import Conjectures.Cuts.Refute20a9f61063251284452456cd.ProjectionWindow
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.TargetGrowth
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.LogGamma

open Filter Set MeasureTheory Shift18
namespace Shift20

private theorem growth {C d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∀ᶠ K : ℕ in atTop, 0 < Real.log K ∧ ∀ s : ℝ,
      (K:ℝ) ≤ s*(Real.log K)^(η/2) →
      600*(C*K*Real.log K*(Real.log K)^(1-η)) < s*(d*Real.log K)^2 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (tendsto_rpow_atTop (half_pos hη)).comp ht
  filter_upwards [ht.eventually_gt_atTop 0,hu.eventually_gt_atTop (600*C/d^2),
    eventually_gt_atTop 0] with K hk hb hp
  change 0 < Real.log K at hk
  change 600*C/d^2 < (Real.log K)^(η/2) at hb
  refine ⟨hk,?_⟩
  intro s hs
  have he : (Real.log K)^(η/2)*(Real.log K)^(η/2)*(Real.log K)^(1-η) = Real.log K := by
    rw [← Real.rpow_add hk, ← Real.rpow_add hk,show η/2+η/2+(1-η) = 1 by ring, Real.rpow_one]
  calc
    _ = (600*C)*((K:ℝ)*Real.log K*(Real.log K)^(1-η)) := by ring
    _ < ((Real.log K)^(η/2)*d^2)*((K:ℝ)*Real.log K*(Real.log K)^(1-η)) :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < d^2)).mp hb) (by positivity)
    _ ≤ ((Real.log K)^(η/2)*d^2)*((s*(Real.log K)^(η/2))*Real.log K*(Real.log K)^(1-η)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hk.le) (by positivity)) (by positivity)
    _ = s*d^2*Real.log K*((Real.log K)^(η/2)*(Real.log K)^(η/2)*(Real.log K)^(1-η)) := by ring
    _ = s*(d*Real.log K)^2 := by rw [he]; ring

set_option maxHeartbeats 1000000 in
theorem obstruction (h : Reach) : ¬Target := by
  intro ht
  obtain ⟨G,hG⟩ := existsG
  obtain ⟨C,η,hC,hη,hη',hu⟩ := trace_cap ht G hG
  obtain ⟨d,A,B,hd,hA,hAB,hB,hp⟩ := projection_window G hG
  have hc := window_count h G hG A B (η/2) hA hAB hB (half_pos hη) (by linarith)
  obtain ⟨K,hub,hpr,⟨S,r,hs,hj⟩,⟨hl,hb⟩,hk⟩ :=
    (hu.and (hp.and (hc.and ((growth (C:=C) hd hη).and (eventually_gt_atTop 0))))).exists
  have hK : 0 < (K:ℝ) := by exact_mod_cast hk
  have hne : S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem,Finset.card_empty,Nat.cast_zero,zero_mul] at hs
    exact hK.not_ge hs
  have ho (j : ℕ) (hj' : j ∈ S) : Ready K r j ∧
      Projected G K (center K j) (r+(j:ℝ)*a) d := by
    obtain ⟨he,h₁,h₂,h₃,h₄,hq,hi,hout⟩ := hj j hj'
    refine ⟨⟨he,h₁,h₂,?_,?_,hi,hout⟩,hpr _ _ h₁ (by linarith) h₃ h₄ hq⟩
    · exact le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hB) hK.le) h₃
    · exact h₄.trans (mul_le_mul_of_nonneg_right (neg_le_neg hA) hK.le)
  specialize hub S r hne (fun j hj' => (ho j hj').1)
  apply (hb S.card hs).not_ge
  refine projection_cap S (fun j σ =>
    T (l G K) (σ/Real.log K) (actual G K (center K j) (r+(j:ℝ)*a) σ))
      (d*Real.log K) (C*K*Real.log K*(Real.log K)^(1-η)) (by positivity) (by positivity)
      (fun j hj' => (ho j hj').2.1) (fun j hj' => (ho j hj').2.2) ?_
  intro σ hσ
  exact (hub σ hσ).trans_eq (by ring)

end Shift20
