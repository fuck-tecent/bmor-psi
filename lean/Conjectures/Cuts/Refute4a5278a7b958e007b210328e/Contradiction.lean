import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.TargetStatement
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.TargetGrowth
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.LogGamma

open Filter MeasureTheory Set
namespace Shift18

theorem contradiction (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    (h :
    ∃ d : ℝ, 0 < d ∧ ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ (S : Finset ℕ) (r : ℝ),
      (K:ℝ) ≤ S.card*(q K)^96 ∧
        (∀ j ∈ S, j ∈ Finset.Icc 1 (K-2) ∧
          let c := center K j
          let y := r+(j:ℝ)*a
          okay G K c y ∧
            IntegrableOn (fun σ : ℝ => T (l G K) (σ/Real.log K) (actual G K c y σ)) seg ∧
              d*Real.log K ≤ ‖∫ σ in seg, e (4*σ)* T (l G K) (σ/Real.log K)
                (actual G K c y σ)‖)) : ¬Target := by
  intro ht
  obtain ⟨d,hd,hl⟩ := h
  obtain ⟨C,hC,hu⟩ := trace_cap ht G hG
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.mp (hu.and (unbounded_cost hC hd))
  obtain ⟨K,hK,S,r,hs,hj⟩ := hl K₀
  obtain ⟨hub,hlog,hbound⟩ := hK₀ K hK
  specialize hub S r (fun j hj' => ⟨(hj j hj').1,(hj j hj').2.1⟩)
  apply (hbound S.card hs).not_ge
  refine projection_cap S (fun j σ =>
    T (l G K) (σ/Real.log K) (actual G K (center K j) (r+(j:ℝ)*a) σ))
      (d*Real.log K) (C*K*Real.log K) (by positivity) (by positivity)
      (fun j hj' => (hj j hj').2.2.1) (fun j hj' => (hj j hj').2.2.2) ?_
  intro σ hσ
  rw [show 10*(C*K*Real.log K) = 10*C*K*Real.log K by ring]
  exact hub σ hσ

end Shift18
