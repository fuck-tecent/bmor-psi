import Conjectures.TriangleLogSaving.SM24.Total
import Conjectures.TriangleLogSaving.SM24.Disk
import Conjectures.TriangleLogSaving.SM24.Analytic
import Conjectures.TriangleLogSaving.SM24.Count

namespace Mesh24
open Real Filter Finset

theorem finish (rh : RiemannHypothesis) (hw : Windows) :
    ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
    let l := 2*√t
    (∀ u ∈ Set.Icc t (t+l), Fits K u) →
    ∀ d : ℝ, 2 ≤ d → d ≤ 3 →
    ∀ G : ℂ → ℂ, SM23.IsLogGamma G →
      let a := l/(K:ℝ)
      let v := (deriv (SM23.th G) ((t+l/2:ℝ):ℂ)).re
      let L := 2*v+d
      let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
      (∑ j ∈ Icc 1 (K-2), ‖W t l a (c j) L (SM23.Zf G)-W t l a (c j) L (SM23.Yf G K)‖^2)
        ≤ C*(K:ℝ)*(a*v/Real.pi) := by
  obtain ⟨C,hC,he⟩ := total rh disk_bounds hw
  have htend : Tendsto (fun K : ℕ => (log K)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨K₀,h₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 100).and (q_parameter.and
      (htend.eventually (he.and (gamma_bounds.and (strip_transfer.and (counted rh)))))))
  refine ⟨C,hC,K₀,(h₀ K₀ le_rfl).1,?_⟩
  intro K t hK ht l hwin d hd hu G hG a v L c
  obtain ⟨_,⟨hk,_,hq⟩,htot,hgamma,hstrip,hcount⟩ := h₀ K hK
  exact htot K t d (SM23.th G) (SM23.Yf G K) hq hk ht hd hu hwin (hgamma G hG)
    (reflect G hG) (hstrip K t G hq hk ht hwin hG) (hcount G hG)

end Mesh24
