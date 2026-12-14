import Conjectures.Goldbach.Ogp12FactorWeighted.FwNarrowBound
import Conjectures.Goldbach.Ogp12FactorWeighted.FwAsymptotic
import Conjectures.Goldbach.Ogp12FactorWeighted.FwAThree
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPIdle
import Conjectures.Goldbach.Ogp12FactorWeighted.FwSLcm
import Conjectures.Goldbach.Ogp12FactorWeighted.FwSFinal

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

open scoped Classical

variable {X θ σ α β δ G F L : ℝ} {c : ℕ} {V : Finset (ℤ × ℤ)} {d : ℕ → ℕ}

lemma fw_combine (e : FwEnv X α δ G F L) (s : FwSlack θ σ α β δ)
    (hx : (G^24)^8 ≤ X)
    (b : FwChoice X θ σ α β G F L c V d) (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1) :
    ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
      (∀ r ∈ unitModuli X θ (fun _ => c), ∀ w ∈ fwDirections X α β, Kernel X r w (p r w)) ∧
      (∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
        fwEnergy r w (p r w) (fwGrouped X α (if w ∈ V then fwGoodQ X θ σ G c else ∅)
          c η (fun _ => d) r w)) ≤ G^300 * (X/L) + 2*(144*X*(1+Real.log X)^256/G^8) := by
  have hQ : fwGoodQ X θ σ G c ⊆ fwUnits X θ σ c := filter_subset _ _
  have hW : V ⊆ fwDirections X α β := b.dirs.trans (filter_subset _ _)
  have hL : 0 < L := by linarith [e.large]
  have hG : 1 ≤ G := by linarith [e.fine]
  obtain ⟨p,hp,he⟩ := fwBins e.size s.reg e.fine (by linarith [e.logG]) hL hQ hW b.dvd
    (fw_narrow e s b η hη)
  have hlcm := fw_lcm_total V hG hx (by linarith [s.reg.left]) (by linarith [s.reg.right]) hQ
    (fun q h => (mem_filter.mp h).2.1)
  exact ⟨p,hp,he.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlcm (by norm_num)) _)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem fw_energy_saving (s : FwSlack θ σ α β δ) : FwEnergySaving θ σ α β := by
  refine ⟨1, fun j => ?_⟩
  filter_upwards [log_large 3, fw_final j, fw_env α s.pos (show 300 ≤ j+300 by omega)]
    with X hl hfin e
  intro c η hη
  obtain ⟨W₁,W₂,d,hu,hd,h₁,h₂⟩ := fw_choice e s c
  obtain ⟨p₁,hp₁,he₁⟩ := fw_combine e s hfin.1 h₁ η hη
  obtain ⟨p₂,hp₂,he₂⟩ := fw_combine e s hfin.1 h₂ η hη
  have hg : 1 ≤ Real.log X ^ (j+300) := one_le_pow₀ (by linarith only [hl])
  have hi := fwIdle (α := α) (β := β) e.size hg s.reg c η hη
  exact fwThree X θ σ α β _ c η W₁ W₂ d p₁ p₂ e.size hl hu hd
    (fun q h => ⟨Nat.pos_of_dvd_of_pos (h₂.dvd q h) (fw_good_bounds e.size h).1,h₂.dvd q h⟩)
    hp₁ hp₂ j ((add_le_add (add_le_add hi he₁) he₂).trans hfin.2)


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
