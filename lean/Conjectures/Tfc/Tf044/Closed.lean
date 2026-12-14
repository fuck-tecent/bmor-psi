import Conjectures.Tfc.Tf044.ClosedAux
import Conjectures.Tfc.Tf044.ClosedGraph

open MeasureTheory Filter Topology
namespace TF44

theorem closed {ν C : ℝ} {V : ℝ→ℝ} (hn:0<ν) (hm:Measurable V) (hv:∀ᵐ x ∂volume,1≤V x+C) :
    ∀ v : ℕ → ℝ → ℝ, (∀ j, Dom ν V C (v j)) →
    (∀ e : ℝ, 0 < e → ∃ n, ∀ i j : ℕ, n ≤ i → n ≤ j → shifted ν V C (fun x => v i x-v j x)<e) →
    ∃ h, Dom ν V C h ∧ Tendsto (fun j => shifted ν V C (fun x => v j x-h x)) atTop (𝓝 0) := by
  intro v hd h
  have hi := fun i => (hd i).1
  have hdiff := fun i j => graphDiff hn hm hv (hd i) (hd j)
  obtain ⟨u,hu,tu⟩ := sqComplete hi (by
    intro e he
    obtain ⟨n,hne⟩ := h e he
    refine ⟨n,fun i j hii hjj => ?_⟩
    simp only [Real.norm_eq_abs,sq_abs]
    exact (shifted_le hn hv (hdiff i j).1).1.trans_lt (hne i j hii hjj))
  have tf : Tendsto (fun i => ∫ x, ‖ft (v i) x - ft u x‖^2) atTop (𝓝 0) := by
    apply tu.congr'
    filter_upwards with i
    simp only [Real.norm_eq_abs,sq_abs]
    rw [←ft_mass (v:=fun x => v i x-u x) ((hi i).sub hu)]
    apply integral_congr_ae
    filter_upwards [ft_sub (hi i) hu] with x hx
    rw [hx]
  have hmem := fun i => (domWt hn hm hv (hi i)).mp (hd i)
  obtain ⟨fi,ftend⟩ := weightedComplete (fun i => ft_l2 (hi i)) (ft_l2 hu) tf
    (fun x => Real.sqrt (mult ν x)) (fun i => (hmem i).1) (by
      intro e he
      obtain ⟨n,hne⟩ := h e he
      refine ⟨n,fun i j hii hjj => ?_⟩
      have hh := hne i j hii hjj
      rw [(hdiff i j).2] at hh
      exact (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans_lt hh)
  obtain ⟨pi,ptend⟩ := weightedComplete hi hu tu
    (fun x => Real.sqrt (V x+C)) (fun i => (hmem i).2) (by
      intro e he
      obtain ⟨n,hne⟩ := h e he
      refine ⟨n,fun i j hii hjj => ?_⟩
      have hh := hne i j hii hjj
      rw [(hdiff i j).2] at hh
      exact (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans_lt hh)
  have hdu := (domWt hn hm hv hu).mpr ⟨fi,pi⟩
  refine ⟨u,hdu,?_⟩
  have hadd := ftend.add ptend
  rw [add_zero] at hadd
  exact hadd.congr' (.of_forall fun i => (graphDiff hn hm hv (hd i) hdu).2.symm)

end TF44
