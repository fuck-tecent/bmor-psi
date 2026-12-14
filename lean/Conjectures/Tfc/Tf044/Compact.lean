import Conjectures.Tfc.Tf044.CompactDist
import Conjectures.Tfc.Tf044.CompactTail
import Conjectures.Tfc.Tf044.ClosedAux
open MeasureTheory Filter Metric Topology
namespace TF44
open Rellich
theorem compact {ν C : ℝ} {V : ℝ→ℝ} (hn : 0 < ν) (hv : ∀ᵐ x : ℝ,1 ≤ V x+C)
    (ht : ∀ M : ℝ, ∃ R : ℝ, ∀ᵐ x : ℝ, R ≤ |x| → M ≤ V x+C)
    (v : ℕ → ℝ → ℝ) (hd : ∀ j, Dom ν V C (v j)) (hb : ∃ b:ℝ,∀ j, shifted ν V C (v j) ≤ b) :
    ∃ (sub : ℕ → ℕ) (g' : ℝ → ℝ), StrictMono sub ∧ MemLp g' 2 volume ∧
      Tendsto (fun j => eLpNorm (fun t => v (sub j) t-g' t) 2 volume) atTop (𝓝 0) := by
  obtain ⟨b',hb'⟩ := hb
  let b := |b'|+1
  have bp : 0 < b := by unfold b; positivity
  have hb (j : ℕ) : shifted ν V C (v j) ≤ b :=
    (hb' j).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hm j := (shifted_le hn hv (hd j)).1.trans (hb j)
  obtain ⟨sub,hs,f,_,hw⟩ := weak_extract bp (H:=v) (fun j => (hd j).1) hm
  let F := v ∘ sub
  have hi (j : ℕ) : MemLp (F j) 2 volume := (hd (sub j)).1
  have hc : ∀ e : ℝ, 0 < e → ∃ n, ∀ i j : ℕ, n ≤ i → n ≤ j → (∫ x, ‖F i x - F j x‖^2) < e := by
    intro e he
    let ε := e/14
    have he' : 0 < ε := by unfold ε; positivity
    obtain ⟨δ,hδ,hz⟩ := uniformShift hn hv bp he'
    obtain ⟨R,_,hR⟩ := uniformTail hn hv ht bp he'
    have hA := avg_limit (F:=F) bp hi (fun j => hm (sub j)) hw R δ
    have mp : 0 < volume.real (ball (0:ℝ) δ) := by rw [Real.volume_real_ball hδ.le]; positivity
    obtain ⟨⟨n,m⟩,he0⟩ := eventually_atTop.1
      (hA.eventually (gt_mem_nhds (show 0 < (volume.real (ball (0:ℝ) δ))^2*ε by positivity)))
    refine ⟨max n m,fun i j hii hjj => ?_⟩
    have he1 : (n,m) ≤ (i,j) := ⟨(le_max_left _ _).trans hii,(le_max_right _ _).trans hjj⟩
    exact lt_of_le_of_lt (dist_bound hδ (hi i) (hi j) (hz _ (hd (sub i)) (hb _))
      (hz _ (hd (sub j)) (hb _)) (hR _ (hd (sub i)) (hb _)) (hR _ (hd (sub j)) (hb _))
      (he0 (i,j) he1).le) (by unfold ε; linarith)
  obtain ⟨g,hg,hconv⟩ := sqComplete hi hc
  refine ⟨sub,g,hs,hg,?_⟩
  have h := ENNReal.tendsto_ofReal hconv.sqrt
  rw [Real.sqrt_zero,ENNReal.ofReal_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  change ENNReal.ofReal (Real.sqrt (∫ x, ‖F i x - g x‖ ^ 2)) = eLpNorm (F i-g) 2 volume
  rw [← dSq (hi i) hg,Real.sqrt_sq dist_nonneg,dist_eq_norm,← Lp.eNorm_toLp ((hi i).sub hg),
    MemLp.toLp_sub]
  exact ofReal_norm _
end TF44
