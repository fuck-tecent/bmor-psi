import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle031
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle033
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle035
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle036
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle037
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle043

section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J : ℕ} (m : MarkBox K)
theorem raw_v1LocalGate_pair_bound {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (hQH : 32*m.H d ≤ Q) (hUV : m.U d ≤ (m.N+1)/2) (hdis : m.disjoint)
    (hB : 32 ≤ m.B) (hcap : (m.v1Cap J P:ℝ) ≤ 2*m.v1Width*Q)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (hl : Law m μ V)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hΔsmall : ∀ i, Δ i ≤ 1/4) (hε : ∀ i, 0 < ε i)
    (hm : ∀ (l : SourceList K J), (∀ i j, l i j ≤ P) →
      ∀ (I : Finset (Fin K)), ∀ hi : I.Nonempty,
      ∀ a ∈ keySet l (Z (I.max' hi)), ∀ t ∈ m.arrSpace Iᶜ,
        (a:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ Δ (I.max' hi)*Q)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hcost : ∀ i, (↑((J+1)^K*Z i:ℕ):ℝ)^2*(10*Δ i*Q)/ε i ≤ B)
    (t : ℝ) (a b ξ : ℕ → ℂ) {A F : ℝ} (hA0 : 0 ≤ A) (hF0 : 0 ≤ F)
    (hξ : ∀ n ∈ m.A, ‖ξ n‖ ≤ A)
    (hF : ∀ u ∈ m.complete J d, ‖m.raw_onStates J d a b u‖ ≤ F) :
    ‖m.raw_fullPair J d P V t a b ξ (m.complete J d) -
      m.raw_fullPair J d P V t a b ξ (m.trimmed J d (m.v1LocalGate μ Z Δ ε))‖ ≤
      ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) * (32*F^2*A^2) *
        (4608*(20*(J+1:ℝ)^K*(m.B:ℝ)^(-(1:ℝ)/2)+(2:ℝ)^K*B/Q) +
          badEdgeGridError J V (edgeCodeCap K J P (m.H d)) Q (m.U d) ((P+1)^(K*(J+2)))) := by
  let good : PhysicalState K J → Prop := m.v1LocalGate μ Z Δ ε
  let cells (l : SourceList K J) := m.v1Cells P Q μ Z Δ ε l
  have hsmall := Law.v1Cells_small m hQ hB hcap hl Z Δ ε hΔ hΔsmall hε hm hB0 hcost
  have hV := fun i => (hl.positive i).le
  have hn := Law.actual_density_sum m hl
  refine (m.raw_fullPair_trimmed_grid_budget hd hQ hP hQH hUV (good:=good) hdis cells
    (by positivity) (fun l => m.v1Cells_subset P Q μ Z Δ ε l) hsmall
    (m.actual_v1_grid_cover hd hQ hP μ Z Δ ε) (fun _ hc => m.edgeTagProd_le_pow hP hdis hc)
    V hV hn t a b ξ hA0 hF0 hξ hF).trans ?_
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have h := m.edgeCode_count_cap (good:=good) hd hP
  unfold badEdgeGridError edgeCodeCap
  have h1 : 0 ≤ edgeRawMass J V := by unfold edgeRawMass; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) h1) (by positivity))
    (by positivity)



variable {K : ℕ} {C c E δ : ℝ}




theorem raw_eventually_v1_actual_delete (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ)
    (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a b ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      0 < d → m.disjoint → (∀ i p, p ∈ m.s i → p ≤ P) →
      (P:ℝ) ≤ exp (L^((1:ℝ)/5)) →
      (m.H d:ℝ) ≤ exp (C*L^((21:ℝ)/100)) →
      exp (c*L^((1:ℝ)/10)) ≤ (m.B:ℝ) →
      exp (δ*L) ≤ (m.U d:ℝ) → m.U d ≤ (m.N+1)/2 →
      Law m μ V → (∏ i,(V i)⁻¹) ≤ exp C → SpacingData 1 L Z Δ ε →
      (∀ i, ‖ξ i‖ ≤ 1) →
      (∀ u ∈ m.complete (marks 1 L) d, ‖m.raw_onStates (marks 1 L) d a b u‖ ≤ 4*L) →
      ‖m.raw_fullPair (marks 1 L) d P V α a b ξ (m.complete (marks 1 L) d) -
        m.raw_fullPair (marks 1 L) d P V α a b ξ
          (m.trimmed (marks 1 L) d (m.v1LocalGate μ Z Δ ε))‖ ≤ m.volume d * L^(-E) := by
  have hE' : 0 ≤ E+3 := by linarith
  filter_upwards [eventually_edge_sizes (θ:=1) (by norm_num) hC K,
    eventually_v1_grid_cap hC K, eventually_bad_ratio (θ:=1) (by norm_num) hE' K,
    eventually_v1_first_budget hc hE' K,
    exp_absorb (by norm_num : (0:ℝ)<1) (by positivity : 0<δ/2)
      (by norm_num : (0:ℝ)≤0) hE' 100,
    shrink_power (C := 5) (show (1:ℝ)/2 < 1 by norm_num) (show 0 < δ/2 by positivity),
    (tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).eventually_ge_atTop (log 40000),
    eventually_ge_atTop (1536:ℝ)] with L hs hcap hsecond hfirst herr hsmall hs' hL
  intro m d P α a b ξ μ V Z Δ ε hd hdis hBand hP hH hB hU hUV hLaw hTotal hSpace hξ hF
  let J := marks 1 L
  let Q := gridSize 1 L
  have hLp : 0 < L := by linarith
  obtain ⟨hq,hq',hq''⟩ := grid_size 1 L hLp
  obtain ⟨hh,hh',hj,hr,hp',ht'⟩ := hs P (m.H d) V hP (by simpa only [mul_one] using hH)
    hLaw.positive hTotal
  have hCapa := hcap m d P hd hH hp'
  obtain ⟨s,hsc⟩ := hSpace.scales
  have hΔ (i) : 0 < Δ i := by rw [(hsc i).2.2.2.1]; positivity
  have hε (i) : 0 < ε i := by rw [(hsc i).2.2.2.2]; positivity
  have hΔ' (i) : Δ i ≤ 1/4 := by
    rw [(hsc i).2.2.2.1,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    have he : (40000:ℝ) ≤ exp (s i) :=
      (log_le_iff_le_exp (by norm_num)).mp (hs'.trans (hsc i).1)
    linarith
  have hr' : 0 ≤ badRatio K J 1 L := by unfold badRatio; positivity
  obtain ⟨h32,hfirst'⟩ := hfirst m.B hB
  have hPair := m.raw_v1LocalGate_pair_bound (J := J) hd hq hBand hh hUV hdis h32 hCapa
    μ V hLaw Z Δ ε hΔ hΔ' hε (hSpace.key_cap hBand hLp ht' hq' hp')
    (mul_nonneg hr' (Nat.cast_nonneg Q)) (hSpace.cost hLp J Q) α a b ξ
    (by norm_num : (0:ℝ)≤1) (by linarith : 0≤4*L) (fun i _ => hξ i) hF
  rw [rpow_one] at hsmall
  rw [rpow_one,rpow_zero,mul_one] at herr
  have hErr := (edge_error_bound (by positivity) hU hh' hj hr hp' hq'' hsmall).trans herr
  have hz : (0:ℝ) < Q := Nat.cast_pos.mpr hq
  have hSec : 4608*((2:ℝ)^K*(badRatio K J 1 L*Q)/Q) ≤ L^(-(E+3)) := by
    rw [← mul_assoc,mul_div_cancel_right₀ _ hz.ne']
    exact hsecond
  have hCut : 4608*(20*(J+1:ℝ)^K*(m.B:ℝ)^(-(1:ℝ)/2)+
      (2:ℝ)^K*(badRatio K J 1 L*Q)/Q) ≤ 2*L^(-(E+3)) := by
    dsimp only [J] at *
    linarith only [hSec,hfirst']
  apply hPair.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hCut hErr) (by positivity)).trans
  change m.volume d * _ * _ ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold volume; positivity)
  calc
    _ = 1536*L^2*L^(-(E+3)) := by ring
    _ ≤ L*L^2*L^(-(E+3)) := by gcongr
    _ = _ := by
      rw [← pow_succ',← rpow_natCast,← rpow_add hLp]
      push_cast
      ring_nf



end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J : ℕ} (m : MarkBox K)
variable {m : MarkBox K} {θ E v C δ L A : ℝ}
theorem trimmed (hEnergy : Energy K C v A (E+4)) (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a b ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      m.BandData (1:ℝ) L C v P μ V Z Δ ε → Geometry m L C d → SpacingData (1:ℝ) L Z Δ ε → Frequency m L A α →
      (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) → (∀ i, ‖ξ i‖ ≤ 1) →
      ‖m.raw_fullPair (marks (1:ℝ) L) d P V α a b ξ
        (m.trimmed (marks (1:ℝ) L) d (m.v1LocalGate μ Z Δ ε))‖ ≤ m.volume d * L^(-E) := by
  filter_upwards [hEnergy,
    eventually_segment_scale (K := K) (by norm_num : (0:ℝ)<1) hc,eventually_ge_atTop (1536:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with L he' hs hL hlog
  intro m d P α a b ξ μ V Z Δ ε hB hG hD hF ha hb hξ
  let R := ⌈L^((1:ℝ)/2)/2⌉₊
  let g : PhysicalState K (marks (1:ℝ) L) → Prop := m.v1LocalGate μ Z Δ ε
  have hen := he' m d P α ξ μ V Z Δ ε hB hG hD hF hξ
  obtain ⟨hs',hr⟩ := hs m d (by simpa only [mul_one] using hG.step)
  have hV := fun i => (hB.law.positive i).le
  have hp := m.raw_enlarged_pair_trace hG.pos hr hB.bound V hV hB.law.sum_div α a b ξ ha hb g
  rw [m.raw_fullPair_enlargedTrimmed_eq_trimmed hB.disj] at hp
  have hn := m.hN
  have hu := m.hU hG.pos
  have hv' : 0 < (m.N+1)/2 := by omega
  have hlo := log_pos (show (1:ℝ)<(m.N:ℝ)+1 by
    have h : (0:ℝ) < m.N := by exact_mod_cast (show 0 < m.N by omega)
    linarith)
  have hA : 0 < m.energyBudget d := by unfold energyBudget; positivity
  have hF' : 0 ≤ m.enlargedEnergy (marks (1:ℝ) L) d P R V α ξ g :=
    sum_nonneg fun _ _ => D7.energy_nonneg _ _ _ (fun _ _ => weight_nonneg _ hV)
  have hr' : (0:ℝ)<R := by exact_mod_cast (show 0<R by unfold R; omega)
  have hsf := segment_factor (E:=E+4) (H := log ((m.N:ℝ)+1)) hlog hs' (by positivity)
    (by unfold volume; positivity : 0 ≤ m.volume d) hen
  have heq : 32*m.volume d*log ((m.N:ℝ)+1)^2 = m.energyBudget d := by
    unfold volume energyBudget; ring
  rw [heq] at hsf
  apply (power_interp hA (by positivity) hF' hr' hp hsf).trans
  simpa only [add_sub_cancel_right] using pair_budget (E := E+4) (d := d) hL hG.small

theorem slice (hEnergy : Energy K C v A (E+1+4)) (hc : 0 ≤ C) (he : 0 ≤ E) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a b ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      m.BandData (1:ℝ) L C v P μ V Z Δ ε → Geometry m L C d → SpacingData (1:ℝ) L Z Δ ε →
      Frequency m L A α → (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) → (∀ i, ‖ξ i‖ ≤ 1) →
      ‖m.raw_slicePair (marks (1:ℝ) L) d V α a b ξ‖ ≤ m.volume d * L^(-E) := by
  have he' : 0 ≤ E+1 := by linarith
  filter_upwards [trimmed hEnergy hc,raw_eventually_v1_actual_delete hc
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/5) he' K,
    eventually_ge_atTop (2:ℝ)] with L hh hg hl
  intro m d P α a b ξ μ V Z Δ ε hB hG hD hF ha hb hξ
  have hcut := hh m d P α a b ξ μ V Z Δ ε hB hG hD hF ha hb hξ
  have hp : 0 < L := by linarith
  have huv : m.U d ≤ (m.N+1)/2 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp (by positivity))).trans
      (hG.gap.trans m.height_round.2)
  have hF' := log_height_bound (by linarith : 1 ≤ L) hG.small
  have herr := hg m d P α a b ξ μ V Z Δ ε hG.pos hB.disj hB.bound hB.sharp hG.step
    hG.lower hG.broad huv hB.law hB.total hD hξ
    (fun u _ => (m.raw_endpoint_bound a b ha hb u.1).trans hF')
  rw [m.raw_slicePair_complete hB.disj hB.bound]
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add herr hcut).trans
  rw [← mul_add,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by unfold volume; positivity)
  apply (mul_le_mul_of_nonneg_right hl (rpow_nonneg (by linarith : 0 ≤ L) (-(E+1)))).trans
  conv_lhs => lhs; rw [← rpow_one L]
  rw [← rpow_add (by linarith : 0 < L),show 1+ -(E+1) = -E by ring]

end
end SmoothPred.TransitionMarkFibre.MarkBox.VZone

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J : ℕ} (m : MarkBox K)
variable {m : MarkBox K} {θ E v C δ L A : ℝ}
def PairBudgetV (K : ℕ) (A L : ℝ) : Prop :=
  ∀ (x : ℕ) (e : Fin K → ℕ) (m : MarkBox K) (α : ℝ) (a b : ℕ → ℂ),
    0 < x → L = log (x:ℝ) → CanonicalV L e → m.s = labelDV L e →
    m.B ≤ limitPV L^K → typeIIOffDiagonalBox (vaughanCut x) x (ratioD L) m.M m.N →
    m.M ≤ m.N → exp ((1/2)*L^kappaDV) ≤ m.B → Frequency m L A α → (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    ‖raw_boxPair m.κ m.x m.M m.N α a b (fun _ => 1) m.s m.r (VdV L e)
      (marks thetaDV L) m.A‖ ≤ (m.B:ℝ)*x*L^(-(70:ℝ))

theorem eventually_pair_budgetV (hE : Energy K (constD K) loD A 85) : ∀ᶠ L : ℝ in atTop, PairBudgetV K A L := by
  filter_upwards [eventually_profileV K,slice (K:=K) (v:=loD) (A:=A) (E:=80) (by norm_num; exact hE) (constD_pos K).le (by norm_num)]
      with L h hsl
  intro x e m α a b hx hl he hs hb hbox ho hlo hf ha hbb
  have hp := h.pos
  obtain ⟨hB,hD⟩ := he.data hs
  have hH := fun j (hj : j ∈ m.occupied (marks thetaDV L)) =>
    step_boundV h.one hb hB.bound hj
  have hc : ((m.occupied (marks thetaDV L)).card:ℝ) ≤ 2*L := by
    apply h.card
    intro j hj
    apply le_trans _ (hH j hj)
    have h1 : 1 ≤ m.B := le_of_lt m.hB
    exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans
      (Nat.le_mul_of_pos_right _ h1))
  rw [m.raw_boxPair_decomp]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ m.occupied (marks thetaDV L), (m.B:ℝ)*(8*x)*L^(-(80:ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hd : 0 < (2:ℕ)^j := by positivity
      have hg := h.graph hx hl hbox ho hd (hH j hj) hlo
      have hu := hsl m (2^j) (limitPV L) α a b (fun _ => 1) _ _ _ _ _ hB hg hD hf ha hbb
        (by simp)
      have hv := hu.trans (mul_le_mul_of_nonneg_right (m.volume_le hd hbox.2.2.2.1)
        (by positivity))
      rw [norm_mul,norm_inv,Complex.norm_natCast]
      apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ((↑(2^j:ℕ)):ℝ)⁻¹)).trans
      rw [mul_assoc (↑(2^j:ℕ):ℝ),mul_assoc (↑(2^j:ℕ):ℝ),inv_mul_cancel_left₀
        (by positivity : (↑(2^j:ℕ):ℝ) ≠ 0)]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
        (cost_pair h.large (by positivity) (by positivity))


end
end SmoothPred.TransitionMarkFibre.MarkBox.VZone

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J : ℕ} (m : MarkBox K)
variable {m : MarkBox K} {θ E v C δ L A : ℝ}
structure BucketV (A : Finset ℕ) (j K : ℕ) (L : ℝ) : Prop where
  large : (1:ℕ) < 2^j
  base : exp ((1/2)*L^kappaDV) ≤ ((2^j:ℕ):ℝ)
  upper : 2^j ≤ limitPV L^K
  mark : ∀ u ∈ bucketD A j, 2^j ≤ u ∧ u < 2*2^j

variable {x : ℕ} {T : Finset ℕ}



theorem ProfileV.buckets (h : ProfileV K L) (hk : 1 ≤ K) (hl : L = log (x:ℝ))
    (e : Fin K ≃ ↥T) (he : CanonicalV L (indicesD e)) :
    let A := markingProducts (localBands kappaDV x) T
    ((levelsD A).card:ℝ) ≤ 2*L ∧ ∀ j ∈ levelsD A, BucketV A j K L := by
  let A := markingProducts (localBands kappaDV x) T
  obtain ⟨r,hr⟩ := indexed_reps (localBands kappaDV x) T A e (Subset.refl _)
  have hu : ∀ u ∈ A, 8 ≤ u ∧ u ≤ limitPV L^K := by
    intro u hm
    obtain ⟨hp,heq⟩ := hr u hm
    have hh : ∀ i, r u i ∈ labelDV L (indicesD e) i := by rw [hl]; exact hp
    have hl' : ∀ i, 8 ≤ r u i := by
      intro i
      have h1 := h.low.trans (he.scaled i _ (hh i)).1
      exact_mod_cast h1
    rw [← heq]
    constructor
    · let i : Fin K := ⟨0,hk⟩
      exact (hl' i).trans (Nat.le_of_dvd (prod_pos fun j _ =>
        (by decide : 0 < 8).trans_le (hl' j)) (dvd_prod_of_mem _ (mem_univ i)))
    · calc
        _ ≤ ∏ _i : Fin K, limitPV L := Finset.prod_le_prod fun i _ => he.cap i _ (hh i)
        _ = _ := by simp
  have hd : ∀ u ∈ A, 2^Nat.log 2 u ≤ u ∧ u < 2*2^Nat.log 2 u := by
    intro u hu'
    have h8 := (hu u hu').1
    exact ⟨Nat.pow_log_le_self _ (by omega),by simpa only [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) u⟩
  have hbk : ∀ j ∈ levelsD A, BucketV A j K L := by
    intro j hj
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hj
    obtain ⟨h8,hup⟩ := hu u hu'
    obtain ⟨hlb,hubb⟩ := hd u hu'
    obtain ⟨hp,heq⟩ := hr u hu'
    have hh : ∀ i, r u i ∈ labelDV L (indicesD e) i := by rw [hl]; exact hp
    let i : Fin K := ⟨0,hk⟩
    have hrp : r u i ≤ u := Nat.le_of_dvd (by omega) (by
      exact (dvd_prod_of_mem (r u) (mem_univ i)).trans (dvd_of_eq heq))
    have ht : exp (L^kappaDV) ≤ (u:ℝ) := (he.scaled i _ (hh i)).1.trans (Nat.cast_le.mpr hrp)
    have ht' : exp ((1/2)*L^kappaDV)*2 ≤ exp (L^kappaDV) := by
      conv_lhs => rhs; rw [← exp_log (by norm_num : (0:ℝ)<2)]
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith [h.base])
    have hm : (u:ℝ) < 2*((2^Nat.log 2 u:ℕ):ℝ) := by exact_mod_cast hubb
    refine ⟨by omega,by linarith,hlb.trans hup,?_⟩
    intro v hv
    obtain ⟨hm,heq⟩ := mem_filter.mp hv
    rw [← heq]
    exact hd v hm
  refine ⟨h.card ?_,hbk⟩
  intro j hj
  have hh := (hbk j hj).upper
  exact (Nat.cast_le.mpr (hh.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))).trans
    (mark_upperV K h.one)


end
end SmoothPred.TransitionMarkFibre.MarkBox.VZone

end


section
namespace SmoothPred.TransitionMarkFibre.VRawPadCost

open Finset Filter Real SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section

private theorem log75_decay :
    Tendsto (fun x : ℕ => (Real.log (x:ℝ))^75 *
      Real.exp (- (Real.log (x:ℝ))^(1/10:ℝ))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (750:ℝ) 1 zero_lt_one).comp
    (tendsto_bandWidth_atTop (κ:=1/10) (by norm_num))
  apply ht.congr'
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (0:ℝ)] with x hl
  change 0≤Real.log (x:ℝ) at hl
  change (bandWidth (1/10) x)^(750:ℝ)*Real.exp (-1*bandWidth (1/10) x)=_
  have hp : (bandWidth (1/10) x)^(750:ℝ) = (Real.log (x:ℝ))^75 := by
    unfold bandWidth
    rw [← Real.rpow_mul hl, show (1/10:ℝ)*750=(75:ℕ) by norm_num, Real.rpow_natCast]
  rw [hp,neg_one_mul]
  rfl

private theorem pad_H_window {x B : ℕ} (hB : 1≤B) (h4 : (2*B)^4≤x) :
    let H := 8*x/B+1
    let U := 2*B
    let X := U*H+1
    X^3≤H^4 ∧ 8*x≤B*H ∧ B*H≤9*x := by
  dsimp only
  let H := 8*x/B+1
  let U := 2*B
  let X := U*H+1
  have hb : 0<B := hB
  have hx : B≤x := calc
    _ ≤ 2*B := by omega
    _ ≤ (2*B)^4 := le_self_pow₀ (by omega) (by decide)
    _ ≤ _ := h4
  have hBH : B*H= B*(8*x/B)+B := by dsimp [H]; ring
  have hl : 8*x≤B*H := by
    have hd := Nat.mod_add_div (8*x) B
    have hz := Nat.mod_lt (8*x) hb
    rw [hBH]
    omega
  have hu : B*H≤9*x := by
    rw [hBH,mul_comm B (8*x/B)]
    nlinarith only [Nat.div_mul_le_self (8*x) B,hx]
  have hX : X≤3*(B*H) := by
    have hh : 1≤B*H := Nat.mul_pos hb (show 0<H from Nat.succ_pos _)
    dsimp [X,U]
    nlinarith
  have hH : 27*B^3≤H := by
    apply Nat.le_of_mul_le_mul_left _ hb
    nlinarith only [hl,h4]
  refine ⟨?_,hl,hu⟩
  calc
    _ ≤ (3*(B*H))^3 := Nat.pow_le_pow_left hX 3
    _ = (27*B^3)*H^3 := by ring
    _ ≤ H*H^3 := Nat.mul_le_mul_right _ hH
    _ = _ := by ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem eventually_raw_pad_cost (K : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ B : ℕ, 1≤B → (2*B)^4≤x →
      let H := 8*x/B+1
      let U := 2*B
      let X := U*H+1
      let L := Real.log (x:ℝ)
      let J := marks (1) L
      let W := (Real.log 2/2)⁻¹ * Real.exp (-(L^(1/10:ℝ)))
      X^3≤H^4 ∧ 8*x≤B*H ∧ B*H≤9*x ∧
        (U:ℝ)^2*((K:ℝ)*W+padAllowance (Fin K) J W)*costFactor H H 1
          ≤ (B:ℝ)*x*L^(-(70:ℝ)) := by
  let C := 31104 * (K:ℝ) * (Real.log 2/2)⁻¹
  have hC : 0≤C := by
    have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold C
    positivity
  have hlim : Tendsto (fun x : ℕ => C*((Real.log (x:ℝ))^75 *
      Real.exp (-(Real.log (x:ℝ))^(1/10:ℝ)))) atTop (𝓝 0) := by
    have h := tendsto_const_nhds.mul log75_decay (a:=C)
    simpa only [mul_zero] using h
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim (gt_mem_nhds (by norm_num : (0:ℝ)<1)), hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (9:ℕ)] with x hxexp hxlog hx B hB h4
  dsimp only
  let H := 8*x/B+1
  let L := Real.log (x:ℝ)
  let J := marks (1) L
  let W := (Real.log 2/2)⁻¹ * Real.exp (-(L^(1/10:ℝ)))
  obtain ⟨hx3,hlo,hhi⟩ := pad_H_window hB h4
  refine ⟨hx3,hlo,hhi,?_⟩
  have hL : 1≤L := hxlog
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hH : 0<(H:ℝ) := by exact_mod_cast (show 0<H from Nat.succ_pos _)
  have hlogH : Real.log (H:ℝ)≤2*L := by
    have hHC : H≤9*x := (by
      calc H=1*H := (one_mul _).symm
           _≤B*H := Nat.mul_le_mul_right _ hB
           _≤9*x := hhi)
    have hh : (H:ℝ)≤(x:ℝ)^2 := by exact_mod_cast
      (hHC.trans (by nlinarith : 9*x≤x^2))
    have ht := Real.log_le_log hH hh
    rwa [Real.log_pow] at ht
  have hJ : (J:ℝ)≤L := by
    unfold J marks
    exact (Nat.floor_le (Real.rpow_nonneg hL0.le _)).trans
      (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hL
        (by norm_num : (1:ℝ)/100≤1)))
  have hhamb : 0 ≤ ∑ d ∈ Icc 1 H, (1:ℝ)/(d:ℝ) := sum_nonneg (fun _ _ => by positivity)
  have hham : (∑ d ∈ Icc 1 H, (1:ℝ)/(d:ℝ)) ≤ 3*L :=
    (D8.harmonic_bound H).trans (by linarith)
  have hW : 0≤W := by
    have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold W
    positivity
  have hchoose : (J.choose 2:ℝ)≤L^2 :=
    (show (J.choose 2:ℝ)≤(J:ℝ)^2 by exact_mod_cast Nat.choose_le_pow J 2).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2)
  have hcK : 0≤(K:ℝ) := Nat.cast_nonneg _
  have hpad : (K:ℝ)*W+padAllowance (Fin K) J W≤4*(K:ℝ)*W*L^2 := by
    unfold padAllowance
    rw [Fintype.card_fin]
    have hLsq : L≤L^2 := le_self_pow₀ hL (by decide)
    have h₁ := mul_le_mul_of_nonneg_right hchoose hW
    have h₂ := mul_le_mul_of_nonneg_right hJ hW
    have h₃ := mul_le_mul_of_nonneg_right hLsq hW
    have h₄ := mul_le_mul_of_nonneg_right hL hW
    nlinarith only [h₁,h₂,h₃,h₄,
       mul_le_mul_of_nonneg_left (show W+(J.choose 2:ℝ)*W+(J:ℝ)*(2*W)≤4*W*L^2 by linarith) hcK]
  have hcost : costFactor H H 1≤216*(H:ℝ)*L^3 := by
    unfold costFactor
    have he := pow_le_pow_left₀ hhamb hham 3
    nlinarith only [mul_le_mul_of_nonneg_left he hH.le]
  have hbhR : (B:ℝ)*H≤9*(x:ℝ) := by exact_mod_cast hhi
  change ((2*B:ℕ):ℝ)^2*((K:ℝ)*W+padAllowance (Fin K) J W)*costFactor H H 1
    ≤ (B:ℝ)*(x:ℝ)*L^(-(70:ℝ))
  push_cast
  have hpad0 : 0≤(K:ℝ)*W+padAllowance (Fin K) J W := by unfold padAllowance; positivity
  have hc0 : 0 ≤ costFactor H H 1 := by unfold costFactor; positivity
  calc
    _ ≤ ((2:ℝ)*B)^2*(4*(K:ℝ)*W*L^2)*(216*(H:ℝ)*L^3) := by gcongr
    _ = (B:ℝ)*((B:ℝ)*H)*(3456*(K:ℝ)*W*L^5) := by ring
    _ ≤ (B:ℝ)*(9*(x:ℝ))*(3456*(K:ℝ)*W*L^5) := by gcongr
    _ = (B:ℝ)*(x:ℝ)*((C*(L^75*Real.exp (-(L^(1/10:ℝ)))))*L^(-(70:ℝ))) := by
      unfold W C
      rw [Real.rpow_neg hL0.le,show (70:ℝ)=((70:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      field_simp
      ring
    _ ≤ _ := by
      change C*(L^75*Real.exp (-(L^(1/10:ℝ))))<1 at hxexp
      have hxsmall := hxexp.le
      have hmul := mul_le_mul_of_nonneg_right hxsmall
        (Real.rpow_nonneg hL0.le (-(70:ℝ)))
      rw [one_mul] at hmul
      exact mul_le_mul_of_nonneg_left hmul (by positivity)


end
end SmoothPred.TransitionMarkFibre.VRawPadCost

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J : ℕ} (m : MarkBox K)
variable {m : MarkBox K} {θ E v C δ L A : ℝ}
theorem frequency {x Y : ℕ} {α : ℝ} (hx : 0 < x)
    (h : TransitionZone A Y x α) (h₁ : x ≤ m.M*m.N) (h₂ : m.M*m.N ≤ 8*x) :
    Frequency m (log (x:ℝ)) A α := by
  obtain ⟨a,q,t,hq,hg,hq',_,_,heq,ht,hs⟩ := h.2
  have hxp : (0:ℝ) < x := by positivity
  have hβ : |t/x| * (x:ℝ) = |t| := by rw [abs_div, abs_of_pos hxp,div_mul_cancel₀ _ hxp.ne']
  have hu : |t/x| * (m.M:ℝ)*m.N ≤ |t/x| * (8*x) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast h₂) (abs_nonneg _)
  have hl : |t| ≤ |t/x| * (m.M:ℝ)*m.N := by
    rw [← hβ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) (abs_nonneg _)
  exact ⟨a,q,t/x,hq,hg,hq',heq,by linarith,hs.trans_le (max_le_max le_rfl hl)⟩

set_option maxHeartbeats 1200000 in
theorem eventually_buckets (hk : 1 ≤ K) {A₀ : ℝ} (hr : Energy K (constD K) loD A₀ 85) (I T : Finset ℕ)
    (e : Fin K ≃ ↥T) (he : StrictMono (indicesD e)) (η : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (Y M N : ℕ) (t : ℝ) (a b : ℕ → ℂ),
      let L := log (x:ℝ)
      let A := markingProducts (localBands kappaDV x) T
      TransitionZone A₀ Y x t → typeIIOffDiagonalBox (vaughanCut x) x (ratioD L) M N →
      M ≤ N → (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
      ((levelsD A).card:ℝ) ≤ 2*L ∧ ∀ j ∈ levelsD A,
        ‖rawPiece kappaDV x Y M N I T (bucketD A j) η t a b‖ ≤
          (x:ℝ)*(1+|CI Y η|)*L^(-(22:ℝ)) := by
  have hlim : Tendsto (fun x : ℕ => log (x:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),hlim.eventually (eventually_profileV K),
    hlim.eventually (eventually_canonicalV _ he),hlim.eventually (eventually_pair_budgetV hr),
    VRawPadCost.eventually_raw_pad_cost K] with x hx h hcan hpair hcost
  intro Y M N t a b L A hf hbox ho ha hb
  obtain ⟨hc,hbk⟩ := h.buckets hk rfl e hcan
  refine ⟨hc,?_⟩
  intro j hj
  let B := (2:ℕ)^j
  let S := bucketD A j
  let H := 8*x/B+1
  let U := 2*B
  let X := U*H+1
  let E := indicesD e
  let V := VdV L E
  let μ := μdV L E
  let J := marks thetaDV L
  let W := massWV L
  have hS : S ⊆ markingProducts (localBands kappaDV x) T := filter_subset _ _
  have hB := (hbk j hj).large
  have hBp : 0 < B := Nat.zero_lt_of_lt hB
  obtain ⟨hcut,hpow⟩ := h.bucket hx rfl (hbk j hj).upper
  obtain ⟨hx3,hbh,h9,herr⟩ := hcost B hBp hpow
  have hu : ∀ u ∈ S, B ≤ u ∧ u ≤ U := fun u hm =>
    ⟨((hbk j hj).mark u hm).1,((hbk j hj).mark u hm).2.le⟩
  have hw : 0 ≤ W := mul_nonneg (inv_nonneg.mpr loD_pos.le) (exp_pos _).le
  have hH : M*N ≤ B*H+1 := (hbox.2.2.2.1.trans hbh).trans (Nat.le_succ _)
  obtain ⟨r,hrep,hcs⟩ := raw_mark_bound (x := x) (Y := Y) (M := M) (N := N)
    kappaDV I T S η t a b J e μ V hx ha hb hcan.prime hS hcan.nn hcan.prob
    hcan.den hw hcan.small (B := B) (H := H) (U := U) (D := H) (X := X)
    hBp hu le_rfl hx3 le_rfl hH
  have hp : ∀ i p, p ∈ labelDV L E i → p ≤ roughCut kappaDV x := by
    intro i p hmem
    apply (hcan.cap i p hmem).trans
    exact (Nat.le_floor_iff (exp_pos _).le).mpr h.roughP
  let m : MarkBox K := ⟨kappaDV,x,M,N,B,labelDV L E,r,S,hx,(h.minM hx rfl hbox.1).2,
    (h.minM hx rfl hbox.2.1).2,hB,hcut,fun i p hm => hcan.prime.prime (E i) p hm,
    hp,(hbk j hj).mark,hrep⟩
  have hrp := hpair x E m t a b hx rfl hcan rfl (hbk j hj).upper hbox ho (hbk j hj).base
    (frequency hx hf hbox.2.2.1 hbox.2.2.2.1) ha hb
  have h9' : (B:ℝ)*H ≤ 9*x := by exact_mod_cast h9
  exact scalar_bucket h.large (Nat.cast_nonneg x) (Nat.cast_nonneg B)
    (Nat.cast_nonneg H) (by positivity) hcan.lower h9' hcs hrp herr


end
end SmoothPred.TransitionMarkFibre.MarkBox.VZone

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J : ℕ} (m : MarkBox K)
variable {m : MarkBox K} {θ E v C δ L A : ℝ}
def OrderedTransition (η A : ℝ) (K : ℕ) :=
  ∀ N : ℕ, K ≤ N → ∀ T ∈ (range N).powersetCard K,
    ∀ᶠ x : ℕ in atTop, ∀ Y : ℕ, x ≤ Y → ∀ t : ℝ, TransitionZone A Y x t → ∀ M L : ℕ,
    typeIIOffDiagonalBox (vaughanCut x) x (Real.exp ((Real.log (x:ℝ)) ^ (77/100:ℝ))) M L →
    M ≤ L → ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
    ‖rawPiece (1/10) x Y M L (range N) T (markingProducts (localBands (1/10) x) T) η t a b‖ ≤
      (x:ℝ) * (1+|CI Y η|) * (Real.log (x:ℝ)) ^ (-(20:ℝ))
theorem ordered_transition (hk : 1 ≤ K) (hr : Energy K (constD K) loD A 85) (η : ℝ) : OrderedTransition η A K := by
  intro n _ T ht
  have hcard := (mem_powersetCard.mp ht).2
  let e : Fin K ≃o ↥T := T.orderIsoOfFin hcard
  have he : StrictMono (indicesD e.toEquiv) := fun _ _ h => e.strictMono h
  have hlim : Tendsto (fun x : ℕ => log (x:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_buckets hk hr (range n) T e.toEquiv he η,
    eventually_ge_atTop (1:ℕ),hlim.eventually_ge_atTop 100] with x hh hx hL
  intro Y _ t ht M N hbox ho a b ha hb
  let L := log (x:ℝ)
  let S := markingProducts (localBands kappaDV x) T
  have h0 : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ)<100) hL
  obtain ⟨hc,hj⟩ := hh Y M N t a b ht hbox ho ha hb
  rw [raw_piece_decomp]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hj).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    (scalar_sum hL (by positivity) (by positivity))

theorem rectSmall_of_orderedTransition {η A : ℝ} {K : ℕ} (hK : 1≤K) (h : OrderedTransition η A K) :
    RectSmall η (1/10) K (TransitionZone A) (77/100) := by
  intro N hN T hT ε hε
  obtain ⟨C,hC,hcenter⟩ := center_factor_bounded η
  have hTsub := (mem_powersetCard.mp hT).1
  have hTne : T.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hT).2]; omega)
  have hmarks : ∀ᶠ x : ℕ in atTop, ∀ d ∈ markingProducts (localBands (1/10) x) T, 8≤d := by
    filter_upwards [eventually_markingProducts_bounds (κ:=1/10) (by norm_num) (by norm_num) N
      (ε:=1) (by norm_num),
      (tendsto_bandWidth_atTop (κ:=1/10) (by norm_num)).eventually_ge_atTop (Real.log 8)]
      with x h₁ h₂
    intro d hd
    have he := (Real.exp_le_exp.mpr h₂).trans_lt (h₁ T hTsub hTne d hd).1
    rw [Real.exp_log (by norm_num)] at he
    exact_mod_cast he.le
  filter_upwards [eventually_block_start (h N hN T hT),
    eventually_block_start hmarks, eventually_ge_atTop (4:ℕ), eventually_block_start
      (eventually_ordered_budget ε C hε hC.le)] with Y hO hM hYfour hBud
  intro x X hblock hxX t ht M L hMX hLX hBox a b ha hb
  have hx : 1≤x := (show (1:ℕ)≤2 by decide).trans hblock.two
  have hCent := hcenter Y hYfour
  have hX : 1≤X := hx.trans hblock.le
  have hy : x≤Y := hblock.le.trans hblock.end_le
  let I := range N
  let S := markingProducts (localBands (1/10) x) T
  let u := mobiusEnd a
  let v := tailEnd x X b
  have hu : ∀ m, ‖u m‖≤1 := mobiusEnd_bound a ha
  have hv : ∀ n, ‖v n‖≤1 := tailEnd_bound x X b hb hX
  have hRaw :
      ‖rawPiece (1/10) x Y M L I T S η t u v‖ ≤
        (x:ℝ)*(1+|CI Y η|)*(Real.log (x:ℝ))^(-(20:ℝ)) := by
    by_cases hm : M≤L
    · exact hO x X hblock Y hy t ht M L hBox hm u v hu hv
    · rw [rawPiece_swap]
      exact hO x X hblock Y hy t ht L M (offBox_swap hBox) (by omega) v u hv hu
  rw [rect_eq_full_piece (1/10) I T η t a b hx hy hBox.2.2.2.1 (hM x X hblock),
    rectanglePiece_eq_scaled_raw (1/10) I T S η t a b hLX hX,
    norm_mul,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by have := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast hX); positivity)]
  have hl : 0≤Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  calc
    _ ≤ (1+Real.log (X:ℝ))*((x:ℝ)*(1+|CI Y η|)*(Real.log (x:ℝ))^(-(20:ℝ))) :=
      mul_le_mul_of_nonneg_left hRaw (by positivity)
    _ ≤ (1+Real.log (X:ℝ))*((x:ℝ)*C*(Real.log (x:ℝ))^(-(20:ℝ))) := by gcongr
    _ = (x:ℝ)*((1+Real.log (X:ℝ))*C*(Real.log (x:ℝ))^(-(20:ℝ))) := by ring
    _ ≤ _ := by
      convert (mul_le_mul_of_nonneg_left (hBud x X hblock X hblock.le hblock.upper)
        (Nat.cast_nonneg x)) using 1 <;> ring

theorem rect_transition (hk : 1 ≤ K) (hr : Energy K (constD K) loD A 85) (η : ℝ) :
    RectSmall η (1/10) K (TransitionZone A) (77/100) :=
  rectSmall_of_orderedTransition hk (ordered_transition hk hr η)

end
end SmoothPred.TransitionMarkFibre.MarkBox.VZone

end


section
namespace SmoothPred.Assembly
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Filter Finset SmoothPred.D6 SmoothPred.D5




theorem exactGoal_of_majorLong_and_emptyMiddle
    (hMajor : ∀ η ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ A : ℝ in atTop,
      ∃ K : ℕ, 1≤K ∧ MarkedSmall η (1/10) K (MajorZone A) roughVaughanLong)
    (hTransition : ∃ K : ℕ, 1 ≤ K ∧ 174 < d6ReuseExponent 1 K ∧
      ∀ᶠ A : ℝ in atTop, EmptyMiddleBound K (constD K) loD A 87) :
    ExactGoal := by
  unfold ExactGoal
  apply frozen_of_weights_and_mangoldt weightEstimate
  intro η hη
  obtain ⟨B,hB,hb⟩ := exists_minorIReady
  obtain ⟨KT,hKT,hR,hT⟩ := hTransition
  obtain ⟨A,⟨hKM,hmid⟩,hBA⟩ :=
    (((hMajor η hη).and hT).and (eventually_ge_atTop B)).exists
  have hready := minor_ready_mono hb hBA
  have hA := hB.trans hBA
  obtain ⟨KM,hKM,hM⟩ := hKM
  have hEnergy := energy_of_emptyMiddle (constD_pos KT).le loD_pos
    (by norm_num : (0:ℝ)≤85) (by linarith : 2*((85:ℝ)+2)<d6ReuseExponent 1 KT)
    (A:=A) (by norm_num; exact hmid)
  have hTrans := rect_transition hKT hEnergy η
  obtain ⟨KD,hKD,hD⟩ := deep_exists
  have hI := majorI_markedSmall (K:=KM) (η:=η) (κ:=1/10)
    hA (by norm_num) (by norm_num) hKM hη.1
  have hME : MarkedEstimates η (1/10) KM (MajorZone A) := ⟨hI.1,hI.2,hM⟩
  have hTE := markedEstimates_transition_of_farBoxes hready (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hKT (far_box_of_rect hTrans)
  have hDE := markedEstimates_deep_of_farBoxes hready (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hKD (far_box_of_rect (hD η A))
  exact uniform_of_marked_estimates hA (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) hME hTE hDE

theorem exists_transition_rank : ∃ K : ℕ, 1 ≤ K ∧ 174 < d6ReuseExponent 1 K := by
  obtain ⟨K,hk,hh⟩ := d6_fixed_K_exists (E:=42) (by norm_num : (0:ℝ)<1)
  exact ⟨K,hk,by linarith⟩


end SmoothPred.Assembly

end


section
open Finset Set Real Filter
open scoped BigOperators Classical Topology Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V2.PhaseBV SmoothPred.V2.Count
open SmoothPred.V4 SmoothPred.V4.Actual
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

def ChartDecay (K : ℕ) (C v e f g R : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P q : ℕ) [NeZero q]
      (a : ℤ) (β : ℝ) (ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (ν : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
    m.BandData 1 L C v P μ ν Z Δ ε → Geometry m L C d → SpacingData 1 L Z Δ ε →
    Int.gcd a (q:ℤ)=1 → (q:ℝ) ≤ exp (L^(1/20:ℝ)) →
    |β| * (m.M:ℝ)*m.N ≤ 16*exp (L^(1/20:ℝ)) →
    (∀ i, ‖ξ i‖ ≤ 1) →
    ∀ s ∈ Icc (1:ℝ) 16, ∀ t ∈ Icc (1:ℝ) 2, ∀ ρ ∈ Icc (0:ℝ) 1,
      ∀ γ : DetOneRows (ZMod q), ∀ D (S T : Finset (Repeat.Node (Fin K))),
        ChartEnvelope m d D (coordRadius (d6PathLength 1 L) (m.H d)) q ρ S T →
        ∀ F : Repeat.Node (Fin K)→ℂ,
        V5.energy S (V5.applyKernel T
          (enlargedNumerical D ν (transitionRawPhase D d β (m.U d:ℝ) m.height s t ρ a ξ γ)) F) ≤
          (R*((q:ℝ)^(-e)*(1+|transitionOscillation m d D β s t|)^(-f)+(m.B:ℝ)^(-g))*
           (1+log (2+(m.B:ℝ)^(1/300:ℝ))))^2 * V5.energy T F

theorem chart_of_decay {K : ℕ} {C v e f g R E A : ℝ} (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hA : (E+2)/min e f ≤ A) (h : ChartDecay K C v e f g R) :
    ChartAnalytic K C v A E := by
  filter_upwards [h,eventually_geometry_budget he hf hg hR hE hA C] with L hdec hnum
  intro m d P q iq a β ξ μ ν Z Δ ε hBand hG hSpace hGcd hq hβ hMinor hξ s hs t ht ρ hρ γ D S T env F
  have hscale := (transitionOscillation_scale m hG.pos ⟨env.dLo,env.dHi⟩ β s t hs ht).1
  have hcap := (hnum m q β _ hG (NeZero.pos q) hscale hMinor).2
  have hlog := Real.log_nonneg
    (show 1 ≤ 2+(m.B:ℝ)^(1/300:ℝ) by linarith [rpow_nonneg (Nat.cast_nonneg (α:=ℝ) m.B) (1/300:ℝ)])
  apply (hdec m d P q a β ξ μ ν Z Δ ε hBand hG hSpace hGcd hq hβ hξ s hs t ht ρ hρ γ D S T env F).trans
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcap 2)
  unfold V5.energy
  positivity

theorem energy_of_decay {K : ℕ} {C v e f g R E : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hK : 2*(E+2) < d6ReuseExponent 1 K)
    (h : ChartDecay K C v e f g R) :
    ∀ᶠ A : ℝ in atTop, Energy K C v A E := by
  filter_upwards [eventually_ge_atTop ((E+2+1+2)/min e f)] with A hA
  exact energy_of_chart_analytic hC hv hE hK
    (chart_of_decay he hf hg hR (by positivity : 0 ≤ E+2+1) hA h)

end SmoothPred.TransitionMarkFibre.MarkBox.VZone
end

end


section
namespace SmoothPred.Assembly
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Filter Finset SmoothPred.D6 SmoothPred.D5




def FixedRankDecay : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ 174 < d6ReuseExponent 1 K ∧
    ∃ e f g R : ℝ, 0 < e ∧ 0 < f ∧ 0 < g ∧ 0 ≤ R ∧ ChartDecay K (constD K) loD e f g R

theorem exactGoal_of_majorLong_and_decay
    (hMajor : ∀ η ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ A : ℝ in atTop,
      ∃ K : ℕ, 1≤K ∧ MarkedSmall η (1/10) K (MajorZone A) roughVaughanLong)
    (h : FixedRankDecay) : ExactGoal := by
  obtain ⟨K,hk,hr,e,f,g,R,he,hf,hg,hR,hd⟩ := h
  apply exactGoal_of_majorLong_and_emptyMiddle hMajor
  refine ⟨K,hk,hr,?_⟩
  filter_upwards [eventually_ge_atTop (((87:ℝ)+1+2)/min e f)] with A hA
  exact emptyMiddle_of_chart_analytic loD_pos (by norm_num : (0:ℝ) ≤ 87)
    (chart_of_decay he hf hg hR (by norm_num : (0:ℝ) ≤ 87+1) hA hd)

end SmoothPred.Assembly

end


section
open Set Finset MeasureTheory Filter Real
open scoped ENNReal BigOperators Topology
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox






theorem eventually_signedVariation_code_scales {C : ℝ} (hC : 0 ≤ C) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (β : ℝ)
      (Z : Fin K → ℕ) (Δ : Fin K → ℝ),
      0 < d → (P:ℝ) ≤ Real.exp (L^((1:ℝ)/5)) →
      ((8*m.H d:ℕ):ℝ) ≤ Real.exp (C*L^((21:ℝ)/100)) →
      |β| *(m.M:ℝ)*(m.N:ℝ) ≤ Real.exp (C*L^((1:ℝ)/20)) →
      (∀ i, (Z i:ℝ) ≤ Real.exp (L^((1:ℝ)/5))) →
      (∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1) →
      (∀ i p, p ∈ m.s i → p ≤ P) →
      ∀ c : Actual K P 1 L ((8*m.H d:ℕ):ℝ),
        (∀ j ≤ d6PathLength 1 L, IsCoprime (vertex c j).1 (vertex c j).2) →
        codeVariation m Z Δ c (m.U d:ℝ) m.height β
          (coordRadius (d6PathLength 1 L) ((8*m.H d:ℕ):ℝ):ℝ)
          (v1CodeCost m Z Δ c (1/16)) ≤ Real.exp (v1BudgetConst C K * L^((22:ℝ)/100)) := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<22/100)).eventually_ge_atTop (Real.log 20000)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<22/100)).bound zero_lt_one
  filter_upwards [eventually_ge_atTop (1:ℝ),hpow,hlog] with L hL h20 hlogL
  intro m d P β Z Δ hd hP hH hβ hZ hΔ hband c hprim
  have hHM : (m.H d:ℝ) ≤ Real.exp (C*L^((21:ℝ)/100)) :=
    le_trans (by exact_mod_cast (show m.H d ≤ 8*m.H d by omega)) hH
  let J := marks 1 L
  let n := d6PathLength 1 L
  let W := coordRadius n ((8*m.H d:ℕ):ℝ)
  let S := L^((22:ℝ)/100)
  let γ := 2*C+2*(K:ℝ)+20
  let T := Real.exp (γ*S)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hS : 1 ≤ S := Real.one_le_rpow hL (by norm_num)
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hγ : 0 ≤ γ := by unfold γ; positivity
  have h2T : 2 ≤ T := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).1
    have hh : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hγ' : 20 ≤ γ := by unfold γ; linarith [Nat.cast_nonneg (α:=ℝ) K]
    nlinarith [mul_le_mul_of_nonneg_right hγ' hS0]
  change ‖Real.log L‖ ≤ 1*‖S‖ at hlogL
  rw [one_mul,Real.norm_of_nonneg (Real.log_nonneg hL),Real.norm_of_nonneg hS0] at hlogL
  have hn' : (n:ℝ) ≤ 3*L^((1:ℝ)/2) := by
    simpa only [n,one_div] using (d6_path_scale hL (by norm_num : (0:ℝ)≤1)).2
  have hLh : 1 ≤ L^((1:ℝ)/2) := Real.one_le_rpow hL (by norm_num)
  have hJ' : (J:ℝ) ≤ L^((1:ℝ)/100) := by
    unfold J marks
    exact Nat.floor_le (by positivity)
  have hLJ : 1 ≤ L^((1:ℝ)/100) := Real.one_le_rpow hL (by norm_num)
  have hL2 : 1 ≤ L^((1:ℝ)/5) := Real.one_le_rpow hL (by norm_num)
  have hE (a : ℝ) (ha : a ≤ 22/100) : L^a ≤ S :=
    Real.rpow_le_rpow_of_exponent_le hL ha
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog_c (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 20000) : Real.log a ≤ S :=
    (Real.log_le_log (zero_lt_one.trans_le ha) hb).trans h20
  have hnT : (n+1:ℝ) ≤ T := by
    refine (show (n+1:ℝ) ≤ 4*L^((1:ℝ)/2) by linarith only [hn',hLh]).trans ?_
    apply (Real.log_le_iff_le_exp (by positivity)).1
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hL0]
    dsimp [T,γ]
    nlinarith only [hlog_c 4 (by norm_num) (by norm_num),hlogL,hS,
      mul_nonneg hC hS0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0]
  have hJT : (J+1:ℝ)^K ≤ T := by
    have h : (J+1:ℝ) ≤ Real.exp (2*S) := by
      refine (show (J+1:ℝ) ≤ 2*L^((1:ℝ)/100) by linarith only [hJ',hLJ]).trans ?_
      apply (Real.log_le_iff_le_exp (by positivity)).1
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hL0]
      linarith only [hlog2,hlogL,hS]
    refine (pow_le_pow_left₀ (by positivity) h K).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    unfold γ
    nlinarith only [mul_nonneg hC hS0,hS]
  have hPT : (((P+1:ℕ):ℝ)) ≤ Real.exp (2*L^((1:ℝ)/5)) := by
    have h1 : 1 ≤ Real.exp (L^((1:ℝ)/5)) := Real.one_le_exp (by positivity)
    rw [Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ 2*Real.exp (L^((1:ℝ)/5)) := by linarith
      _ = Real.exp (Real.log 2+L^((1:ℝ)/5)) := by rw [Real.exp_add,Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hlog2,hL2])
  have hPK : ((P+1:ℕ):ℝ)^K ≤ T := by
    refine (pow_le_pow_left₀ (by positivity) hPT K).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    unfold γ
    nlinarith only [mul_le_mul_of_nonneg_left (hE (1/5) (by norm_num))
      (Nat.cast_nonneg (α:=ℝ) K),mul_nonneg hC hS0,hS]
  have hPKJ : ((P+1:ℕ):ℝ)^(K*J) ≤ T := by
    refine (pow_le_pow_left₀ (by positivity) hPT (K*J)).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hprod := mul_le_mul_of_nonneg_left hJ' (by positivity : 0≤L^((1:ℝ)/5))
    rw [← Real.rpow_add hL0,show (1:ℝ)/5+1/100=21/100 by norm_num] at hprod
    have hprod' := (mul_le_mul_of_nonneg_left (hprod.trans (hE (21/100) (by norm_num)))
      (show (0:ℝ) ≤ 2*(K:ℝ) by positivity))
    push_cast
    unfold γ
    nlinarith only [hprod',mul_nonneg hC hS0,hS]
  have hKT : (2:ℝ)^K ≤ T := by
    have hh : (2:ℝ) ≤ Real.exp S := (Real.log_le_iff_le_exp (by norm_num)).1 (hlog2.trans hS)
    refine (pow_le_pow_left₀ (by norm_num) hh K).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    unfold γ
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0,mul_nonneg hC hS0,hS]
  let Zmax := ⌊Real.exp (L^((1:ℝ)/5))⌋₊
  have hZm (i : Fin K) : Z i ≤ Zmax := Nat.le_floor (hZ i)
  have hZmaxT : (Zmax:ℝ) ≤ T := (Nat.floor_le (by positivity)).trans
    (exp_le_exp.mpr ((hE (1/5) (by norm_num)).trans (by
      unfold γ
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0,mul_nonneg hC hS0,hS])))
  have hHW : Real.exp (C*L^((21:ℝ)/100)) ≤ Real.exp (C*S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE (21/100) (by norm_num)) hC)
  have hWT : (W:ℝ)+1 ≤ T := by
    have hceil := Nat.ceil_lt_add_one (show 0≤16+16^2*(n:ℝ)*((8*m.H d:ℕ):ℝ) by positivity)
    have hbase := mul_le_mul hn' (hH.trans hHW) (Nat.cast_nonneg _) (by positivity)
    have hbase1 := one_le_mul_of_one_le_of_one_le hLh (Real.one_le_exp (mul_nonneg hC hS0))
    have hh : (W:ℝ)+1 ≤ 800*L^((1:ℝ)/2)*Real.exp (C*S) := by
      unfold W coordRadius
      generalize 8 * m.H d = HH at hceil hbase ⊢
      norm_num at hceil
      nlinarith only [hbase,hbase1,hceil]
    refine hh.trans ?_
    apply (Real.log_le_iff_le_exp (by positivity)).1
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow hL0,Real.log_exp]
    unfold γ
    nlinarith only [hlog_c 800 (by norm_num) (by norm_num),hlogL,hS,
      mul_nonneg hC hS0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0]
  have hBH : m.B ≤ m.H d := by
    unfold MarkBox.H
    have h : 1 ≤ 2*d := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right m.B h
  have hB1 : (1:ℝ) ≤ m.B := by exact_mod_cast m.hB.le
  have hWTB : (m.v1Level:ℝ) ≤ T := by
    have hb0 : (m.v1Level:ℝ) ≤ (m.B:ℝ)^((1:ℝ)/5) := by
      unfold v1Level; exact Nat.floor_le (by positivity)
    refine hb0.trans ((Real.rpow_le_self_of_one_le hB1 (by norm_num)).trans ?_)
    refine (show (m.B:ℝ) ≤ m.H d by exact_mod_cast hBH).trans ((hHM.trans hHW).trans ?_)
    exact exp_le_exp.mpr (by
      unfold γ
      nlinarith only [mul_nonneg hC hS0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0,hS])
  have hVβ : |2*Real.pi*β*(m.U d:ℝ)*m.height| ≤ T := by
    have hUM : (m.U d:ℝ) ≤ (m.H d:ℝ)*(m.M:ℝ) := by
      have h1 : m.U d ≤ d*m.B*m.M := by unfold MarkBox.U; exact Nat.div_le_self _ _
      have h2 : d*m.B*m.M ≤ m.H d*m.M := by unfold MarkBox.H; nlinarith
      exact_mod_cast h1.trans h2
    have hVN : m.height ≤ (m.N:ℝ) := by unfold height; nlinarith [Nat.cast_nonneg (α:=ℝ) m.N]
    have hV0 : 0 ≤ m.height := by unfold height; positivity
    have h8 : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hh : |2*Real.pi*β*(m.U d:ℝ)*m.height| ≤
        8*(m.H d:ℝ)*(|β| *(m.M:ℝ)*(m.N:ℝ)) := by
      simp only [abs_mul, abs_of_nonneg hV0, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (m.U d)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg Real.pi_pos.le]
      calc
        _ ≤ 8*|β| *((m.H d:ℝ)*(m.M:ℝ))*(m.N:ℝ) := by gcongr
        _ = _ := by ring
    have hExpβ : Real.exp (C*L^((1:ℝ)/20)) ≤ Real.exp (C*S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE (1/20) (by norm_num)) hC)
    refine hh.trans ?_
    calc
      _ ≤ 8*Real.exp (C*S)*Real.exp (C*S) := by gcongr; exact hHM.trans hHW; exact hβ.trans hExpβ
      _ = Real.exp (Real.log 8+C*S+C*S) := by rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        unfold γ
        nlinarith only [hlog_c 8 (by norm_num) (by norm_num),
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0,hS])
  have hW : 1 ≤ W := by
    have h := Nat.le_ceil (16+16^2*(n:ℝ)*((8*m.H d:ℕ):ℝ))
    change 16+16^2*(n:ℝ)*((8*m.H d:ℕ):ℝ) ≤ (W:ℝ) at h
    have h' : (1:ℝ) ≤ W := by linarith only [h, show (0:ℝ) ≤ 16^2*(n:ℝ)*((8*m.H d:ℕ):ℝ) by positivity]
    exact_mod_cast h'
  change codeVariation m Z Δ c (m.U d:ℝ) m.height β W (v1CodeCost m Z Δ c (1/16)) ≤ _
  refine (v1Variation_envelope m Z Δ c (m.U d:ℝ) m.height β Zmax h2T hW hnT hJT hPK hPKJ
    hKT hZm hZmaxT hWT hWTB hVβ hband hΔ hprim).trans ?_
  unfold T v1BudgetConst
  rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0:ℝ) < 20000),← Real.exp_add]
  exact Real.exp_le_exp.mpr (by dsimp [S,γ]; nlinarith only [h20])


theorem eventually_signedEnlarged_grid_sections {C : ℝ} (hC : 0 ≤ C) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (β : ℝ)
      (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      0 < d → (P:ℝ) ≤ Real.exp (L^((1:ℝ)/5)) →
      ((8*m.H d:ℕ):ℝ) ≤ Real.exp (C*L^((21:ℝ)/100)) →
      |β| *(m.M:ℝ)*(m.N:ℝ) ≤ Real.exp (C*L^((1:ℝ)/20)) →
      (∀ i, (Z i:ℝ) ≤ Real.exp (L^((1:ℝ)/5))) →
      (∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1) →
      (∀ i p, p ∈ m.s i → p ≤ P) →
      ∀ c : Actual K P 1 L ((8*m.H d:ℕ):ℝ),
        m.disjoint → (∀ j : Fin (d6PathLength 1 L), (codeOp c j).Valid m.bands) →
        (∀ j ≤ d6PathLength 1 L, IsCoprime (vertex c j).1 (vertex c j).2) →
        (∀ p ∈ alphabet c, p.Prime) →
        let F := codeF m μ Z Δ ε c (m.U d:ℝ) m.height β (v1CodeMask m μ Z Δ ε c (1/16))
        GridEvaluation (m.enlargedTrimmed (marks 1 L) d (m.v1LocalGate μ Z Δ ε))
          (m.U d:ℝ) m.height β c F ∧
        SectionBounds 1 16 1 2 1 (Real.exp (v1BudgetConst C K * L^((22:ℝ)/100))) F := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_signedVariation_code_scales hC K]
    with L hL hbudget
  intro m d P β μ Z Δ ε hd hP hH hβ hZ hΔ hband c hdis hvalid hprim hprime
  let n := d6PathLength 1 L
  let W := coordRadius n ((8*m.H d:ℕ):ℝ)
  have hn : 0 < n := by
    have h := (Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/2)).trans
      (by simpa only [n,one_div] using (d6_path_scale hL (by norm_num : (0:ℝ) ≤ 1)).1)
    exact_mod_cast h
  have hV : (1:ℝ) ≤ m.height := by
    have h := m.hN
    unfold height
    have hh : (2:ℝ) ≤ m.N := by exact_mod_cast h
    linarith
  have hU : (1:ℝ) ≤ (m.U d:ℝ) := by exact_mod_cast m.hU hd
  have hUV : 1 ≤ (m.U d:ℝ)*m.height := one_le_mul_of_one_le_of_one_le hU hV
  have hW : 1 ≤ W := by
    have h := Nat.le_ceil (16+16^2*(n:ℝ)*((8*m.H d:ℕ):ℝ))
    change 16+16^2*(n:ℝ)*((8*m.H d:ℕ):ℝ) ≤ (W:ℝ) at h
    have h' : (1:ℝ) ≤ W := by linarith only [h, show (0:ℝ) ≤ 16^2*(n:ℝ)*((8*m.H d:ℕ):ℝ) by positivity]
    exact_mod_cast h'
  refine ⟨v1Enlarged_gridEvaluation m μ Z Δ ε d c β hn hdis hvalid hprim hprime hd,?_⟩
  apply SectionBounds.raiseBudget
    (v1Enlarged_sectionBounds m μ Z Δ ε d c (β:=β) (H:=(W:ℝ)) hUV
      (fun i => (hΔ i).1) (fun j hj => code_coord_bounded c hW j hj))
  exact hbudget m d P β Z Δ hd hP hH hβ hZ hΔ hband c hprim


end SmoothPred.V2.PhaseBV
end

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Mellin MeasureTheory L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {ι : Type*} {B M N J Y Z d b b' R : ℕ} {ψ ψ' ψ'' : ℝ → ℝ}
  {W A R₀ C L G P E : ℝ} {r : ℕ → ℂ}
  {S : Finset ι} {m : ι → ℕ} {s : ι → Finset ℕ}
  {v v' : ι → ℕ → ℂ} {c c' : ℕ → ℂ}

def c5Full (S : Finset ι) (s : ι → Finset ℕ) (M N Z : ℕ) :=
  (S.sigma s) ×ˢ (Ioc (M/2) M ×ˢ longSet N Z)
def mark (m : ι → ℕ) (i : Triple ι) := m i.1.1*i.1.2
def ratWeight (m : ι → ℕ) (v : ι → ℕ → ℂ) (c r : ℕ → ℂ)
    (k : ℤ) (d : ℕ) (i : Triple ι) :=
  c5Weight v c r i * addPhase ((k:ℝ)/d * ((c5Key m i:ℝ) - (mark m i:ℝ)))
def ratModV (m : ι → ℕ) (v : ι → ℕ → ℂ) (k : ℤ) (d : ℕ) (z : ℕ × ℕ)
    (i : ι) (p : ℕ) :=
  v i p * addPhase ((k:ℝ)/d * (((z.1*z.2) % d:ℕ):ℝ) * ((m i*p:ℕ):ℝ) -
    (k:ℝ)/d * ((m i*p:ℕ):ℝ))
def classC (c : ℕ → ℂ) (d a n : ℕ) := if n % d=a then c n else 0
def coords (d : ℕ) (i : Triple ι) := (i.2.1 % d,i.2.2 % d)

theorem rat_eq (hd : 0 < d) (k : ℤ) (z : ℕ × ℕ) (i : Triple ι)
    (h : coords d i=z) :
    ratWeight m v c r k d i = c5Weight (ratModV m v k d z) (classC c d z.1) r i := by
  subst z
  have he := addPhase_rational_mul_eq_residue hd (Nat.mul_mod i.2.1 i.2.2 d) k (mark m i)
  have hk : (k:ℝ)/d * ((c5Key m i:ℝ)-(mark m i:ℝ)) =
      (k:ℝ)/d * ((i.2.1*i.2.2:ℕ):ℝ)*(mark m i:ℝ) - (k:ℝ)/d * (mark m i:ℝ) := by
    unfold c5Key mark
    push_cast
    ring
  rw [ratWeight,hk,sub_eq_add_neg,addPhase_add,he,← addPhase_add,← sub_eq_add_neg]
  simp only [c5Weight,ratModV,classC,coords,mark,ite_true]
  ring

theorem rat_row (hd : 0 < d) (k : ℤ) (z : ℕ × ℕ) (F : Triple ι → ℂ) :
    (∑ i ∈ (c5Full S s M N Z).filter (fun i => coords d i=z), ratWeight m v c r k d i * F i) =
      ∑ i ∈ c5Set S s M N Z d z.2, c5Weight (ratModV m v k d z) (classC c d z.1) r i * F i := by
  have he : (c5Full S s M N Z).filter (fun i => coords d i=z) =
      (c5Set S s M N Z d z.2).filter (fun i => i.2.1 % d=z.1) := by
    rcases z with ⟨a,b⟩
    ext i
    simp only [mem_filter,mem_product,c5Set,longClass,c5Full,Prod.mk.injEq,coords]
    tauto
  rw [he,sum_filter]
  apply sum_congr rfl
  intro i hi
  split_ifs with hm
  · have hn := (mem_filter.mp (mem_product.mp (mem_product.mp hi).2).2).2
    rw [rat_eq hd k z i (Prod.ext hm hn)]
  · simp [c5Weight,classC,hm]

def signedRational (B M N Z : ℕ) (S : Finset ι) (m : ι → ℕ) (s : ι → Finset ℕ)
    (v v' : ι → ℕ → ℂ) (c c' r : ℕ → ℂ) (ψ : ℝ → ℝ) (w : ℝ) (k : ℤ) (d : ℕ) :=
    ∑ i ∈ c5Full S s M N Z, ∑ j ∈ c5Full S s M N Z,
      ratWeight m v c r k d i * conj (ratWeight m v' c' r k d j) *
        kernel ψ B w (c5Key m i) (c5Key m j)

theorem rat_expand (hd : 0 < d) (k : ℤ) (F : Triple ι → ℂ) :
    (∑ i ∈ c5Full S s M N Z, ratWeight m v c r k d i * F i) =
      ∑ z ∈ range d ×ˢ range d, ∑ i ∈ c5Set S s M N Z d z.2,
        c5Weight (ratModV m v k d z) (classC c d z.1) r i * F i := by
  have h : ∀ i ∈ c5Full S s M N Z, coords d i ∈ range d ×ˢ range d :=
    fun _ _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),mem_range.mpr (Nat.mod_lt _ hd)⟩
  rw [← sum_fiberwise_of_maps_to h]
  exact sum_congr rfl (fun z _ => rat_row hd k z F)

theorem rat_conj_expand (hd : 0 < d) (k : ℤ) (F : Triple ι → ℂ) :
    (∑ i ∈ c5Full S s M N Z, conj (ratWeight m v c r k d i) * F i) =
      ∑ z ∈ range d ×ˢ range d, ∑ i ∈ c5Set S s M N Z d z.2,
        conj (c5Weight (ratModV m v k d z) (classC c d z.1) r i) * F i := by
  simpa only [map_sum,map_mul,starRingEnd_self_apply] using
    congrArg (fun x : ℂ => conj x) (rat_expand (M:=M) (N:=N) (Z:=Z) (S:=S) (s:=s)
      (m:=m) (v:=v) (c:=c) (r:=r) hd k (fun i => conj (F i)))

theorem signedRational_eq (hd : 0 < d) (k : ℤ) (w : ℝ) :
    signedRational B M N Z S m s v v' c c' r ψ w k d =
      ∑ z ∈ range d ×ˢ range d, ∑ z' ∈ range d ×ˢ range d,
        signedClass B M N Z d z.2 z'.2 S m s (ratModV m v k d z) (ratModV m v' k d z')
          (classC c d z.1) (classC c' d z'.1) r ψ w := by
  unfold signedRational signedClass
  simp only [mul_assoc,← mul_sum]
  rw [rat_expand hd]
  apply sum_congr rfl
  intro z _
  rw [sum_comm (s:=range d ×ˢ range d)]
  apply sum_congr rfl
  intro i _
  rw [rat_conj_expand hd,mul_sum]

theorem residual_rational (hr : C8Ready ι Y M N Z R L C G P E r)
    (hJ : Height Y M N J G L) (hB : 0 < B) (hM : 0 < M) (hN : 0 < N)
    (hd : 0 < d) (hdR : d ≤ R)
    (hs : Marks Y B S m s)
    (hv : ∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1)
    (hv' : ∀ i ∈ S, ∀ p ∈ s i, ‖v' i p‖ ≤ 1)
    (hc : ∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ (log Y)^C)
    (hc' : ∀ k ∈ Ioc (M/2) M, ‖c' k‖ ≤ (log Y)^C)
    (hR : 0 ≤ R₀) (hz : ∀ x, R₀ ≤ |x| → ψ x=0)
    (h₁ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hW : ∀ x, ‖ψ'' x‖ ≤ W)
    (hA : ∀ x, ‖ψ x‖ ≤ A) (w : ℝ) (k : ℤ) :
    ‖signedRational B M N Z S m s v v' c c' r ψ w k d‖ ≤
      (d:ℝ)^4 * bound B M N J A R₀ W w (polynomialCost Y B M N P (inverseMass S m))
        (amplitude Y C E) := by
  have hmv {v : ι → ℕ → ℂ} (h : ∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1) (z : ℕ × ℕ) :
      ∀ i ∈ S, ∀ p ∈ s i, ‖ratModV m v k d z i p‖ ≤ 1 := by
    intro i hi p hp
    simpa only [ratModV,norm_mul,norm_addPhase,mul_one] using h i hi p hp
  have hmc {c : ℕ → ℂ} (h : ∀ n ∈ Ioc (M/2) M, ‖c n‖ ≤ (log Y)^C) (a : ℕ) :
      ∀ n ∈ Ioc (M/2) M, ‖classC c d a n‖ ≤ (log Y)^C := by
    intro n hn
    unfold classC
    split
    · exact h n hn
    · rw [norm_zero]; exact (norm_nonneg _).trans (h n hn)
  rw [signedRational_eq hd]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun z hz₀ => (norm_sum_le _ _).trans (sum_le_sum (fun z' hz' =>
    residual_class hr hJ hB hM hN hd hdR (mem_range.mp (mem_product.mp hz₀).2)
      (mem_range.mp (mem_product.mp hz').2) hs (hmv hv z) (hmv hv' z') (hmc hc z.1)
      (hmc hc' z'.1) hR hz h₁ h₂ hW hA w)))).trans_eq ?_
  simp only [sum_const,card_product,card_range,nsmul_eq_mul,Nat.cast_mul]
  ring

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real MeasureTheory L5Kernel C4Cyclic AddCircle L5Box Mellin
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {ι : Type*} {B M N Z : ℕ} {S : Finset ι} {m : ι → ℕ} {s : ι → Finset ℕ}
  {v v' : ι → ℕ → ℂ} {c c' r : ℕ → ℂ} {ψ : ℝ → ℝ}

def det (m : ι → ℕ) (i j : Triple ι) : ℤ := (c5Key m i : ℤ) - (c5Key m j : ℤ)

def majorFibre (B M N Z : ℕ) (S : Finset ι) (m : ι → ℕ) (s : ι → Finset ℕ)
    (v v' : ι → ℕ → ℂ) (c c' r : ℕ → ℂ) (ψ : ℝ → ℝ) (θ : Torus) : ℂ :=
  ∑ i ∈ c5Full S s M N Z, ∑ j ∈ c5Full S s M N Z,
    c5Weight v c r i * conj (c5Weight v' c' r j) *
      (ψ ((det m i j:ℝ)/B):ℂ) * fourier (det m i j-(mark m i:ℤ)+(mark m j:ℤ)) θ

def majorPair (B M N Z : ℕ) (S : Finset ι) (m : ι → ℕ) (s : ι → Finset ℕ)
    (v v' : ι → ℕ → ℂ) (c c' r : ℕ → ℂ) (ψ : ℝ → ℝ) (D : ℝ) : ℂ :=
  ∑ i ∈ c5Full S s M N Z, ∑ j ∈ c5Full S s M N Z,
    c5Weight v c r i * conj (c5Weight v' c' r j) *
      (ψ ((det m i j:ℝ)/B):ℂ) *
        arc (majorSet B D) (det m i j) (mark m i) (mark m j)

def offsetV (m : ι → ℕ) (v : ι → ℕ → ℂ) (t : ℝ) (i : ι) (p : ℕ) :=
  v i p * addPhase (-t * ((m i*p:ℕ):ℝ))

theorem offset_norm (t : ℝ) (i : ι) (p : ℕ) :
    ‖offsetV m v t i p‖ = ‖v i p‖ := by
  rw [offsetV,norm_mul,norm_addPhase,mul_one]

theorem arc_exact (D : ℝ) :
    majorPair B M N Z S m s v v' c c' r ψ D =
      ∫ θ in majorSet B D, majorFibre B M N Z S m s v v' c c' r ψ θ ∂μT := by
  have cint {f : Torus → ℂ} (hf : Continuous f) : Integrable f μT :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold majorPair majorFibre
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · simp only [integral_const_mul,arc]
    · intro j _
      exact (cint (by fun_prop)).restrict
  · intro i _
    exact (cint (by fun_prop)).restrict

theorem conjugate_addPhase (x : ℝ) : conj (addPhase x) = addPhase (-x) := by
  unfold addPhase
  rw [← Complex.exp_conj]
  simp [map_ofNat]

theorem wave_equal {u w : ℕ} (hB : 0 < B) (t : ℝ) :
    Mellin.wave (((u:ℝ)-w)/B) (2*π*t*B) = addPhase (t*((u:ℝ)-w)) := by
  unfold Mellin.wave addPhase
  push_cast
  congr 1
  field_simp [show (B:ℂ) ≠ 0 by exact_mod_cast hB.ne']

theorem rat_shift (m : ι → ℕ) (v : ι → ℕ → ℂ) (c r : ℕ → ℂ)
    (t : ℝ) (k : ℤ) (d : ℕ) (i : Triple ι) :
    ratWeight m (offsetV m v t) c r k d i =
      c5Weight v c r i * addPhase (-t*(mark m i:ℝ) +
        (k:ℝ)/d*((c5Key m i:ℝ)-(mark m i:ℝ))) := by
  rw [ratWeight,addPhase_add]
  unfold c5Weight offsetV mark
  ring

theorem rational_phase (u w a b : ℕ) (q t : ℝ) :
    addPhase ((q+t)*(((u:ℝ)-w)-a+b)) =
    addPhase (-t*a+q*((u:ℝ)-a)) * conj (addPhase (-t*b+q*((w:ℝ)-b))) *
      addPhase (t*((u:ℝ)-w)) := by
  rw [conjugate_addPhase,← addPhase_add,← addPhase_add]
  congr 1
  ring

set_option maxHeartbeats 850000 in
theorem arc_rational (hB : 0 < B) (k : ℤ) (d : ℕ) (t : ℝ) :
    majorFibre B M N Z S m s v v' c c' r ψ (((k:ℝ)/d+t:ℝ):Torus) =
      signedRational B M N Z S m s (offsetV m v t) (offsetV m v' t)
        c c' r ψ (2*π*t*B) k d := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [torus_phase,rat_shift,rat_shift,map_mul,kernel,phase,wave_equal hB]
  unfold det
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast]
  rw [rational_phase]
  ring


end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Kernel C4Cyclic AddCircle L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section


def classTarget (U H : ℝ) := U+7*H+1

theorem arc_rate {L U H X B : ℝ} (hl : 2048 ≤ L) (hb : 0 < B) (hx : 0 ≤ X) :
    4*(L^H)^7*(B^2*X*L^(-classTarget U H))/B ≤ B*X*L^(-U) := by
  have hp : 0 < L := by linarith
  calc
    _ = B*X*(4*L^(H*7+(-classTarget U H))) := by
      rw [Real.rpow_add hp,show L^(H*7)=(L^H)^7 by
        simpa using Real.rpow_mul_natCast hp.le H 7]
      field_simp
    _ ≤ B*X*(L*L^(-U-1)) := by
      rw [show H*7+(-classTarget U H) = -U-1 by unfold classTarget; ring]
      gcongr
      linarith
    _ = _ := by rw [Real.rpow_sub hp,Real.rpow_one,mul_div_cancel₀ _ hp.ne']

theorem arc_frequency {L H B t : ℝ} (hl : 2048 ≤ L) (hb : 0 < B)
    (ht : |t| ≤ 2*L^H/B) : |2*π*t*B| ≤ L^(H+1) := by
  have hp : 0 < L := by linarith
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*π),abs_of_pos hb,
    Real.rpow_add hp,Real.rpow_one]
  calc
    _ ≤ 2*π*(2*L^H/B)*B := by gcongr
    _ = L^H * (4*π) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_four]) (by positivity)

def gridLength (Y M N : ℕ) (D : ℝ) := ⌈((M*N:ℕ):ℝ)*(log Y)^D⌉₊

variable {B J M N Y : ℕ} {D H A W R₀ v G : ℝ}

theorem log_product {y : ℝ} (hy : 8 ≤ y) (hb : (B:ℝ) ≤ y)
    (hm : 0 < M) (hn : 0 < N) (hb' : 0 < B)
    (hx : ((M*N:ℕ):ℝ) ≤ 8*y) :
    log ((4*B*M*N:ℕ):ℝ) ≤ 4*log y := by
  have hp : 0 < y := by linarith
  have h2 : 32 ≤ y^2 := by nlinarith
  have h : ((4*B*M*N:ℕ):ℝ) ≤ y^4 := by
    calc
      _ = 4*(B:ℝ)*((M*N:ℕ):ℝ) := by push_cast; ring
      _ ≤ 4*y*(8*y) := by gcongr
      _ = 32*y^2 := by ring
      _ ≤ y^2*y^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by ring
  have ht := log_le_log (by positivity) h
  rw [Real.log_pow] at ht
  exact_mod_cast ht

set_option maxHeartbeats 900000 in
theorem height_budget (hD : 0 ≤ D) (hG : D+1 ≤ G) (hy : 8 ≤ (Y:ℝ))
    (hl : 2048 ≤ log Y) (hm : 0 < M) (hn : 0 < N)
    (hx : ((M*N:ℕ):ℝ) ≤ 8*(Y:ℝ))
    (hslow : 32*(log Y)^D ≤ Y) :
    Height Y M N (gridLength Y M N D) G ((Y:ℝ)*(log Y)^G) ∧
      ((M*N:ℕ):ℝ) ≤ (gridLength Y M N D:ℝ) := by
  let X : ℝ := ((M*N:ℕ):ℝ)
  let L := log Y
  let J := gridLength Y M N D
  have hp : 0 < L := by unfold L; linarith
  have h1 : 1 ≤ L := by unfold L; linarith
  have hy' : 0 < (Y:ℝ) := by linarith
  have hx1 : 1 ≤ X := by unfold X; exact_mod_cast (show 0 < M*N by positivity)
  have hx0 := zero_lt_one.trans_le hx1
  have hm1 := Real.one_le_rpow h1 hD
  have hJ : X*L^D ≤ (J:ℝ) := Nat.le_ceil _
  have hJ1 := (le_mul_of_one_le_right hx0.le hm1).trans hJ
  have hJ2 : (J:ℝ) ≤ 2*(X*L^D) := by
    have hv : (J:ℝ) < X*L^D+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [hx1.trans (le_mul_of_one_le_right hx0.le hm1)]
  have htarget : 32*L^D ≤ L^G := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 hG)
    rw [Real.rpow_add hp,Real.rpow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (by unfold L; linarith) (by positivity)
  have ht : ((2*J:ℕ):ℝ) ≤ (Y:ℝ)*(32*L^D) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    change X ≤ _ at hx
    nlinarith only [hJ2,mul_le_mul_of_nonneg_right hx (show 0 ≤ L^D by positivity)]
  refine ⟨⟨by exact_mod_cast hx0.trans_le hJ1,?_,?_,?_⟩,hJ1⟩
  · rw [sq]
    exact ht.trans (mul_le_mul_of_nonneg_left hslow hy'.le)
  · apply (div_le_iff₀ hx0).mpr
    change ((2*J:ℕ):ℝ) ≤ L^G*X
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have hmul := mul_le_mul_of_nonneg_right htarget hx0.le
    nlinarith only [hmul,hJ2,show 0 ≤ X*L^D by positivity]
  · exact le_trans (show (J:ℝ) ≤ ((2*J:ℕ):ℝ) by exact_mod_cast (show J ≤ 2*J by omega))
      (ht.trans (mul_le_mul_of_nonneg_left htarget hy'.le))

theorem make_scale (hy : 8 ≤ (Y:ℝ)) (hl : 2048 ≤ log Y) (he : exp π ≤ log Y)
    (hb : 0 < B) (hb' : B ≤ Y) (hm : 0 < M) (hn : 0 < N)
    (hx : ((M*N:ℕ):ℝ) ≤ 8*(Y:ℝ)) (hJ : ((M*N:ℕ):ℝ) ≤ J)
    (hs : (((2*J:ℕ):ℝ)) ≤ (Y:ℝ)^2) (hA : 0 ≤ A) (hW : 0 ≤ W) (hR : 0 ≤ R₀)
    (hA' : A ≤ log Y) (hW' : W ≤ log Y) (hR' : R₀ ≤ log Y) (hH : 0 ≤ H)
    {t : ℝ} (ht : |t| ≤ 2*(log Y)^H/B) :
    Scale (log Y) ((M*N:ℕ):ℝ) A R₀ W (2*π*t*B) (H+1) J (4*B*M*N) := by
  refine ⟨hl,he,hA,hR,hW,hA',hR',hW',by positivity,
    arc_frequency hl (by positivity) ht,by positivity,hJ,?_,?_,
    log_product hy (by exact_mod_cast hb') hm hn hb hx⟩
  · apply Nat.cast_le.mpr
    have hc : 1 ≤ 4*B := by omega
    exact (show M*N ≤ (4*B)*(M*N) from Nat.le_mul_of_pos_left _ hc).trans_eq (by ring)
  · have hJ2 : (J:ℝ) ≤ ((2*J:ℕ):ℝ) := by exact_mod_cast (show J ≤ 2*J by omega)
    linarith [CResidual.log_height (by linarith : 1 ≤ (Y:ℝ)) (hJ2.trans hs)]

theorem eventual_slow (D : ℝ) :
    ∀ᶠ Y : ℕ in atTop, 32*(log Y)^D ≤ (Y:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop D (show (0:ℝ)<1 by norm_num)).bound
    (by norm_num : (0:ℝ)<1/32)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with Y hy
  simp only [Real.rpow_one,Real.norm_of_nonneg (Nat.cast_nonneg (α:=ℝ) Y),
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg Y) D)] at hy
  linarith



end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Kernel C4Cyclic AddCircle L5Box
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {ι : Type*} {A W R₀ H U F C G D P E : ℝ}

set_option maxHeartbeats 1200000 in



theorem eventual_major_bound
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hG : D+1 ≤ G)
    (hp : requiredP (classTarget U H) F ≤ P)
    (hd : requiredD (classTarget U H) (H+1) C E ≤ D) (hR : 0 ≤ R₀) :
    ∀ᶠ Y : ℕ in atTop,
    ∀ (B M N Z : ℕ), 0 < B → B ≤ Y → 0 < M → 0 < N → M*N ≤ 8*Y →
    ∀ r : ℕ → ℂ,
    C8Ready ι Y M N Z ⌊(log Y)^H⌋₊ ((Y:ℝ)*(log Y)^G) C G P E r →
    ∀ (S : Finset ι) (m : ι → ℕ) (s : ι → Finset ℕ), Marks Y B S m s →
    inverseMass S m ≤ (log Y)^F →
    ∀ (v v' : ι → ℕ → ℂ) (c c' : ℕ → ℂ),
    (∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1) →
    (∀ i ∈ S, ∀ p ∈ s i, ‖v' i p‖ ≤ 1) →
    (∀ k ∈ Ioc (M/2) M, ‖c k‖ ≤ (log Y)^C) →
    (∀ k ∈ Ioc (M/2) M, ‖c' k‖ ≤ (log Y)^C) →
    ∀ ψ ψ' ψ'' : ℝ → ℝ, (∀ x, R₀ ≤ |x| → ψ x=0) →
    (∀ x, HasDerivAt ψ (ψ' x) x) → (∀ x, HasDerivAt ψ' (ψ'' x) x) →
    (∀ x, ‖ψ'' x‖ ≤ W) → (∀ x, ‖ψ x‖ ≤ A) →
    ‖majorPair B M N Z S m s v v' c c' r ψ ((log Y)^H)‖ ≤
      (B:ℝ)*((M*N:ℕ):ℝ)*(log Y)^(-U) := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (8:ℕ),ht.eventually_ge_atTop 2048,
    ht.eventually_ge_atTop (exp π), ht.eventually_ge_atTop A,ht.eventually_ge_atTop R₀,
    ht.eventually_ge_atTop W,eventual_slow D] with
    Y hy hl he ha hr hw hslow B M N Z hB hby hm hn hMN r hc8 S m s hs hinv
    v v' c c' hv hv' hc hc' ψ ψ' ψ'' hz h₁ h₂ hW hA
  have hy' : (8:ℝ) ≤ Y := by exact_mod_cast hy
  have hX : ((M*N:ℕ):ℝ) ≤ 8*(Y:ℝ) := by exact_mod_cast hMN
  obtain ⟨hj,hx⟩ := height_budget hD hG hy' hl hm hn hX hslow
  have hJ := Nat.le_ceil (((M*N:ℕ):ℝ)*(log Y)^D)
  have hL : 0 < log Y := by linarith
  have hnn : 0 ≤ inverseMass S m := sum_nonneg (fun _ _ => by positivity)
  have hA₀ := (norm_nonneg _).trans (hA 0)
  have hW₀ := (norm_nonneg _).trans (hW 0)
  have hB' : 0 < (B:ℝ) := by positivity
  have hmain (d : ℕ) (h0 : 0 < d) (hd' : (d:ℝ) ≤ (log Y)^H)
      (k : ℤ) (t : ℝ) (ht : |t| ≤ 2*(log Y)^H/B) :
      ‖majorFibre B M N Z S m s v v' c c' r ψ (((k:ℝ)/d+t:ℝ):Torus)‖ ≤
        (d:ℝ)^4*((B:ℝ)^2*((M*N:ℕ):ℝ)*(log Y)^(-classTarget U H)) := by
    rw [arc_rational hB]
    have hscl := make_scale hy' hl he hB hby hm hn hX hx hj.size hA₀ hW₀ hR ha hw hr hH ht
    have hcost := budget hscl hB hp hd hnn hinv hJ
    have hmod (v : ι → ℕ → ℂ) (hv : ∀ i ∈ S, ∀ p ∈ s i, ‖v i p‖ ≤ 1) :
        ∀ i ∈ S, ∀ p ∈ s i, ‖offsetV m v t i p‖ ≤ 1 := by
      intro i hi p hp'
      rw [offset_norm]
      exact hv i hi p hp'
    exact (residual_rational hc8 hj hB hm hn h0 (Nat.le_floor hd') hs (hmod v hv)
      (hmod v' hv') hc hc' hR hz h₁ h₂ hW hA _ k).trans
        (mul_le_mul_of_nonneg_left hcost (by positivity))
  rw [arc_exact]
  exact (major_integral hB' (by positivity) (by positivity) hmain).trans
    (arc_rate hl hB' (Nat.cast_nonneg _))

end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual.C5
open Finset Real Filter MeasureTheory L5Box
open scoped BigOperators Classical
noncomputable section

def Qualified (Y p : ℕ) : Prop := p.Prime ∧
  (log Y)^((1:ℝ)/10)/2 ≤ log p ∧ log p ≤ (log Y)^((1:ℝ)/5)

def markValue (i : Σ _ : ℕ, ℕ) := i.1*i.2




theorem marks_exists {Y B : ℕ} (hy : 4 ≤ Y) (hl : 4 ≤ log Y)
    (hb : 0 < B) (hby : B ≤ Y) (A : Finset ℕ)
    (hbox : ∀ a ∈ A, B ≤ a ∧ a ≤ 4*B)
    (hq : ∀ a ∈ A, ∃ p : ℕ, Qualified Y p ∧ p ∣ a) :
    ∃ (S : Finset ℕ) (s : ℕ → Finset ℕ),
      Marks Y B S id s ∧ inverseMass S id ≤ (log Y)^((2:ℝ)) ∧
      Set.BijOn markValue (S.sigma s) A := by
  choose! f hf using hq
  let S := Icc 1 (4*B)
  let s := fun i => S.filter (fun p => i*p ∈ A ∧ f (i*p) = p)
  have hp (i p : ℕ) (h : p ∈ s i) : Qualified Y p := by
    obtain ⟨_,ha,he⟩ := mem_filter.mp h
    exact he ▸ (hf _ ha).1
  have hi : Set.InjOn markValue (S.sigma s) := by
    rintro ⟨i,p⟩ hip ⟨j,q⟩ hjq he
    change i*p = j*q at he
    have hip' := (mem_sigma.mp hip).2
    have hjq' := (mem_sigma.mp hjq).2
    have hf1 : f (i*p) = p := (mem_filter.mp hip').2.2
    have hf2 : f (j*q) = q := (mem_filter.mp hjq').2.2
    have heq : p=q := hf1.symm.trans ((congrArg f he).trans hf2)
    subst q
    have hij := Nat.mul_right_cancel (hp i p hip').1.pos he
    subst j
    rfl
  refine ⟨S,s,⟨hi,?_,?_,?_,?_,?_⟩,?_,⟨?_,hi,?_⟩⟩
  · exact fun i _ p h => hbox (i*p) (mem_filter.mp h).2.1
  · exact fun _ h => (mem_Icc.mp h).1
  · exact fun i _ p h => (hp i p h).1
  · exact fun i _ p h => (hp i p h).2.1
  · exact fun i _ p h => (hp i p h).2.2
  · have hmax : ((4*B:ℕ):ℝ) ≤ (Y:ℝ)^2 := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul hy hby
    have he := log_height (by exact_mod_cast (show 1 ≤ Y by omega) : (1:ℝ) ≤ Y) hmax
    rw [Real.rpow_two]
    have ht : inverseMass S id ≤ 1+log ((4*B:ℕ):ℝ) := by
      simpa only [inverseMass,id_eq,S,one_div] using D8.harmonic_bound (4*B)
    nlinarith only [ht,he,hl]
  · rintro ⟨i,p⟩ h
    exact (mem_filter.mp (mem_sigma.mp h).2).2.1
  · intro a ha
    have ha' : a ∈ A := ha
    obtain ⟨h1,h2⟩ := hbox a ha'
    have ha0 := hb.trans_le h1
    obtain ⟨hq',hd⟩ := hf a ha'
    have hp' := hq'.1.pos
    have he := Nat.div_mul_cancel hd
    have hc := Nat.le_of_dvd ha0 hd
    refine ⟨⟨a/f a,f a⟩,mem_sigma.mpr ⟨?_,mem_filter.mpr ⟨?_,?_,?_⟩⟩,he⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hc hp',(Nat.div_le_self _ _).trans h2⟩
    · exact mem_Icc.mpr ⟨hp',hc.trans h2⟩
    · exact he.symm ▸ ha'
    · exact congrArg f he

theorem product_qualified {Y : ℕ} {bands : ℕ → Finset ℕ} {T : Finset ℕ} (hne : T.Nonempty)
    (hq : ∀ i ∈ T, ∀ p ∈ bands i, Qualified Y p)
    {a : ℕ} (ha : a ∈ markingProducts bands T) :
    ∃ p : ℕ, Qualified Y p ∧ p ∣ a := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨f,_,rfl⟩ := mem_image.mp ha
  let j : ↥T := ⟨i,hi⟩
  exact ⟨f j,hq i hi _ (f j).property,
    dvd_prod_of_mem (fun t : ↥T => (f t:ℕ)) (mem_univ j)⟩


end
end SmoothPred.CResidual.C5

end


section
namespace SmoothPred.CResidual
open Finset Filter Real Mellin L5Projection L5Box SparseEnergy MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section

theorem split_subset_long (N R : ℕ) (S : Finset ℕ) (hS : S.card ≤ N) (T : ℝ) (β : ℕ → ℂ) {C B : ℝ}
    (hN : 0 < N) (hB : 0 < B)
    (hβ : ∑ n ∈ S, ‖β n‖^2 ≤ (N:ℝ) * C^2) :
    ∃ r : ℕ → ℂ,
      (∀ n ∉ S, r n = 0) ∧
      (∑ n ∈ S, ‖r n‖^2) ≤ (N:ℝ) * C^2 ∧
      (∀ n ∈ S, ‖β n - r n‖ ≤ C^2 * B) ∧
      CZero (S) R T (N/B) r ∧
      ∀ (W : ℕ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ i : Index R T, ‖∑ n ∈ S, W n * CResidual.packet i n‖ ≤ H) →
        ‖(∑ n ∈ S, W n * β n) - ∑ n ∈ S, W n * r n‖
          ≤ C^2 * B * H := by
  let A := fun i : Index R T => vec S (packet i)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have he : 0 < (N:ℝ)/B := div_pos hN' hB
  have hv : ‖vec S β‖^2 ≤ (N:ℝ) * C^2 := by rw [vec_energy]; exact hβ
  have ha : ∀ i, ‖A i‖^2 ≤ 2*(N:ℝ) := by
    intro i
    unfold A
    rw [vec_energy]
    calc
      _ ≤ ∑ _n ∈ S, (1:ℝ) := by
          apply sum_le_sum
          intro n _
          simpa using pow_le_pow_left₀ (norm_nonneg _) (packet_bound i n) 2
      _ = (S.card:ℝ) := by simp
      _ ≤ (N:ℝ) := by exact_mod_cast hS
      _ ≤ _ := by linarith
  obtain ⟨l,r,hr,hsmall,_,henergy,_,_⟩ := p1 A (vec S β) hN' hB hv ha
  have hc : (‖vec S β‖^2-‖r‖^2)/((N:ℝ)/B) ≤ C^2 * B := by
    apply (div_le_iff₀ he).mpr
    rw [show C^2*B*((N:ℝ)/B) = (N:ℝ)*C^2 by field_simp]
    exact (sub_le_self _ (sq_nonneg _)).trans hv
  refine ⟨extract r,?_,?_,?_,cZero_of_small hsmall,?_⟩
  · intro n hn
    exact dite_eq_right hn
  · rw [← vec_energy,vec_extract]
    exact henergy.trans hv
  · intro n hn
    let j : ↥S := ⟨n,hn⟩
    have hj := hr.return_error he ha (EuclideanSpace.projₗ j) zero_le_one
      (fun i => packet_bound i n)
    rw [mul_one] at hj
    rw [extract,dite_eq_left hn]
    exact hj.trans hc
  · intro W H hH hw
    have hker : ∀ i, ‖functional S W (A i)‖ ≤ H := by
      intro i
      rw [show A i = vec S (packet i) from rfl,functional_vec]
      exact hw i
    have hb := (hr.return_error he ha (functional S W) hH hker).trans
      (mul_le_mul_of_nonneg_right hc hH)
    rw [functional_vec,← vec_extract r,functional_vec] at hb
    exact hb


theorem sum_zero_extend {S T : Finset ℕ} (h : S ⊆ T) (r : ℕ → ℂ)
    (hr : ∀ n ∉ S, r n=0) :
    (∑ n ∈ T, ‖r n‖^2) = ∑ n ∈ S, ‖r n‖^2 := by
  exact (sum_subset h (by intro n _ hn; simp [hr n hn])).symm

theorem cZero_extend {S T : Finset ℕ} (h : S ⊆ T) {R : ℕ} {L E : ℝ} (r : ℕ → ℂ)
    (hr : ∀ n ∉ S, r n=0) (hc : CZero S R L E r) : CZero T R L E r := by
  intro d hd hR a ha u hu
  refine le_trans (le_of_eq (congrArg norm ?_)) (hc d hd hR a ha u hu)
  unfold poly
  symm
  refine sum_subset (filter_subset_filter _ h) ?_
  intro n hn hn'
  have hns : n ∉ S := fun h => hn' (mem_filter.mpr ⟨h,(mem_filter.mp hn).2⟩)
  rw [hr n hns,zero_mul]

variable {ι : Type*}

set_option maxHeartbeats 1700000 in
theorem eventual_subset_p1 {C G P B : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G)
    (hP : 0 ≤ P) (hB : corrCost C P ≤ B) :
    ∀ᶠ Y : ℕ in atTop, ∀ (M N Z R : ℕ) (L : ℝ) (β : ℕ → ℂ),
      (Y:ℝ)^((1:ℝ)/10) ≤ M → M ≤ Y → 0 < N → N ≤ Y →
      ∀ S ⊆ longSet N Z, (∀ n ∈ S, ‖β n‖ ≤ (log Y)^C) →
      ∃ r : ℕ → ℂ, C8Ready ι Y M N Z R L C G P B r ∧
        (∀ n ∉ S, r n = 0) ∧
        ∀ (W : ℕ → ℂ) (H : ℝ), 0 ≤ H →
          (∀ i : Index R L, ‖∑ n ∈ S, W n * CResidual.packet i n‖ ≤ H) →
          ‖(∑ n ∈ S, W n * β n) - ∑ n ∈ S, W n * r n‖
            ≤ ((log Y)^C)^2 * (log Y)^B * H := by
  have hB' : 0 ≤ B := by unfold corrCost at hB; linarith
  have hD : 0 ≤ 2*C+B+1 := by positivity
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 2,
    eventual_c8_saving (show (0:ℝ)<1/10 by norm_num) (J:=19) (by norm_num)
      hC hD hG hP hB] with Y hL hsave M N Z R L β hm hmy hn hny U hU hβ
  change 2 ≤ log Y at hL
  have hlog : 0 < log Y := by linarith
  have hcard : U.card ≤ N := (card_le_card hU).trans (longSet_card N Z)
  have hE : (∑ n ∈ U, ‖β n‖^2) ≤ (N:ℝ) * ((log Y)^C)^2 := by
    refine (sum_le_card_nsmul U _ (((log Y)^C)^2) ?_).trans ?_
    · exact fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hβ n hn) 2
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
  obtain ⟨r,hs,he,hpt,hzero',hret⟩ := split_subset_long N R U hcard L β hn
    (by positivity : 0 < (log Y)^B) hE
  have hzero := cZero_extend hU r hs hzero'
  have hr : ∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^(2*C+B+1) := by
    intro n _
    by_cases h : n ∈ U
    · exact residual_point hC hB' hL (hβ n h) (hpt n h)
    · rw [hs n h,norm_zero]; positivity
  refine ⟨r,⟨fun n hn => hs n (fun h => hn (hU h)),?_,hr,?_⟩,hs,hret⟩
  · rw [sum_zero_extend hU r hs]; exact he
  intro d b K B₀ a S m s v c hd hR hb hk hK hL' hc hB₀ hmi hp hbox hlo hhi hv
  have hab : a ≤ a+K := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hf : Continuous (poly (Ioc (M/2) M) c) := by unfold poly wave; fun_prop
  have hg : Continuous (poly (longClass N Z d b) r) := by unfold poly wave; fun_prop
  apply marked_transfer S m s v _ _ a (a+K) hab hB₀ (by positivity) hmi hp hbox hf hg
  intro i hi hs'
  have hmem := (s i).max'_mem hs'
  have hq : 0 < peak (s i) := by
    rw [peak_def hs']
    exact_mod_cast (hp i hi _ hmem).pos
  have hu : ∀ p ∈ s i, (p:ℝ)<2*peak (s i) := by
    intro p hp'
    have hple : (p:ℝ) ≤ peak (s i) := by
      rw [peak_def hs']
      exact_mod_cast (s i).le_max' p hp'
    linarith
  have hq₁ : (log Y)^((1:ℝ)/10)/2 ≤ log (peak (s i)) := by
    rw [peak_def hs']
    exact hlo i hi _ hmem
  have hq₂ : log (peak (s i)) ≤ (log Y)^((1:ℝ)/5) := by
    rw [peak_def hs']
    exact hhi i hi _ hmem
  simpa only [add_zero] using hsave a 0 (s i) (v i) c r hm hmy hn hny hd hR hb
    (hp i hi) hq hu hq₁ hq₂ (hv i hi) hk hK hL' hc hr hzero

end
end SmoothPred.CResidual

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual Real
open scoped BigOperators Classical

noncomputable def rectW (M Z : ℕ) (c H : ℕ → ℂ) (n : ℕ) :=
  ∑ m ∈ Ioc (M/2) M, c m * rough Z m * H (m*n)

theorem inside_packet_eq {M N Z Z₀ x X l u : ℕ} {c : ℕ → ℂ}
    (hinside : ∀ m ∈ Ioc (M/2) M, c m ≠ 0 →
      ∀ n ∈ Ioc (N/2) N, n ∈ Ioc l u → x < m*n ∧ m*n ≤ X)
    (H β : ℕ → ℂ) :
    (∑ n ∈ longSet N Z₀ ∩ Ioc l u, rectW M Z c H n * β n) =
      ∑ n ∈ longSet N Z₀, p2Weight x X M Z c H (fun _ => l) (fun _ => u) n * β n := by
  rw [← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro n hn
  by_cases h : n ∈ Ioc l u
  · rw [ite_eq_left h]
    congr 1
    unfold rectW p2Weight
    apply sum_congr rfl
    intro m hm
    by_cases hz : c m = 0
    · simp [hz]
    have hp := hinside m hm hz n (mem_filter.mp hn).1 h
    simp [h,hp.1,hp.2]
  · simp [h,p2Weight]

theorem zero_major {Y : ℕ} (h1 : 1 ≤ log Y) (x : ℕ) : MajorZone 1 Y x 0 := by
  have h := Real.one_le_rpow h1 (show (0:ℝ) ≤ 1+4 by norm_num)
  refine ⟨0,1,by decide,by decide,by simpa using h,?_⟩
  simpa using zero_le_one.trans h

variable {ι : Type*}

set_option maxHeartbeats 1200000 in
theorem eventual_inside_projection {κ η σ ρ F P₂ : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hη : 0 < η) (hη₁ : η < 1/4) (hκσ : κ < σ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ) (hF : 0 ≤ F) (hP₂ : 0 ≤ P₂) (Nbands : ℕ)
    {C G P B : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hP : 0 ≤ P) (hB : corrCost C P ≤ B) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let Z := roughCut ρ x
      ∀ (M N R : ℕ) (L : ℝ), vaughanCut x < M → M ≤ Y → 0 < N → N ≤ Y →
      (M:ℝ)^2*Real.exp (bandWidth σ x) ≤ 16*(x:ℝ) →
      (R:ℝ) ≤ (log Y)^F → L ≤ (Y:ℝ)*(log Y)^F →
      ∀ l u : ℕ, ∀ β : ℕ → ℂ,
      (∀ n ∈ longSet N Z ∩ Ioc l u, ‖β n‖ ≤ (log Y)^C) →
      ∃ r : ℕ → ℂ, C8Ready ι Y M N Z R L C G P B r ∧
        (∀ n ∉ longSet N Z ∩ Ioc l u, r n = 0) ∧
        ∀ T ⊆ range Nbands, T.Nonempty →
        ∀ c : ℕ → ℂ, (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ (log Y)^F) →
        (∀ m ∈ Ioc (M/2) M, c m ≠ 0 →
          ∀ n ∈ Ioc (N/2) N, n ∈ Ioc l u → x < m*n ∧ m*n ≤ X) →
        let H := markedBandPhase (localBands κ x) (range Nbands) T Y η 0
        let W := rectW M (roughCut κ x) c H
        ‖(∑ n ∈ longSet N Z ∩ Ioc l u, W n * β n) -
          ∑ n ∈ longSet N Z, W n * r n‖ ≤ (x:ℝ)/(log Y)^P₂ := by
  have hB' : 0 ≤ B := by unfold corrCost at hB; linarith
  have hQ : 0 ≤ C+C+B+P₂ := by positivity
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventual_subset_p1 (ι:=ι) hC hG hP hB,
    eventually_p2_global (show (1:ℝ) ≤ 1 from le_rfl) hκ hκ₁ hη hη₁ hκσ hρ hρ₁ hρσ hF hQ Nbands,
    eventually_short_above,ht.eventually_ge_atTop 1]
    with Y hp1 hp2 hm0 h1 x X hx Z M N R L hm hmy hn hny hfar hR hL l u β hβ
  obtain ⟨r,hc8,hs,hret⟩ := hp1 M N Z R L β (hm0 x X hx M hm) hmy hn hny
    (longSet N Z ∩ Ioc l u) inter_subset_left hβ
  refine ⟨r,hc8,hs,?_⟩
  intro T hT hne c hc hinside H W
  have hl := zero_lt_one.trans_le (show 1 ≤ log Y from h1)
  have hres : (∑ n ∈ longSet N Z ∩ Ioc l u, W n * r n) =
      ∑ n ∈ longSet N Z, W n * r n :=
    sum_subset inter_subset_left (fun n _ h => by rw [hs n h,mul_zero])
  rw [← hres]
  have hatom (i : Index R L) :
      ‖∑ n ∈ longSet N Z ∩ Ioc l u, W n * CResidual.packet i n‖ ≤
        (x:ℝ)/(log Y)^(C+C+B+P₂) := by
    unfold W
    rw [inside_packet_eq hinside]
    exact hp2 x X hx T hT hne 0 (zero_major h1 x) M (Nat.zero_lt_of_lt hm) hfar c hc
      (fun _ => l) (fun _ => u) N R L hR hL i
  refine (hret W _ (by positivity) hatom).trans_eq ?_
  rw [Real.rpow_add hl, Real.rpow_add hl, Real.rpow_add hl]
  field_simp

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 CResidual
open scoped BigOperators Classical

def binGood (w k l u : ℕ) : Prop := l ≤ k*w ∧ (k+1)*w ≤ u

theorem bin_membership {w k n : ℕ} (hw : 0 < w) (hn : 0 < n) :
    (n-1)/w = k ↔ n ∈ Ioc (k*w) ((k+1)*w) := by
  constructor
  · intro h
    have h1 := Nat.div_mul_le_self (n-1) w
    have h2 := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self ((n-1)/w))
    rw [h] at h1 h2
    rw [Nat.succ_eq_add_one] at h2
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro h
    obtain ⟨h1,h2⟩ := mem_Ioc.mp h
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw).mpr (by
      rw [Nat.succ_eq_add_one]; omega))) ((Nat.le_div_iff_mul_le hw).mpr (by omega))

theorem bin_good_mem {w k l u n : ℕ} (hg : binGood w k l u)
    (h : n ∈ Ioc (k*w) ((k+1)*w)) : n ∈ Ioc l u :=
  mem_Ioc.mpr ⟨hg.1.trans_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hg.2⟩

theorem bin_discard (w l u : ℕ) (hw : 0 < w) (S : Finset ℕ) :
    (S.filter (fun n => n ∈ Ioc l u ∧ ¬ binGood w ((n-1)/w) l u)).card ≤ 2*w := by
  have hsub : S.filter (fun n => n ∈ Ioc l u ∧ ¬ binGood w ((n-1)/w) l u) ⊆
      Ioc l (l+w) ∪ Ioc (u-w) u := by
    intro n hn
    obtain ⟨_,hn,hno⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    obtain ⟨h3,h4⟩ := mem_Ioc.mp ((bin_membership hw (Nat.zero_lt_of_lt h1)).mp rfl)
    unfold binGood at hno
    rw [add_mul,one_mul] at h4 hno
    simp only [mem_union,mem_Ioc]; omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ioc,Nat.card_Ioc]
  omega

theorem bin_partition {N J w : ℕ} (hw : 0 < w) (hj : N ≤ J*w) (f : ℕ → ℕ → ℂ) :
    (∑ n ∈ Ioc (N/2) N, f ((n-1)/w) n) =
      ∑ k ∈ range J, ∑ n ∈ Ioc (N/2) N ∩ Ioc (k*w) ((k+1)*w), f k n := by
  have hq (n : ℕ) (hn : n ∈ Ioc (N/2) N) : (n-1)/w ∈ range J := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (by omega))
  rw [← sum_fiberwise_of_maps_to hq (fun n => f ((n-1)/w) n)]
  apply sum_congr rfl
  intro k _
  have he : (Ioc (N/2) N).filter (fun n => (n-1)/w=k) =
      Ioc (N/2) N ∩ Ioc (k*w) ((k+1)*w) := by
    ext n
    rw [mem_filter,mem_inter]
    exact and_congr_right fun hn => bin_membership hw (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)
  rw [← he]
  exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]

theorem bins_error {M N w : ℕ} (hw : 0 < w) (l u : ℕ → ℕ)
    (f : ℕ → ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ m ∈ Ioc (M/2) M, ∀ n ∈ Ioc (N/2) N, n ∈ Ioc (l m) (u m) → ‖f m n‖ ≤ B) :
    ‖(∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (N/2) N,
        if n ∈ Ioc (l m) (u m) then f m n else 0) -
      ∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (N/2) N,
        if binGood w ((n-1)/w) (l m) (u m) then f m n else 0‖ ≤
      (M:ℝ)*(2*w*B) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n:=fun _ => 2*(w:ℝ)*B) ?_).trans ?_
  · intro m hm
    rw [← sum_sub_distrib]
    let D := (Ioc (N/2) N).filter (fun n => n ∈ Ioc (l m) (u m) ∧
      ¬binGood w ((n-1)/w) (l m) (u m))
    have he :
        (∑ n ∈ Ioc (N/2) N, ((if n ∈ Ioc (l m) (u m) then f m n else 0) -
          (if binGood w ((n-1)/w) (l m) (u m) then f m n else 0))) =
        ∑ n ∈ D, f m n := by
      unfold D
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      by_cases hg : binGood w ((n-1)/w) (l m) (u m)
      · have h := bin_good_mem hg ((bin_membership hw
          (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)).mp rfl)
        simp [hg,h]
      · simp [hg]
    rw [he]
    refine (norm_sum_le_of_le D (n:=fun _ => B) (fun n hn =>
      hf m hm n (mem_filter.mp hn).1 (mem_filter.mp hn).2.1)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bin_discard w (l m) (u m) hw (Ioc (N/2) N)) hB
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset Real
open scoped BigOperators Classical

theorem bin_reduction {M N J w : ℕ} (hw : 0 < w) (hj : N ≤ J*w) (l u : ℕ → ℕ)
    (f : ℕ → ℕ → ℂ) {B K : ℝ} (hB : 0 ≤ B)
    (hf : ∀ m ∈ Ioc (M/2) M, ∀ n ∈ Ioc (N/2) N, n ∈ Ioc (l m) (u m) → ‖f m n‖ ≤ B)
    (hbox : ∀ L U : ℕ, ∀ S ⊆ Ioc (M/2) M,
      (∀ m ∈ S, ∀ n ∈ Ioc (N/2) N ∩ Ioc L U, n ∈ Ioc (l m) (u m)) →
      ‖∑ n ∈ Ioc (N/2) N ∩ Ioc L U, ∑ m ∈ S, f m n‖ ≤ K) :
    ‖∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (N/2) N, if n ∈ Ioc (l m) (u m) then f m n else 0‖ ≤
      (J:ℝ)*K+(M:ℝ)*(2*w*B) := by
  have he := bins_error hw l u f hB hf
  rw [norm_sub_rev] at he
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ he)
  rw [sum_comm,bin_partition hw hj
    (fun k n => ∑ m ∈ Ioc (M/2) M, if binGood w k (l m) (u m) then f m n else 0)]
  refine (norm_sum_le_of_le _ (n:=fun _ => K) ?_).trans ?_
  · intro k _
    simp_rw [← sum_filter]
    apply hbox _ _ _ (filter_subset _ _)
    intro m hm n hn
    exact bin_good_mem (mem_filter.mp hm).2 (mem_inter.mp hn).2
  · rw [sum_const,nsmul_eq_mul,card_range]

theorem bin_price {L P x : ℝ} {M N : ℕ} (hL : 40 ≤ L) (hP : 0 ≤ P)
    (hx : 0 ≤ x) (hMN : (M:ℝ)*N ≤ 8*x) (hN : 2*L^(P+5) ≤ (N:ℝ)) :
    let J := ⌈L^(P+5)⌉₊
    let w := N/J + 1
    0 < w ∧ N ≤ J*w ∧
      (J:ℝ)*(x/L^(2*P+10)) + (M:ℝ)*(2*w*L^3) ≤ x/L^P := by
  intro J w
  have hl : 1 ≤ L := by linarith
  have hl0 := zero_lt_one.trans_le hl
  have h1 : L^(P+5) ≤ (J:ℝ) := Nat.le_ceil _
  have h2 : (J:ℝ) ≤ 2*L^(P+5) := by
    have h : (J:ℝ) < L^(P+5)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [Real.one_le_rpow hl (show 0 ≤ P+5 by linarith)]
  have h3 : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hw : (w:ℝ) ≤ 2*((N:ℝ)/L^(P+5)) := by
    have hm : 1 ≤ (N:ℝ)/L^(P+5) := (one_le_div (by positivity)).mpr (by linarith)
    have hr := (Nat.cast_div_le : ((N/J:ℕ):ℝ) ≤ (N:ℝ)/J).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) h1)
    unfold w; rw [Nat.cast_add,Nat.cast_one]; linarith
  refine ⟨by unfold w; positivity,?_,?_⟩
  · rw [Nat.mul_comm]; exact ((Nat.div_lt_iff_lt_mul h3).mp (Nat.lt_succ_self (N/J))).le
  have h5 : L^(P+5) = L^P*L^5 := by
    rw [Real.rpow_add hl0,show (5:ℝ)=↑(5:ℕ) by norm_num,Real.rpow_natCast]
  have h10 : L^(2*P+10) = (L^P*L^5)^2 := by
    rw [← h5,← Real.rpow_mul_natCast hl0.le]
    congr 1; push_cast; ring
  calc
    _ ≤ (2*L^(P+5))*(x/L^(2*P+10)) + (M:ℝ)*(2*(2*((N:ℝ)/L^(P+5)))*L^3) := by gcongr
    _ = 2*x/(L^P*L^5) + 4*((M:ℝ)*N)/(L^P*L^2) := by rw [h10,h5]; field_simp; ring
    _ ≤ 2*x/(L^P*L) + 4*(8*x)/(L^P*L) := by
      have ha : L ≤ L^5 := by simpa using pow_le_pow_right₀ hl (show 1 ≤ 5 by norm_num)
      have hb : L ≤ L^2 := by simpa using pow_le_pow_right₀ hl (show 1 ≤ 2 by norm_num)
      gcongr
    _ ≤ x/L^P := by field_simp; nlinarith

theorem eventually_bin_reduction {P : ℝ} (hP : 0 ≤ P) :
    ∀ᶠ Y : ℕ in atTop, ∀ x M N : ℕ, M*N ≤ 8*x → (Y:ℝ)^((1:ℝ)/10) ≤ N →
    ∀ l u : ℕ → ℕ, ∀ f : ℕ → ℕ → ℂ,
    (∀ m ∈ Ioc (M/2) M, ∀ n ∈ Ioc (N/2) N, n ∈ Ioc (l m) (u m) → ‖f m n‖ ≤ (log Y)^3) →
    (∀ L U : ℕ, ∀ S ⊆ Ioc (M/2) M,
      (∀ m ∈ S, ∀ n ∈ Ioc (N/2) N ∩ Ioc L U, n ∈ Ioc (l m) (u m)) →
      ‖∑ n ∈ Ioc (N/2) N ∩ Ioc L U, ∑ m ∈ S, f m n‖ ≤ (x:ℝ)/(log Y)^(2*P+10)) →
    ‖∑ m ∈ Ioc (M/2) M, ∑ n ∈ Ioc (N/2) N, if n ∈ Ioc (l m) (u m) then f m n else 0‖ ≤
      (x:ℝ)/(log Y)^P := by
  have ht : Tendsto (fun Y : ℕ => Real.log (Y:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (isLittleO_log_rpow_rpow_atTop (P+5) (show (0:ℝ)<1/10 by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hu,ht.eventually_ge_atTop 40]
    with Y hu' hL x M N hMN hN l u f hf hbox
  have hl : 0 < log (Y:ℝ) := by linarith
  change ‖log (Y:ℝ)^(P+5)‖ ≤ 1/2 * ‖(Y:ℝ)^((1:ℝ)/10)‖ at hu'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hu'
  obtain ⟨hw,hj,hprice⟩ := bin_price hL hP (Nat.cast_nonneg x)
    (by exact_mod_cast hMN : (M:ℝ)*N ≤ 8*x) (by linarith)
  exact (bin_reduction hw hj l u f (by positivity) hf hbox).trans hprice
end SmoothPred.L5Box

end
