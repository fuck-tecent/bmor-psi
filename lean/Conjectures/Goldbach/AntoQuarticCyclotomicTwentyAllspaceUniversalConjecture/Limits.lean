import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Finish
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.WindowFinish

/-!
A sufficient estimate at the four-position threshold for conductor 20.

The finite-group estimates and the sieve are adapted from @zhengjieji's
AgocHighdegZzetaSevenAllspaceUniversalConjecture (108bb05fa).
The variable-error reduction and the signed estimate are adapted from
the conductor 9 MassLimit, Signed, BridgeLimit, LowLimit, TailLimit and
Combined modules, based on CMGoldNine by @quietsmile (394f80a4a).
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/


open Filter CMGold
open scoped Topology Classical

namespace Twenty
open Twenty.ConeSelection Twenty.Aux

private lemma mass_parameter {B : ℝ} (hB : B < 4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/1000 ∧
      (1 + ε) * (max B 0 * (1 + ε)^8) ≤ 4 * (1 - 2 * ε) := by
  let f : ℝ → ℝ := fun x => 4 * (1 - 2 * x) - (1 + x) * (max B 0 * (1 + x)^8)
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : 0 < f 0 := by simpa [f, sub_pos] using (max_lt hB (by norm_num : (0:ℝ) < 4))
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  obtain ⟨x, hx, hy, hz⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (show (0:ℝ) < 1/1000 by norm_num))).and
      (ht.eventually (lt_mem_nhds h₀)))) : ∀ᶠ x in 𝓝[>] (0:ℝ),
        x ∈ Set.Ioi 0 ∧ x < 1/1000 ∧ 0 < f x).exists
  exact ⟨x,hx,hy.le,(sub_pos.mp hz).le⟩

private lemma mass_side {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      (gridSide δ T : ℝ) + 5 * unitRoom T ^ 4 ≤ (1 + ε) * gridSide δ T := by
  have hp := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp unitRoom_tendsto
  filter_upwards [gridSide_bounds hd, eventually_gt_atTop 0,
    hp.eventually (eventually_ge_atTop (5 / (ε * (4 * δ))))] with T hs ht h
  have hu : 5 ≤ ε * (4 * δ) * unitRoom T ^ 4 := (div_le_iff₀' (by positivity)).mp h
  have hh := mul_le_mul_of_nonneg_right hu (pow_pos (unitRoom_pos T) 4).le
  rw [mul_assoc _ (unitRoom T ^ 4), ← pow_add, show 4 + 4 = 8 by decide,
    unitRoom_pow ht, mul_assoc] at hh
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (hh.trans (mul_le_mul_of_nonneg_left hs.2.1 he.le))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem mass_near_four {B : ℝ} (hB : B < 4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/1000 ∧ ∀ {m : ℕ} {z : O} {δ c C : ℝ}, 0 < δ →
      ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t)
        (g : UnitGridChoice q) [Fintype (Γ g.n)],
        B * q.density * Fintype.card (q.Δ g.n) ≤ totalMass (q.F g.n) := by
  obtain ⟨ε,he,he',hnum⟩ := mass_parameter hB
  refine ⟨ε,he,he',?_⟩
  intro m z δ c C hd
  filter_upwards [scaleT_atTop.eventually (mass_side hd he),
    scaleT_atTop.eventually (eventually_gt_atTop 0)] with t hs ht q g inst
  have hc : (Fintype.card (q.Δ g.n) : ℝ) *
      ((frozenLevel m).absNorm * (splitB q.D : ℝ)) = (g.n : ℝ)^8 := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast q.Δ_card g.level
  have hl : 4 * (1 - 2 * ε) * (gridSide δ (scaleT t) : ℝ)^8 ≤
      (1 + ε) * q.price * totalMass (q.F g.n) := by
    rw [F_mass, price, ← mul_assoc]
    exact q.hmass
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg g.n) (g.hi.trans hs) 8
  rw [mul_pow] at hpow
  rw [density, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (q.price_pos ht),
    mul_assoc B, mul_comm _ (Fintype.card (q.Δ g.n) : ℝ), hc, mul_comm (totalMass _)]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
  calc
    _ ≤ (1 + ε) * (max B 0 * ((1 + ε)^8 * (gridSide δ (scaleT t) : ℝ)^8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) hpow (by positivity)
        (le_max_right _ _)) (by positivity)
    _ ≤ 4 * (1 - 2 * ε) * (gridSide δ (scaleT t) : ℝ)^8 := by
      rw [← mul_assoc (max B 0), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ _ := hl.trans_eq (mul_assoc _ _ _)

end Twenty

/- On characters nontrivial on the supporting subgroup retain the signed edge
   contribution. The principal contribution is treated exactly as in the
   positive estimate, even when all four masses are unequal. -/

open Filter Finset
open scoped BigOperators Classical ComplexConjugate
namespace Twenty
open Twenty.ConeSelection Twenty.Aux
noncomputable section

section Finite
variable {G : Type*} [AddCommGroup G] [Fintype G] (π : O →+ G) (z : O) (U : Finset O)
    (F : Fin 4 → G → ℝ) (Δ : AddSubgroup G) (θ : ℝ)

def signedLoss (ξ : AddChar G ℂ) : ℝ :=
  if trivialOn Δ ξ then highLoss π z (positions realPeriod) U F θ ξ
  else if θ < cost6 (edgeSymbol π z (positions realPeriod) U ξ) then
    -edgeForm π z (positions realPeriod) U F ξ else 0

theorem signed_le_high (ξ : AddChar G ℂ) :
    signedLoss π z U F Δ θ ξ ≤ highLoss π z (positions realPeriod) U F θ ξ := by
  unfold signedLoss highLoss
  split
  · exact le_rfl
  split
  · exact offForm_cost6 _ _
  · exact le_rfl

theorem signed_principal (hu : U.Nonempty)
    (hs : ∀ i x, x ∉ Δ → F i x = 0)
    (hd : ∀ i j, ∀ u ∈ U, π (displacement z (positions realPeriod) i j u) ∈ Δ) :
    totalMass F ^ 2 / Fintype.card Δ ≤
      (𝔼 ξ, edgeForm π z (positions realPeriod) U F ξ) +
      (𝔼 ξ, signedLoss π z U F Δ θ ξ) +
      (𝔼 ξ, lowLoss π z (positions realPeriod) U F θ ξ) := by
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib, div_eq_mul_one_div,
    ← trivialOn_density, Finset.mul_expect]
  refine Finset.expect_le_expect fun ξ _ => ?_
  by_cases h : trivialOn Δ ξ
  · rw [ite_eq_left h, mul_one, signedLoss, ite_eq_left h]
    have he := corrected_on_major π z (positions realPeriod) hu F hs hd h
    rcases lt_or_ge θ (cost6 (edgeSymbol π z (positions realPeriod) U ξ)) with h'|h'
    · simp only [highLoss,lowLoss,ite_eq_left h',ite_eq_right h'.not_ge,add_zero,he,le_refl]
    · simp only [highLoss,lowLoss,ite_eq_right h'.not_gt,ite_eq_left h',add_zero,he,le_refl]
  rw [ite_eq_right h, mul_zero, signedLoss, ite_eq_right h]
  rcases lt_or_ge θ (cost6 (edgeSymbol π z (positions realPeriod) U ξ)) with h'|h'
  · simp only [lowLoss,ite_eq_left h',ite_eq_right h'.not_ge,add_neg_cancel,add_zero,le_refl]
  simp only [lowLoss,ite_eq_right h'.not_gt,ite_eq_left h',add_zero]
  rw [add_comm, ← neg_le_iff_add_nonneg]
  exact offForm_cost6 _ _

end Finite

variable {m : ℕ} {z : O} {ε δ c C t θ : ℝ}
def signedTail (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    [Fintype (Γ g.n)] (θ : ℝ) : ℝ :=
  𝔼 ξ, signedLoss (gridMap g.n) z (unitPool m (scaleT t)) (q.F g.n) (q.Δ g.n) θ ξ

theorem signed_le_tail (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    [Fintype (Γ g.n)] (θ : ℝ) : signedTail q g θ ≤ tail q g θ :=
  Finset.expect_le_expect fun _ _ => signed_le_high _ _ _ _ _ _ _

def lowTail (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q)
    [Fintype (Γ g.n)] (θ : ℝ) : ℝ :=
  𝔼 ξ, lowLoss (gridMap g.n) z (positions realPeriod) (unitPool m (scaleT t)) (q.F g.n) θ ξ

set_option maxHeartbeats 850000 in
theorem signed_lower_of_missing {B : ℝ} (hB : 0 < B) (h : ¬ Represents z) (ht : 0 < scaleT t)
    (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)] (θ : ℝ)
    (hm : B * q.density * Fintype.card (q.Δ g.n) ≤ totalMass (q.F g.n)) :
    B * q.density * totalMass (q.F g.n) ≤ signedTail q g θ + lowTail q g θ := by
  have hu : (unitPool m (scaleT t)).Nonempty :=
    (Finset.card_pos.mp (by rw [unitSquare_card]; positivity :
      0 < (unitSquare m (scaleT t)).card)).image _
  have hp := q.density_pos ht
  have hc : (0:ℝ) < Fintype.card (q.Δ g.n) := by positivity
  have hmass : 0 < totalMass (q.F g.n) := lt_of_lt_of_le (by positivity) hm
  have hl : B * q.density * totalMass (q.F g.n) ≤
      totalMass (q.F g.n)^2 / Fintype.card (q.Δ g.n) := by
    rw [le_div_iff₀ hc, mul_right_comm, sq (totalMass _)]
    exact mul_le_mul_of_nonneg_right hm hmass.le
  have hf : (𝔼 ξ, edgeForm (gridMap g.n) z (positions realPeriod)
      (unitPool m (scaleT t)) (q.F g.n) ξ) ≤ 0 := by
    apply le_of_not_gt
    intro hepos
    apply h
    exact represents_of_edge_pos (gridMap g.n) z q.b₀ (positions realPeriod) q.cell
      (unitPool m (scaleT t)) q.P (positions_units realPeriod period_equation)
      (unitPool_units m _) q.P_prime q.P_support (grid_displacement _ _ _ _ g.inj) hepos
  refine (hl.trans (signed_principal _ _ _ _ _ θ hu (q.F_support g.n) (q.displacement_mem g.n))).trans ?_
  exact add_le_add (add_le_of_nonpos_left hf) le_rfl

end
end Twenty

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
namespace Twenty
noncomputable section
namespace Aux
open Twenty.ConeSelection

lemma bridge_cut_limit (b : ℝ) (hb : 0 < b) {D E : ℝ} (hD : 0 < D) (hE : 0 < E) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 8640 * preCost D E * fourthRoot θ ≤ b := by
  let A := 8640 * preCost D E
  have hp : 0 < A := by unfold A preCost; positivity
  let u := min 1 (b/A)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u^4,by positivity,pow_le_one₀ hu.le (min_le_left _ _),?_⟩
  have he : fourthRoot (u^4) = u := by
    rw [fourthRoot,show 4=2*2 by rfl,pow_mul,sqrt_sq (by positivity),sqrt_sq hu.le]
  rw [he,mul_comm]
  exact (le_div_iff₀ hp).mp (min_le_right _ _)

variable {m : ℕ} {z : O} {ε δ c C t D E θ : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma make_bridge_limit {b : ℝ} (hm : 0 < m) (ht : 1000 ≤ t) (hs : SlideReady m z δ t)
    (hd : 0 < midCut t) (hd' : midCut t ≤ θ) (hθ : θ ≤ 1)
    (h₀ : 1/t ≤ midCut t / 10) (hD : 0 < D) (hE : 0 < E)
    (hcost : 8640 * preCost D E * fourthRoot θ ≤ b)
    (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]
    (h₁ : (t^200)⁻¹ ≤ q.density) (hw : WideBound q D) (hp : PreScreen q g E) :
    tail q g (midCut t) ≤ tail q g θ + b * q.density * totalMass (q.F g.n) := by
  let M := q.density * totalMass (q.F g.n)
  have hM : 0 ≤ M := mul_nonneg (q.density_pos hs.scale).le
    (le_trans (sum_nonneg fun _ _ => sq_nonneg _)
      (binary_mass _ (q.F_indicator (q.cell_injective g.inj)) 0))
  have hb : 0 ≤ preCost D E * M := by unfold preCost; positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (θ/midCut t) (by norm_num : (1:ℝ)<2)
  have hc : θ ≤ midCut t * 2^n := by rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hn).le
  refine le_trans (bridge_sequence (tail q g) hd.le hb ?_ hd' n hc) ?_
  · intro u v hu huv hv hv'
    exact highLoss_step _ _ _ _ _ (hd.le.trans hu) hv'
      (mul_nonneg hb (sqrt_nonneg _)) (pre_point q g hm ht hs h₀ h₁ hD hE hw hp
        u hu ((by linarith : u ≤ θ).trans hθ))
  refine add_le_add le_rfl ?_
  have hP := mul_le_mul_of_nonneg_right hcost hM
  have hF := mul_nonneg hb (show 0 ≤ fourthRoot (midCut t) from sqrt_nonneg _)
  unfold M at *
  linarith only [hP,hF]

set_option maxRecDepth 4096 in
theorem bridge_limit (b : ℝ) (hb : 0 < b) (E : ℝ) (hE : 0 < E) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ {m : ℕ} {z : O} {ε δ c C : ℝ}, 0 < m → z ≠ 0 →
      0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      ∀ᶠ t in atTop, Good t → ∀ (q : FiberShell m z ε δ c C t)
        (g : UnitGridChoice q) [Fintype (Γ g.n)], PreScreen q g E → tail q g (midCut t) ≤ tail q g θ + b * q.density * totalMass (q.F g.n) := by
  obtain ⟨D,hD,hw⟩ := wide_bound_eventually
  obtain ⟨θ,hθ,hθ',hh⟩ := bridge_cut_limit b hb hD hE
  refine ⟨θ,hθ,hθ',?_⟩
  intro m z ε δ c C hm hz he he' hδ hc
  filter_upwards [hw (C:=C) hm hz he he' hδ hc,slideReady_eventually hm z hδ,
    bridge_scales (ε:=ε) (δ:=δ) (c:=c) (C:=C) m hz hθ] with t ha hs hb hg q g _ hp
  obtain ⟨ht,hd,hd',h₀,h₁⟩ := hb
  exact make_bridge_limit hm ht hs hd hd' hθ' h₀ hD hE hh q g (h₁ q) (ha hg q) hp

end Aux
end
end Twenty

open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Twenty
noncomputable section
namespace ConeSelection

variable {m : ℕ} {z : O} {ε δ c C : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem grid_low_limit (E : ℝ) (hE : 0 < E) (hm : 0 < m) (hz : z ≠ 0)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ) (hc : 0 < c) (hC : 0 < C) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ W ≥ W₀, ∀ K₀ : ℝ,
    ∃ R : ℕ, ∃ A : ℝ, 1 ≤ R ∧ 1 ≤ A ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
      q.tableBound g.n W K₀ (Real.log t) (lowBase t) R A →
      (𝔼 ξ, lowLoss (gridMap g.n) z (positions realPeriod) (unitPool m (scaleT t)) (q.F g.n)
        (lowCut t) ξ) ≤ E * q.density * totalMass (q.F g.n) := by
  obtain ⟨W₀,hW₀,hw⟩ := stableBound_eventually hm hz he he' hd hc hC
  obtain ⟨a,b,ha,_,hp⟩ := scaleT_density m hz
  refine ⟨W₀,hW₀,?_⟩
  intro W h K₀
  have hW := hW₀.le.trans h
  have hscale : 0 < 100 * E := by positivity
  obtain ⟨K,u,ε₀,p⟩ := low_parameters (div_pos (one_div_pos.mpr ha) hscale) hW K₀
  obtain ⟨R,A,hR,hA,hs⟩ := grid_probe_eventually hm z ε δ c C (K₀:=K₀) p.lower hW p.small
  refine ⟨R,A,hR,hA,?_⟩
  filter_upwards [hs, scaleT_atTop.eventually hw, hp, scaleT_log, eventually_gt_atTop 1]
    with t hs' hw' hp' hlog ht
  intro q g _ htable
  have hsmall := hs' q g W₀ h (hw' q g.n) htable
  have hi := q.F_indicator (q.cell_injective g.inj)
  have hS : 0 ≤ totalMass (q.F g.n) :=
    le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (binary_mass _ hi 0)
  have htp : lowBase t ≤ (1/a) * q.density := by
    rw [lowBase, one_div, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) ha, mul_comm _ a]
    exact (hp' q).1
  have hD : 0 ≤ lowCut t := by
    have hlt := Real.log_pos ht
    unfold lowCut
    positivity
  have htp' : lowBase t ≤ (1/a)/(100*E) * (100*E*q.density) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hscale.ne']
    exact htp
  refine (p.loss (gridMap g.n) z (positions realPeriod) (unitPoolEquiv hm (scaleT t)) (q.F g.n)
    (lowBase_pos ht) htp' hW hS hD (mul_pos hscale (q.density_pos hlog.1)).le
    (binary_mass _ hi) hsmall ?_).trans_eq (by ring)
  intro v hv hlt i j hij k
  exact htable.edge hm hR hA hv (lowMax_of_lt ht hlt) i j hij k

end ConeSelection
end
end Twenty

open Filter Finset Real
open scoped Classical BigOperators
namespace Twenty
noncomputable section
open Twenty.Aux Twenty.ConeSelection

variable {m : ℕ} {z : O} {ε δ c C t b θ : ℝ}

theorem tail_balance (q : FiberShell m z ε δ c C t)
    (g : UnitGridChoice q) [Fintype (Γ g.n)] (x y : ℝ) :
    tail q g x + lowTail q g x = tail q g y + lowTail q g y := by
  unfold tail lowTail
  rw [← loss_split, ← loss_split]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem low_middle_limit (hb : 0 < b) (hm : 0 < m) (hz : z ≠ 0)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, Good t →
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
        lowTail q g (midCut t) ≤ (2*b) * q.density * totalMass (q.F g.n) := by
  obtain ⟨K₀,B,B',hK,hs⟩ := range_exists hm
  have h₀ : 0 < exp (-B)/64 := by positivity
  have h₁ : 0 < exp (-B')/64 := by positivity
  obtain ⟨V,_,hv⟩ := grid_low_limit b hb hm hz he he' hd hc hC
  let W := 4/(exp (-B)/64)
  obtain ⟨R,A,_,hA,ha⟩ := hv (max V W) (le_max_left _ _) K₀
  have hmid := mid_loss_eventually (C:=C) hm hz he he' hd hc.le h₀ h₁ hK hb
  filter_upwards [hs,ha,hmid,ready_all hm hz hc hA,ready_all hm hz hc le_rfl,
    slideReady_eventually hm z hd,scale_log_top.eventually (eventually_ge_atTop (R:ℝ))]
    with t hR hh hh' hr hr' hv hsize
  intro h q g inst
  have hn := grid_pos g
  have hab := hR.tables h hn hsize hr
  have hab' := hR.middle h hn hr'
  have hi := q.F_indicator (q.cell_injective g.inj)
  have hS : 0 ≤ totalMass (q.F g.n) :=
    le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (binary_mass _ hi 0)
  have hL : lowTail q g (lowCut t) ≤ b * q.density * totalMass (q.F g.n) :=
    hh q g ((q.slide_tableBound g hv he he' hc.le h₀ hK hab).mono hS (le_max_right _ _))
  have hM : tail q g (lowCut t) ≤ tail q g (midCut t) + b * q.density * totalMass (q.F g.n) :=
    hh' q g hab'
  linarith only [tail_balance q g (lowCut t) (midCut t), hL, hM]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem low_tail_limit (hb : 0 < b) (hz : z ≠ 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ᶠ Y : ℕ in atTop,
      ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c → 0 < C →
      ∀ᶠ t : ℝ in atTop, Good t →
        ∀ (q : FiberShell (freezeStep Y) z ε δ c C t)
          (g : UnitGridChoice q) [Fintype (Γ g.n)],
          lowTail q g θ ≤ (3*b) * q.density * totalMass (q.F g.n) := by
  obtain ⟨E,hE,hpre⟩ := Sift.last z hz
  obtain ⟨θ,hθ,hθ',hbridge⟩ := bridge_limit b hb E hE
  refine ⟨θ,hθ,hθ',?_⟩
  filter_upwards [hpre] with Y hY ε δ c C he he' hd hc hC
  have hm := freezeStep_pos Y
  filter_upwards [hY he he' hd hc hC, hbridge (C:=C) hm hz he he' hd hc,
    low_middle_limit hb hm hz he he' hd hc hC] with t hp ha hl ht q g inst
  have hh := ha ht q g (hp q g)
  linarith only [tail_balance q g (midCut t) θ, hl ht q g, hh]

end
end Twenty

open Filter CMGold
open scoped Classical BigOperators
namespace Twenty
noncomputable section
open Twenty.ConeSelection Twenty.Aux

/-- The usual upper bound with a variable coefficient. -/
def HighBoundAt (z : O) (B : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∀ᶠ Y : ℕ in atTop,
    ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell (freezeStep Y) z ε δ c C t)
        (g : UnitGridChoice q) [Fintype (Γ g.n)],
      tail q g θ ≤ B * q.density * totalMass (q.F g.n)

theorem high_bound_proved {z : O} (hz : z ≠ 0) : HighBoundAt z 4.9 := by
  intro θ hθ
  rw [show (4.9:ℝ) = 49/10 by norm_num]
  exact Window.high_component hz hθ

/-- Occasional control of the signed Fourier contribution on one admissible grid.
The threshold is chosen separately for each target. -/
def SignedBoundAt (z : O) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/1000 → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∃ᶠ Y : ℕ in atTop,
    ∀ δ c C : ℝ, 0 < δ → 0 < c → 0 < C →
      (∀ᶠ t : ℝ in atTop, ∃ q : FiberShell (freezeStep Y) z ε δ c C t, Nonempty (UnitGridChoice q)) →
      ∃ᶠ t : ℝ in atTop, Good t ∧ ∃ (q : FiberShell (freezeStep Y) z ε δ c C t)
        (g : UnitGridChoice q),
        let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
        signedTail q g θ ≤ B * q.density * totalMass (q.F g.n)

theorem signed_bound_of_high {B : ℝ} {z : O} (h : HighBoundAt z B) :
    SignedBoundAt z B := by
  intro ε he he' θ hθ _
  apply Eventually.frequently
  filter_upwards [h θ hθ] with Y hY δ c C hd hc _ hs
  intro hneg
  obtain ⟨t,hg,⟨q,⟨g⟩⟩,hu,hn⟩ := good_late
    (hs.and ((hY (C:=C) he he' hd hc).and hneg))
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  apply hn
  refine ⟨hg,q,g,(signed_le_tail q g θ).trans ?_⟩
  exact hu q g

theorem signed_bound_proved {z : O} (hz : z ≠ 0) : SignedBoundAt z 4.9 :=
  signed_bound_of_high (high_bound_proved hz)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem represents_of_signed_bound {z : O} {B : ℝ} (hB : B < 4)
    (h : SignedBoundAt z B) : Represents z := by
  by_contra hbad
  have hz : z ≠ 0 := by rintro rfl; exact hbad represents_zero
  let A := (max B 0 + 4) / 2
  have h₀ : max B 0 < 4 := max_lt hB (by norm_num)
  have hA : 0 < A := by unfold A; linarith [le_max_right B (0:ℝ)]
  have hA' : A < 4 := by unfold A; linarith
  have hAB : B < A := by unfold A; linarith [le_max_left B (0:ℝ)]
  let b := (A - B) / 4
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨ε,he,he',hmass⟩ := mass_near_four hA'
  obtain ⟨θ,hθ,hθ',hlo⟩ := low_tail_limit hb hz
  obtain ⟨Y,hY,hY'⟩ := ((h ε he he' θ hθ hθ').and_eventually hlo).exists
  obtain ⟨δ,c,C,hd,hc,hC,hs⟩ := scaleT_unit_grid (freezeStep_pos Y) hz he he'
  obtain ⟨t,⟨hg,q,g,hu⟩,ht,hm,hl⟩ := ((hY δ c C hd hc hC hs).and_eventually
    (scaleT_log.and ((hmass (m:=freezeStep Y) (z:=z) (c:=c) (C:=C) hd).and
      (hY' he he' hd hc hC)))).exists
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  have hp := q.density_pos ht.1
  have hM : 0 < totalMass (q.F g.n) := lt_of_lt_of_le (by positivity) (hm q g)
  have hs' := signed_lower_of_missing hA hbad ht.1 q g θ (hm q g)
  have hu' : signedTail q g θ ≤ B * q.density * totalMass (q.F g.n) := hu
  have hn := mul_pos (mul_pos hb hp) hM
  have hl' := hl hg q g
  unfold b at hn hl'
  linarith only [hs',hu',hl',hn]

theorem represents_of_high_bound {z : O} {B : ℝ} (hB : B < 4)
    (h : HighBoundAt z B) : Represents z :=
  represents_of_signed_bound hB (signed_bound_of_high h)

theorem binary_of_signed_bound
    (h : ∀ z : O, z ≠ 0 → ∃ B : ℝ, B < 4 ∧ SignedBoundAt z B) :
    (by
      classical
      exact
        let P20 : Polynomial ℤ := Polynomial.X ^ 8 - Polynomial.X ^ 6 + Polynomial.X ^ 4 -
          Polynomial.X ^ 2 + 1
        ∀ z : Polynomial ℤ ⧸ Ideal.span ({P20} : Set (Polynomial ℤ)),
          ∃ p q : Polynomial ℤ ⧸ Ideal.span ({P20} : Set (Polynomial ℤ)),
            Prime p ∧ Prime q ∧ p + q = z) := by
  intro P20 z
  apply represents_ringEquiv quotientEquiv
  by_cases hz : quotientEquiv z = 0
  · rw [hz]
    exact represents_zero
  obtain ⟨B,hB,hu⟩ := h _ hz
  exact represents_of_signed_bound hB hu

theorem binary_of_high_bound
    (h : ∀ z : O, z ≠ 0 → ∃ B : ℝ, B < 4 ∧ HighBoundAt z B) :
    (by
      classical
      exact
        let P20 : Polynomial ℤ := Polynomial.X ^ 8 - Polynomial.X ^ 6 + Polynomial.X ^ 4 -
          Polynomial.X ^ 2 + 1
        ∀ z : Polynomial ℤ ⧸ Ideal.span ({P20} : Set (Polynomial ℤ)),
          ∃ p q : Polynomial ℤ ⧸ Ideal.span ({P20} : Set (Polynomial ℤ)),
            Prime p ∧ Prime q ∧ p + q = z) := by
  apply binary_of_signed_bound
  intro z hz
  obtain ⟨B,hB,hu⟩ := h z hz
  exact ⟨B,hB,signed_bound_of_high hu⟩

end
end Twenty
