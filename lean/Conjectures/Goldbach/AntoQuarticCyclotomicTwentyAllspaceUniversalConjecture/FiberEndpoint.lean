import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Stable
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.FiberShell

/- Adapted from @zhengjieji, Seven, 18 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/
open Seven

-- FiberEndpoint
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Twenty
noncomputable section

namespace ConeSelection

variable {m : ℕ} {z : O} {ε δ c C : ℝ}


set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem grid_probe_eventually (hm : 0 < m) (z : O) (ε δ c C : ℝ)
    {a W ε₀ K₀ : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (he : 0 < ε₀) :
    ∃ R : ℕ, ∃ A : ℝ, 1 ≤ R ∧ 1 ≤ A ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
      ∀ W' ≤ W, q.stableBound g.n W' →
      q.tableBound g.n W K₀ (Real.log t) (lowBase t) R A →
      ∀ i j : Fin 4, i ≠ j → ∀ k : Fin 4,
        fiberWeight (fun y => (q.F g.n k y : ℂ))
          (fiberEvent (edgeLabels (gridMap g.n) z (positions realPeriod)
            (unitPoolEquiv hm (scaleT t)) i j) (a*lowBase t)) ≤ ε₀ * totalMass (q.F g.n) := by
  obtain ⟨v,ρ,B,M,p⟩ := fiber_parameters ha hW he K₀
  obtain ⟨N,hN⟩ := exists_nat_gt B
  obtain ⟨D₁,D₂,h₁,h₂,hd⟩ := two_fiber_aux m N z B
  let _ : ∀ i : D₁, Fact i.val.Prime := fun i => ⟨h₁.prime i i.property⟩
  let _ : ∀ i : D₂, Fact i.val.Prime := fun i => ⟨h₂.prime i i.property⟩
  let R := max 1 (max (auxRowCount D₁) (auxRowCount D₂))
  let A := max 1 (Real.sqrt M)
  have hb (I : Finset ℕ) [∀ i : I, Fact i.val.Prime] :=
    p.box (G := ∀ i : I, (ZMod i.val)ˣ) (unitSide_tendsto hm) (unitSide_tendsto hm)
  refine ⟨R,A,le_max_left _ _,le_max_left _ _,?_⟩
  filter_upwards [scaleT_atTop.eventually (one_of_two_aux h₁ h₂ hd),
    scaleT_atTop.eventually (hb D₁), scaleT_atTop.eventually (hb D₂),
    lowMax_atTop.eventually (eventually_ge_atTop v), eventually_gt_atTop 1]
    with t hx hb₁ hb₂ hv ht
  intro q g _ W' hw hst htable i j hij k
  rcases hx q.D q.hD q.hcard with hd₁|hd₂
  · exact htable.small hm g.level (q.cell_injective g.inj) hW hst hw (lowBase_pos ht).le
      p hv hN.le hd₁ h₁ ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _)
      hb₁ i j hij k
  · exact htable.small hm g.level (q.cell_injective g.inj) hW hst hw (lowBase_pos ht).le
      p hv hN.le hd₂ h₂ ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _)
      hb₂ i j hij k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem grid_low_loss (hm : 0 < m) (hz : z ≠ 0)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ) (hc : 0 < c) (hC : 0 < C) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ W ≥ W₀, ∀ K₀ : ℝ,
    ∃ R : ℕ, ∃ A : ℝ, 1 ≤ R ∧ 1 ≤ A ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
      q.tableBound g.n W K₀ (Real.log t) (lowBase t) R A →
      (𝔼 ξ, lowLoss (gridMap g.n) z (positions realPeriod) (unitPool m (scaleT t)) (q.F g.n)
        (lowCut t) ξ) ≤ 1/100 * q.density * totalMass (q.F g.n) := by
  obtain ⟨W₀,hW₀,hw⟩ := stableBound_eventually hm hz he he' hd hc hC
  obtain ⟨a,b,ha,_,hp⟩ := scaleT_density m hz
  refine ⟨W₀,hW₀,?_⟩
  intro W h K₀
  have hW := hW₀.le.trans h
  obtain ⟨K,u,ε₀,p⟩ := low_parameters (one_div_pos.mpr ha) hW K₀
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
  refine p.loss (gridMap g.n) z (positions realPeriod) (unitPoolEquiv hm (scaleT t)) (q.F g.n)
    (lowBase_pos ht) htp hW hS hD (q.density_pos hlog.1).le
    (binary_mass _ hi) hsmall ?_
  intro v hv hlt i j hij k
  exact htable.edge hm hR hA hv (lowMax_of_lt ht hlt) i j hij k

/-- A larger constant in the tail estimate is harmless. -/
theorem tableBound.mono {T h n : ℕ} {S : Finset ℕ} [Fintype (Γ n)]
    {q : ConeSelection m z ε δ c C T h S} {W V K₀ ℓ t A : ℝ} {R : ℕ}
    (h : q.tableBound n W K₀ ℓ t R A)
    (hS : 0 ≤ totalMass (q.F n)) (hW : W ≤ V) :
    q.tableBound n V K₀ ℓ t R A := by
  intro v hv hv' i j hij k α s u hs hu he
  have hd : 0 ≤ v * Real.sqrt v := by
    by_cases hx : 0 ≤ v
    · exact mul_nonneg hx (Real.sqrt_nonneg _)
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx),mul_zero]
  exact (h v hv hv' i j hij k s u hs hu he).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW hS) hd)

/- For fixed tail constants, only one fixed row bound and one fixed
coefficient bound are needed. The cutoff concerns the unscaled cost. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem grid_represents (hm : 0 < m) (hz : z ≠ 0)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ) (hc : 0 < c) (hC : 0 < C)
    (W K₀ : ℝ) :
    ∃ R : ℕ, ∃ A : ℝ, 1 ≤ R ∧ 1 ≤ A ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
      q.tableBound g.n W K₀ (Real.log t) (lowBase t) R A →
      (𝔼 ξ, highLoss (gridMap g.n) z (positions realPeriod) (unitPool m (scaleT t)) (q.F g.n)
        (lowCut t) ξ) ≤ 3.92 * q.density * totalMass (q.F g.n) →
      Represents z := by
  obtain ⟨V,_,hv⟩ := grid_low_loss hm hz he he' hd hc hC
  obtain ⟨R,A,hR,hA,h⟩ := hv (max V W) (le_max_left _ _) K₀
  refine ⟨R,A,hR,hA,?_⟩
  filter_upwards [h,scaleT_log] with t hl ht
  intro q g _ htable hhigh
  have hi := q.F_indicator (q.cell_injective g.inj)
  have hS : 0 ≤ totalMass (q.F g.n) :=
    le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (binary_mass _ hi 0)
  have hlow := hl q g (htable.mono hS (le_max_right _ _))
  apply q.represents_of_loss ht.1 he he' g.level g.size g.inj
  rw [loss_split _ _ _ _ _ (lowCut t)]
  exact (add_le_add hhigh hlow).trans_eq (by ring)

end ConeSelection
end
end Twenty
end
