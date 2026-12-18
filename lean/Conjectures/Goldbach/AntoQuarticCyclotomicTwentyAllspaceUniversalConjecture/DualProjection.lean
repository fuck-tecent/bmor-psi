import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualScale
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.MixedSamples
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.HitSchedule

/-!
Large-conductor Fourier estimates for the conductor-twenty Selberg test.
This combines the unit geometry of @zhengjieji's Seven (108bb05fa)
with the smoothed lattice samples and exact conductor expansion.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Filter Finset CMGold NumberField Real
open scoped Classical BigOperators Topology

namespace Twenty
noncomputable section
open WedgeGrid ConeSelection

namespace DualBudget

variable {m T : ℕ} {θ r κ u : ℝ} {z : O} {ε δ c C : ℝ}

private lemma offsets_norm {k N : ℕ} [NeZero k] {C₀ : ℝ}
    {W : WedgeGrid m k N (θ/40) C₀} (hw : DualReady W T κ)
    (hZ : (nrm z:ℝ) ≤ (T:ℝ)^κ) (g : ℤ × ℤ) (y : O) (v w : W.V) :
    (nrm ((z*(unitScale m g : O)*(v:O)+y) - (z*(unitScale m g : O)*(w:O)+y)):ℝ)
      ≤ (T:ℝ)^(17*κ) := by
  have hu : nrm (unitScale m g : O) = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact ⟨nrm (↑(unitScale m g)⁻¹ : O),by rw [← nrm_mul,Units.mul_inv]; simp [nrm]⟩
  rw [add_sub_add_right_eq_sub,← mul_sub,nrm_mul,nrm_mul,hu,mul_one,Nat.cast_mul]
  have hT : 0 < (T:ℝ) := Nat.cast_pos.mpr hw.positive
  refine (mul_le_mul hZ (hw.pair_norm v w) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [← rpow_add hT,show κ+16*κ=17*κ by ring]

theorem sample_cov (h : DualBudget θ r κ u) (hz : z ≠ 0) :
    ∀ᶠ T : ℕ in atTop, ∀ {m k N : ℕ} [_hk : NeZero k] {C₀ : ℝ}
      {W : WedgeGrid m k N (θ/40) C₀}, DualReady W T κ →
      ∀ {a d l n M N' H : ℕ} {ε δ c C : ℝ} {S₀ : Finset ℕ}
      (q : ConeSelection m z ε δ c C T a S₀)
      {A : Finset (Ideal O)} {S : Finset (Finset (Ideal O))}
      {b : Finset (Ideal O) → ℝ} (g : ℤ × ℤ) (y : O),
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, (P.absNorm:ℝ) ≤ (T:ℝ)^10) →
      S ⊆ selPack A H → (∀ e ∈ S, |b e| ≤ (10 * log T)^16 * 8^e.card) →
      (∀ e ∈ S, b e ≠ 0 → (T:ℝ)^r ≤ ∏ P ∈ e, (P.absNorm:ℝ)) →
      Disjoint A q.selFixed → 0 < d → 0 < l →
      geoConst K * N' ≤ M → H*H * splitB q.D * q.lattice.index < N'^8 →
      (32*M / (l:ℝ))^n * (N':ℝ)^8 ≤ (T:ℝ)^(-100:ℝ) →
      ∀ v w, (∑ x ∈ q.selSamples d l n, q.selPay d x *
        (dualSample (z:=z) W g (dualPiece A S b y) x v *
          dualSample (z:=z) W g (dualPiece A S b y) x w)) ≤
        (if v = w then diag T else 0) + cross r κ T := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (sample_piece_cov (17*κ) h.lower_pos h.depth),
    ((tendsto_rpow_atTop h.depth).comp ht).eventually (eventually_ge_atTop (nrm z:ℝ))]
    with T hs hZ m k N inst C₀ W hw a d l n M N' H ε δ c C S₀ q A S b g y hp hA hS hb
      hmin hfix hd hl hgeo hsize herr v w
  let F (v : W.V) := z*(unitScale m g : O)*(v:O)+y
  have he : F v = F w ↔ v = w := by
    refine ⟨fun h' => Subtype.ext ?_,by rintro rfl; rfl⟩
    exact mul_left_cancel₀ (mul_ne_zero hz (unitScale m g).ne_zero) (add_right_cancel h')
  have h' := hs q (F v) (F w) hp hA hS hb hmin (offsets_norm hw hZ g y v w)
    hfix hd hl hgeo hsize herr
  rw [if_congr he rfl rfl] at h'
  exact (le_abs_self _).trans (by
    simpa only [dualSample,dualPiece,F,add_assoc,diag,cross,Function.comp_apply] using h')

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4096 in
/-- The high-cost Fourier projection of a Selberg conductor piece has arbitrary
logarithmic savings, measured against the mass of the selected primes. -/
theorem piece (h : DualBudget θ r κ u) (hm : 0 < m) (hz : z ≠ 0)
    (hd : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 < c) (hC : 0 < C) (R : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t)
      (g : UnitGridChoice q) [Fintype (Γ g.n)] (j : Fin 4)
      {A : Finset (Ideal O)} {S : Finset (Finset (Ideal O))}
      {b : Finset (Ideal O) → ℝ} {H : ℕ},
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, (P.absNorm:ℝ) ≤ (scaleT t:ℝ)^10) →
      S ⊆ selPack A H → (∀ e ∈ S, |b e| ≤ (10 * log (scaleT t:ℝ))^16 * 8^e.card) →
      (∀ e ∈ S, b e ≠ 0 → (scaleT t:ℝ)^r ≤ ∏ P ∈ e, (P.absNorm:ℝ)) →
      Disjoint A q.selFixed → (H:ℝ)^2 ≤ (scaleT t:ℝ)^(8+u) →
      (𝔼 ξ, globalProjection (gridMap g.n) z m (scaleT t)
        (q.dualLift g.n (dualPiece A S b (shiftedPosition z q.b₀ j))) θ ξ) * t^R ≤
        q.density * totalMass (q.F g.n) := by
  obtain ⟨k,hk,C₀,_,hs⟩ := dual_schedule hm h.pos h.le_one h.depth h.shift
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp scaleT_atTop
  filter_upwards [scaleT_atTop.eventually hs,scaleT_atTop.eventually (h.sample_cov hz),
    ht.eventually h.numeric,hit_schedule h.width h.width_le hd,dual_cell_amplitude hc hC,
    dual_mass_lower m hz hd he he' h.width h.width_le R,boundary_small hd,
    dual_axis_small z,scaleT_log,(tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (100000:ℝ)),eventually_gt_atTop (0:ℝ)]
    with t hs hcov hnum hhit hamp hmass hbd hax hlog ht₀ ht' q g inst j A S b H hp hA hS hb
      hmin hfix hlevel
  obtain ⟨N,hN,W,hw⟩ := hs
  obtain ⟨l,n,N',M,hl,hgeo,herr,hsize,hprice⟩ := hhit q
  have hI : 0 < inner t := Nat.floor_pos.mpr
    (one_le_exp (by positivity : 0 ≤ 0.01*t^100))
  have hn : gridSide δ (scaleT t) + 2*inner t < g.n := by
    have hh := inner_size ht₀ hlog.2.1 g.lo
    omega
  have hX : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr hlog.1
  let y := shiftedPosition z q.b₀ j
  have h₁ := q.dual_projected (r:=n) hw hn hI hl (dualPiece A S b y)
    (by positivity : 0 ≤ (scaleT t:ℝ)^(0.1:ℝ))
    (hamp q j hp hA (hS.trans (filter_subset _ _)) hb) (hax hw h.depth_le)
    (diag_nonneg (scaleT t)) (cross_nonneg hX r κ)
    (fun g' _ => hcov hw q g' y hp hA hS hb hmin hfix hI hl hgeo (hsize H hlevel) herr)
  have h₂ := hnum _ _ (q.selPrice_pos hI).le hprice hbd
  exact (mul_le_mul_of_nonneg_right (h₁.trans h₂) (by positivity : 0 ≤ t^R)).trans (hmass q g)

end DualBudget
end
end Twenty
