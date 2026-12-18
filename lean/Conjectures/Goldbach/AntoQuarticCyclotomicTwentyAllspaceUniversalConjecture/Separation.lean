import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Residual

/- Adapted from @zhengjieji, Seven, Parts 022, 024 and 031 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   A sufficient lower bound for the error of the Selberg approximation. -/

open Seven Filter Real Finset NumberField CMGold
open scoped Matrix.Norms.L2Operator Classical BigOperators

namespace Twenty
noncomputable section
namespace WedgeGrid
open Twenty.WedgeWalk Twenty.ConeSelection

namespace Margin

variable (r : Margin)
variable {m k N n A D M Y h : ℕ} {t γ C₀ θ : ℝ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}

section
variable {Γ Ω ι : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype ι] [NeZero k] [NeZero N]
  (G : WedgeGrid m k N γ C)

theorem finish_separated (π₀ : O →+ Γ) (z : O) (T : ℕ) (hm : 0 < m) (hc : 1 ≤ C)
    (F : Fin 4 → Γ → ℝ) (hF : ∀ i x, F i x = 0 ∨ F i x = 1)
    (a : ι → ℝ) (φ : (ℤ × ℤ) → AddChar Γ ℂ → ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ g ∈ unitSquare m T, ∀ ξ i, 0 ≤ φ g ξ i)
    {θ ω p : ℝ} (hpos : 0 ≤ p)
    (hshift : ω + 40 * (C*N) / (unitRadius m T + (1:ℝ)) ≤ (2*r.u) * θ)
    (hgain : ∀ g ∈ unitSquare m T, ∀ i, gain (F i) a (φ g) ≤
      ((4-134*r.u)*p) * (∑ x, F i x ^ 2) + r.u*p*totalMass F)
    (hcost : ∀ g ∈ unitSquare m T, ∀ ξ,
      θ < cost6 (edgeSymbol π₀ z (positions realPeriod) (unitPool m T) ξ) →
      G.localCost π₀ z g ξ ≤ localValue a (φ g ξ) + ω) :
    (𝔼 ξ, highLoss π₀ z (positions realPeriod) (unitPool m T) F θ ξ) ≤
      (4-100*r.u) * p * totalMass F := by
  have hu := r.pos
  have hmain := G.high_aggregate π₀ z T hm hc F hF a φ ha hp (by positivity)
    hshift hgain hcost
  have hmass : 0 ≤ totalMass F := sum_nonneg fun i _ => sum_nonneg fun x _ => by
    rcases hF i x with h|h <;> simp [h]
  apply le_of_mul_le_mul_left _ (show 0 < 1-2*r.u by linarith [r.small])
  have hh : (4-134*r.u)+4*r.u ≤ (1-2*r.u)*(4-100*r.u) := by nlinarith [r.small]
  exact hmain.trans (by linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hpos hmass)])

variable [NeZero D]
theorem gain_separated (π₀ : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (ho : OrderPack D γ) (hk : 36/γ^2 ≤ (k:ℝ)^γ)
    {φ : AddChar Γ ℂ → Fin D → ℝ}
    (hφ : ∀ ξ i, 0 ≤ φ ξ i) (hφ' : ∀ ξ, ∑ i, φ ξ i ≤ 1)
    (hf : ∀ ξ i, φ ξ i ≠ 0 → gateLevel D i ≤ G.localCost π₀ z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → Fin D → ℝ) (b : Fin D → Fin D → ℝ) (hb : RealGram b)
    (hs : ∀ i j, b i j = b j i)
    (S : Finset Γ) (hS : ∀ x ∉ S, ∀ v, P (x + G.axis π₀ z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π₀ z g v) ≠ 0 →
      w (x + G.axis π₀ z g v) = 1 ∧ ∀ i, u x v i = 1)
    {L K p M e V : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hp' : 0 < p) (hM : 0 ≤ M)
    (hV : 0 < V) (hloss : r.Control D γ G.V.card p V M)
    (hdiag : ∀ i, (gateLevel D i)^2 * b i i ≤ L * gateLevel D i)
    (hsmall : ∑ x, w x * gramValue b (fun i => layerTest P (gateLevel D) φ i x) ≤
      K * (∑ x, gramValue b (fun i => layerTest P (gateLevel D) φ i x)) + e)
    (hmain : K*L ≤ (4+65*r.u)*p) (herr : e ≤ r.u*p^2*M)
    (T : Finset Ω) (β : Ω → ℝ)
    (hβ : ∀ x ∈ T, 0 ≤ β x)
    (X Y : Fin D → Fin D → Ω → G.V → ℝ)
    (hc' : ∀ i j, CenterDom S T β (G.diffWeight π₀ z g w u b i j) (X i j) V)
    (hY : ∀ i j, gateLevel D i ≤ gateLevel D j →
      ∀ x ∈ T, ∀ v, |Y i j x v| ≤ (G.V.card:ℝ)^γ)
    (hm : ∀ i j, gateLevel D i ≤ gateLevel D j →
      ∀ (d : Bool) (n : ℕ), 0 < n → n ≤ 4*D →
      2*(n:ℝ)*(gateLevel D i + gateLevel D j) ≤ 4 →
      ∀ f : Slot n → G.V, models d T β (X i j) (Y i j) f ≤
        ModelBound D γ G.V.card d f)
    (hsep : G.Escape π₀ z g (layerTest P (gateLevel D) φ) P w u S
      ((4+66*r.u)*p) (V*(G.V.card:ℝ)^(-2*γ))
      (((4+66*r.u)*p) * (200*r.u*p * ∑ x, P x^2))) :
    gain P (gateLevel D) φ ≤ (4-134*r.u)*p * (∑ x, P x^2) + r.u*p*M := by
  have hu := r.pos
  have hγ : γ ≤ 1 := by linarith [ho.small 0,gateLevel_le (D := D) 0]
  have hn : 1 ≤ (G.V.card:ℝ) := Nat.one_le_cast.mpr G.rows_pos
  have hn' := lt_of_lt_of_le zero_lt_one hn
  suffices gain P (gateLevel D) φ + 200*r.u*p*(∑ x, P x^2) ≤
      (4+66*r.u)*p * (∑ x, P x^2) + r.u*p*M by linarith only [this]
  refine G.gain_residual π₀ z g ho.pos hγ hk (fun i => (gateLevel_pos i).le) gateLevel_le
    hφ hφ' hf P w hw hp u b hb hs S hS hU (δ := G.cold) (by unfold cold; positivity)
    (B := V*(G.V.card:ℝ)^(-2*γ)) (by positivity)
    (fun i j hij => G.pair_count ho hloss.toSizePack i j hij hV S T β _ (X i j) (Y i j) hβ (hc' i j)
      (hY i j hij) (hm i j hij)) hL hK (by positivity)
    (r := (G.V.card:ℝ)^(-γ)) (by positivity) hdiag hsmall ?_ ?_ hsep
  · rw [Fintype.card_fin]
    exact r.budget hloss hn ho.pos hmain
  rw [Fintype.card_fin]
  exact r.error hloss hn' hM herr

end

section


variable (q : ConeSelection m z ε δ c C (scaleT t) h S)
variable [NeZero k] [NeZero N] (G : WedgeGrid m k N γ C₀)

/-- No deletion of the permitted number of centers can make the Selberg
approximation agree with the prime indicator to this accuracy. -/
def Separation (M n : ℕ) [Fintype (Γ n)] (j : Fin 4) (g : ℤ × ℤ)
    (φ : AddChar (Γ n) ℂ → Fin D → ℝ) : Prop :=
  let P := q.F n j
  let τ := (4+66*r.u)*q.density
  let V := q.selPrice (inner t) (r.drawSize t) r.count
  G.Escape (gridMap n) z g (layerTest P (gateLevel D) φ) P
    (q.selMask n (inner t) (q.selSmall M) j)
    (q.selU n (inner t) (r.divisors M t) j (r.levels D t) G g)
    (q.selCenters (inner t) n) τ (V*(G.V.card:ℝ)^(-2*γ))
    (τ * (200*r.u*q.density * ∑ x, P x^2))

theorem estimate_separated [NeZero D] [Fintype (Γ n)]
    (hs : r.Model D M t q G) (ho : OrderPack D γ) (hk : 36/γ^2 ≤ (k:ℝ)^γ)
    (hc : 0 ≤ c) (hn : h + 4*inner t < n)
    (hi : Set.InjOn (gridMap n) (↑q.cell : Set O)) (j : Fin 4) (g : ℤ × ℤ)
    (haxis : ∀ v : G.V, ht (z*(unitScale m g:O)*(v:O)) ≤ inner t)
    {φ : AddChar (Γ n) ℂ → Fin D → ℝ}
    (hφ : ∀ ξ i, 0 ≤ φ ξ i) (hφ' : ∀ ξ, ∑ i, φ ξ i ≤ 1)
    (hf : ∀ ξ i, φ ξ i ≠ 0 → gateLevel D i ≤ G.localCost (gridMap n) z g ξ)
    (hloss : r.Control D γ G.V.card q.density
      (q.selPrice (inner t) (r.drawSize t) r.count) (totalMass (q.F n)))
    {Z : ℝ} (hZ : 0 ≤ Z) (hmain : Z*r.rate M t ≤ (4+65*r.u)*q.density)
    (hsmall : r.Screened q M n j φ Z) (hsep : r.Separation q G M n j g φ) :
    WedgeGrid.gain (q.F n j) (gateLevel D) φ ≤ (4-134*r.u)*q.density * (∑ x, q.F n j x^2) +
      r.u*q.density*totalMass (q.F n) := by
  have hp : ∀ P ∈ r.divisors M t ∪ q.selSmall M, Prime P := fun P hP => (hs.sized P hP).1
  have hP := q.F_indicator hi
  have hm : 0 ≤ totalMass (q.F n) :=
    sum_nonneg fun i _ => sum_nonneg fun x _ => by rcases hP i x with h|h <;> simp [h]
  refine r.gain_separated G (gridMap n) z g ho hk hφ hφ' hf (q.F n j)
    (q.selMask n (inner t) (q.selSmall M) j) (q.selMask_nonneg _ _ _ _)
    (fun x => by rcases hP j x with h|h <;> simp [h])
    (q.selU n (inner t) (r.divisors M t) j (r.levels D t) G g) (r.matrix M D t)
    (selCov_gram (selUpper_prime _ _) _) (fun i l => selCov_symm _ _ _)
    (q.selCenters (inner t) n)
    (fun x hx => q.sel_wedge_outside G g j x hx haxis)
    (fun x _ => q.selPrime_one hn hc hs.sized j G g hs.one x)
    (r.rate_nonneg M t) hZ (q.density_pos hs.pos) hm (q.selPrice_pos hs.box)
    hloss hs.diag hsmall hmain le_rfl
    (q.selSamples (inner t) (r.drawSize t) r.count) (q.selPay (inner t))
    (fun x _ => q.selPay_nonneg _ _)
    (fun i l => q.selX (q.selSmall M) (r.divisors M t) (r.levels D t i) (r.levels D t l) j G g)
    (fun i l => q.selY (q.selSmall M) (r.divisors M t) (r.levels D t i) (r.levels D t l) j G g) ?_
    (fun i l _ x _ => hs.diagY j g i l x) (fun i l _ => hs.bound j g i l) hsep
  intro i l
  refine q.sel_dom _ _ (fun x _ hx _ => q.selDiff_eq hn hp j G g (r.levels D t) i l haxis hx)
    (by omega) hs.draw hs.box

end

def SeparatedTask [NeZero D] (p : Plan m D selWalkPower)
    (q : FiberShell m z ε δ c C t) (a : UnitGridChoice q) [Fintype (Γ a.n)]
    (θ : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N] (G : WedgeGrid m p.k N p.γ p.C),
    t^p.A ≤ (G.V.card:ℝ) → (G.V.card:ℝ) ≤ t^(p.A+1) →
    ∃ φ, GateSystem (D := D) G (gridMap a.n) z (scaleT t) θ φ ∧
    ∃ Z : ℝ, 0 ≤ Z ∧ Z ≤ (1+r.u) * primeDensity (q.selSmall (cutoff D p.A t)) ∧
      ∀ g ∈ unitSquare m (scaleT t), ∀ j, r.Screened q (cutoff D p.A t) a.n j (φ g) Z ∧
        r.Separation q G (cutoff D p.A t) a.n j g (φ g)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem main_separated [NeZero D] (p : Plan m D selWalkPower)
    (hm : 0 < m) (hz : z ≠ 0) (hθ : 0 < θ) (hD : 2*(D:ℝ)⁻¹ ≤ r.u*θ)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hδ : 0 < δ) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (a : UnitGridChoice q)
      [Fintype (Γ a.n)], r.SeparatedTask p q a θ →
      (𝔼 ξ, highLoss (gridMap a.n) z (positions realPeriod) (unitPool m (scaleT t))
        (q.F a.n) θ ξ) ≤ (4-100*r.u) * q.density * totalMass (q.F a.n) := by
  have hpos := r.pos
  filter_upwards [p.schedule hm (by positivity : 0 < 1000*r.u*θ),r.fit p hz hc,axis_small p.A z hm,
    r.volume hδ,scaleT_log,density_floor m hz,slot_level p.A D m z p.long_int,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    r.control p.long p.order.pos, eventually_gt_atTop (0:ℝ)] with t hsch hfit hax hvol hT hd hf htl hct ht q a inst htask
  obtain ⟨N,hN,hshift,G,hl,hu,_⟩ := hsch
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨φ,hφ,Z,hZ,hZ',hsm⟩ := htask G hl hu
  have hs := hfit q G hl hu
  have hi := q.cell_injective a.inj
  have hP := q.F_indicator hi
  have hM : 0 ≤ totalMass (q.F a.n) :=
    sum_nonneg fun j _ => sum_nonneg fun x _ => by rcases hP j x with h|h <;> simp [h]
  have hmain : Z * r.rate (cutoff D p.A t) t ≤ (4+65*r.u) * q.density := by
    exact r.small_main q hf.1 hf.2.1 hZ'
  have hv := hvol (n := a.n) (by linarith only [a.lo,sq_nonneg (unitRoom (scaleT t))])
  have hp := q.density_pos hT.1
  have hp' := hd q
  have hls := hct _ _ _ _ hl hp.le hM hp'
    (q.selPrice_mass hT.1 he he' a.level a.size hv ht hp')
  have hn := inner_size htl hT.2.1 a.lo
  refine r.finish_separated G (gridMap a.n) z (scaleT t) hm p.one (q.F a.n) hP
    (gateLevel D) φ (fun i => (gateLevel_pos i).le) hφ.pos hp.le
    (ω := 2*(D:ℝ)⁻¹) (by linarith only [hD,hshift]) ?_ hφ.cover
  intro g hg j
  exact r.estimate_separated q G hs p.order p.large hc.le hn hi j g
    (hax G p.long.gamma hu g hg) (hφ.pos g hg) (hφ.mass g hg) (hφ.support g hg)
    hls hZ hmain (hsm g hg j).1 (hsm g hg j).2


open Twenty.Window

def SeparatedAt (z : O) (D : ℕ) [NeZero D] (θ : ℝ) : Prop :=
  ∀ᶠ Y : ℕ in atTop, ∀ (p : Plan (freezeStep Y) D selWalkPower) {ε δ c C : ℝ},
    0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c → ∀ᶠ t : ℝ in atTop,
    ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (a : UnitGridChoice q)
      [Fintype (Γ a.n)] {N : ℕ} [NeZero N] (G : WedgeGrid (freezeStep Y) p.k N p.γ p.C),
      t^p.A ≤ (G.V.card:ℝ) → (G.V.card:ℝ) ≤ t^(p.A+1) →
      ∀ g ∈ unitSquare (freezeStep Y) (scaleT t), ∀ j,
        r.Separation q G (cutoff D p.A t) a.n j g (packet G (gridMap a.n) z (scaleT t) D θ g)

def Separated (z : O) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ D : ℕ, ∃ _ : NeZero D, 2*(D:ℝ)⁻¹ ≤ r.u*θ ∧ r.SeparatedAt z D θ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem screened_separated (D : ℕ) [NeZero D] (hz : z ≠ 0) (hθ : 0 < θ) (hsep : r.SeparatedAt z D θ) :
    ∀ᶠ Y : ℕ in atTop, ∀ (p : Plan (freezeStep Y) D selWalkPower) {ε δ c C : ℝ},
      0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c → ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (a : UnitGridChoice q)
        [Fintype (Γ a.n)], r.SeparatedTask p q a θ := by
  obtain ⟨R,hR,hdiag⟩ := diagWave_bounds hz
  have ht : 0 < θ/120 := by positivity
  have ht' := (testPrice_bounds hR θ).1
  filter_upwards [hsep,hdiag,screen_polar hz ht ht' (r.gapBound_pos D) (startRadius D θ),
    r.good_density] with Y hse hs hpol hd p ε δ c C he he' hδ hc
  have hy := freezeStep_pos Y
  filter_upwards [hse p (C:=C) he he' hδ hc,hs (C:=C) he he' hδ hc,hpol D p.A he he' hδ c C,base_band hy z,
    local_band p.A hy z,r.diag D,support_budget,slot_level p.A D _ z p.long_int,
    scaleT_log,(tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (100000:ℝ))]
    with t hse' hE hP hb hl hcov hr hh hT htl q a inst N inst' W hW₀ hW
  let M := cutoff D p.A t
  have hp := q.density_pos hT.1
  have hM : 0 ≤ totalMass (q.F a.n) :=
    le_trans (by positivity) (q.F_mass_lower hT.1 he he' a.level a.size)
  have h₁ : 0 < primeDensity (q.selGood M) :=
    primeDensity_pos fun P hP => (q.selGood_properties hP).1
  have h₂ : 0 < primeDensity (q.selSmall M) :=
    primeDensity_pos fun P hP => (q.selSmall_mem hP).1
  have hρ : primeDensity (q.selGood M) * r.rate M t ≤ (4+65*r.u) * q.density := by
    exact r.small_main q hh.1 hh.2.1 (hd q M)
  have hn := inner_size htl hT.2.1 a.lo
  refine ⟨packet W (gridMap a.n) z (scaleT t) D θ,packet_system _ _ _ _ hθ,
    primeDensity (q.selGood M),h₁.le,hd q M,?_⟩
  intro g hg j
  refine ⟨?_,hse' q a W hW₀ hW g hg j⟩
  refine r.screen q j _ (fun i => (hcov i).2 M) hn hp.le hM hρ ?_
  intro f i l
  have hxy (b : ℝ) : OnEdges a.n (freezeStep Y) (scaleT t) z (θ/120)
      (paired (f i) (f l) b) :=
    packet_edges W z (scaleT t) hθ g (q.F a.n j) i l b
  have htst (b : ℝ) (hb' : |b| ≤ 1) (r : ℕ) (h₀ : startRadius D θ ≤ r)
      (hrt : (r:ℝ)^2400 ≤ t) :
      Prepared q a.n t r (testPrice θ R) (paired (f i) (f l) b) := by
    have hF := hE q a j
    exact packet_prepared q W g j i l hb' hθ hR hM hp.le h₀ (hr h₀ hrt)
      (hb q (gridMap a.n)) (hl q W p.long.gamma hW g hg (gridMap a.n)) hF.1 hF.2
  refine hP q a le_rfl j (f i) (f l) ?_ ?_ ?_ ?_
  · rw [← paired_plus]
    exact hxy _
  · rw [← paired_minus]
    exact hxy _
  · rw [← paired_plus]
    exact htst _ (by norm_num)
  · rw [← paired_minus]
    exact htst _ (by norm_num)


theorem high_separated (hz : z ≠ 0) (h : r.Separated z) :
    HighBoundAt z (4-100*r.u) := by
  intro θ hθ
  obtain ⟨D,hD,hs,he⟩ := h θ hθ
  filter_upwards [r.screened_separated D hz hθ he] with Y hscreen ε δ c C hε hε' hδ hc
  obtain ⟨p⟩ := choose_plan (freezeStep_pos Y) D selWalkPower
  filter_upwards [hscreen p (C:=C) hε hε' hδ hc,
    r.main_separated p (freezeStep_pos Y) hz hθ hs hε hε' hδ hc C] with t hh hp q a inst
  exact hp q a (hh q a)

theorem represents_of_separated (hz : z ≠ 0) (h : r.Separated z) : Represents z :=
  represents_of_high_bound (by linarith [r.pos]) (r.high_separated hz h)

end Margin
end WedgeGrid
end
end Twenty
