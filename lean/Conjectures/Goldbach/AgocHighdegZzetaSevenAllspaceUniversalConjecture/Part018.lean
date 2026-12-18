import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part013
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part017
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part014
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part015
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part003

-- FiberEndpoint
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section

def lowBase (t : ℝ) : ℝ := Real.sqrt (Real.log t) / t^100
def lowCut (t : ℝ) : ℝ := (Real.log t)^3 / t^100
def lowMax (t : ℝ) : ℝ := (Real.log t)^2 * Real.sqrt (Real.log t)

lemma lowMax_atTop : Tendsto lowMax atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    Real.tendsto_log_atTop)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t ht
  exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr ht)

lemma lowBase_pos {t : ℝ} (ht : 1 < t) : 0 < lowBase t := by
  have h := Real.log_pos ht
  have h' := zero_lt_one.trans ht
  unfold lowBase
  positivity

lemma lowCut_eq {t : ℝ} (ht : 1 < t) : lowCut t = lowMax t * lowBase t := by
  rw [lowCut,lowBase,lowMax,← mul_div_assoc,mul_assoc, ← sq (Real.sqrt _),
    Real.sq_sqrt (Real.log_pos ht).le,pow_succ]

set_option maxRecDepth 4096 in
lemma lowMax_of_lt {v t : ℝ} (ht : 1 < t) (hv : 4*v*lowBase t < lowCut t) :
    v ≤ lowMax t := by
  rw [lowCut_eq ht] at hv
  have hu := lt_of_mul_lt_mul_right hv (lowBase_pos ht).le
  have hn : 0 ≤ lowMax t := by unfold lowMax; positivity
  linarith

namespace ConeSelection

variable {m : ℕ} {z : O} {ε δ c C : ℝ}

abbrev FiberShell (m : ℕ) (z : O) (ε δ c C t : ℝ) :=
  ConeSelection m z ε δ c C (scaleT t) (gridSide δ (scaleT t)) (shellSplit m z (scaleT t))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem grid_probe_eventually (hm : 0 < m) (z : O) (ε δ c C : ℝ)
    {a W ε₀ K₀ : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (he : 0 < ε₀) :
    ∃ R : ℕ, ∃ A : ℝ, 1 ≤ R ∧ 1 ≤ A ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
      ∀ W' ≤ W, q.stableBound g.n W' →
      q.tableBound g.n W K₀ (Real.log t) (lowBase t) R A →
      ∀ i j : Fin 6, i ≠ j → ∀ k : Fin 6,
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
        (lowCut t) ξ) ≤ 1/2 * q.density * totalMass (q.F g.n) := by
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
        (lowCut t) ξ) ≤ 5 * q.density * totalMass (q.F g.n) →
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
end Seven
end

-- RealRates
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace ConeSelection

def slideBudget (t : ℝ) := t^100 / 1000
def slideScale (A : ℝ) := ⌊exp (A / 1000)⌋₊

lemma slideBudget_top : Tendsto slideBudget atTop atTop :=
  (tendsto_pow_atTop (by decide : 100 ≠ 0)).atTop_div_const (by norm_num : (0:ℝ) < 1000)

lemma slideRate_top : Tendsto (fun t => exp (slideBudget t / 10000)) atTop atTop :=
  tendsto_exp_atTop.comp (slideBudget_top.atTop_div_const (by norm_num))

lemma slideBudget_large : ∀ᶠ t : ℝ in atTop, t^100 ≤ exp (slideBudget t / 10000) := by
  have ht := slideBudget_top.atTop_div_const (by norm_num : (0:ℝ) < 10000)
  filter_upwards [eventually_gt_atTop 0, ((tendsto_exp_div_pow_atTop 1).comp ht).eventually
    (eventually_ge_atTop 10000000)] with t h h'
  change 10000000 ≤ exp (slideBudget t / 10000) / (slideBudget t / 10000)^1 at h'
  rw [pow_one,le_div_iff₀ (by unfold slideBudget; positivity)] at h'
  exact le_trans (le_of_eq (by unfold slideBudget; ring)) h'

lemma slide_floor {x y : ℝ} (h : y + 1 ≤ x) (hy : 0 ≤ y := by linarith) :
    exp y ≤ (⌊exp x⌋₊ : ℝ) := by
  · have h₁ : 2 * exp y ≤ exp x := by
      refine le_trans ?_ (exp_le_exp.mpr h)
      rw [exp_add,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le
    have h₂ : 1 ≤ exp y := one_le_exp hy
    linarith only [h₁,h₂,Nat.lt_floor_add_one (exp x)]
 
lemma slide_control {A : ℝ} (hA : 1000000 ≤ A) (hgeo : geoConst K ≤ exp (A / 10000)) :
    geoConst K * (⌊exp A⌋₊ : ℝ) ≤ ⌊exp (1.5*A)⌋₊ := by
  refine (mul_le_mul hgeo (Nat.floor_le (exp_pos A).le) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact slide_floor (by linarith)

lemma slide_control_floor {A : ℝ} (hA : 1000000 ≤ A) :
    0 < slideScale A ∧ 0 < ⌊exp (2*A)⌋₊ ∧
    exp (0.0009*A) ≤ (slideScale A:ℝ) ∧
    (slideScale A:ℝ) ≤ exp (0.001*A) := by
  have h := slide_floor (show 0.0009*A + 1 ≤ A / 1000 by linarith)
  have h' := slide_floor (show 1.9*A + 1 ≤ 2*A by linarith)
  refine ⟨Nat.cast_pos.mp ((exp_pos _).trans_le h),
    Nat.cast_pos.mp ((exp_pos _).trans_le h'),h,?_⟩
  exact (Nat.floor_le (exp_pos _).le).trans_eq (by congr 1; ring)

lemma slide_crt_size {A : ℝ} (hA : 1000000 ≤ A) :
    exp (3*A) < (⌊exp A⌋₊ : ℝ)^6 ∧
    (24 * (⌊exp (1.5*A)⌋₊:ℝ) / (⌊exp (2*A)⌋₊:ℝ))^40 * (⌊exp A⌋₊:ℝ)^6 ≤ exp (-4*A) := by
  have hH := slide_floor (show 0.9*A + 1 ≤ A by linarith)
  have hl := slide_floor (show 1.9*A + 1 ≤ 2*A by linarith)
  have hl₀ := (exp_pos _).trans_le hl
  constructor
  · refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le hH 6)
    rw [← exp_nat_mul,exp_lt_exp]
    norm_num
    linarith
  have hB : 24 * (⌊exp (1.5*A)⌋₊:ℝ) / (⌊exp (2*A)⌋₊:ℝ) ≤ exp (-0.3*A) := by
    rw [div_le_iff₀ hl₀]
    refine (mul_le_mul (show 24 ≤ exp 24 by linarith [add_one_le_exp 24])
      (Nat.floor_le (exp_pos _).le) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hB 40)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos A).le) 6)
    (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  norm_num
  linarith

lemma slide_window_cost {A a : ℝ} (hA : 1000000 ≤ A) (ha : exp (-(A/10000)) ≤ a) :
    24 * (⌊exp (0.0003*A)⌋₊:ℝ) / (slideScale A:ℝ) ≤ a^2 / 2 := by
  have hd := (slide_control_floor hA).2.2.1
  rw [div_le_div_iff₀ ((exp_pos _).trans_le hd) (by norm_num)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (show 24 ≤ exp 24 by linarith [add_one_le_exp 24])
    (Nat.floor_le (exp_pos _).le) (Nat.cast_nonneg _) (exp_pos _).le)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (show 2 ≤ exp 2 by linarith [add_one_le_exp 2])
    (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le ha 2) hd (exp_pos _).le
    (sq_nonneg _))
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith

lemma slide_window_bound {t : ℝ} (ht : 0 < t) (ht' : 1 ≤ log t)
    (ha : t^100 ≤ exp (slideBudget t / 10000)) {v : ℝ} (hv : 1 ≤ v) :
    exp (-(slideBudget t/10000)) ≤ v * lowBase t := by
  rw [exp_neg,lowBase,← mul_div_assoc,inv_eq_one_div]
  exact (one_div_le_one_div_of_le (by positivity) ha).trans
    (div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le hv (one_le_sqrt.mpr ht'))
      (by positivity))

theorem slide_disp {m : ℕ} (hm : 0 < m) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ i ∈ unitSquare m (scaleT t),
      ht (unitFrequency m z i) ≤ ⌊exp (0.0003 * slideBudget t)⌋₊ := by
  filter_upwards [slideRate_top.eventually (eventually_ge_atTop (geoConst K * ‖emb z‖)),
    slideBudget_top.eventually (eventually_ge_atTop 1000000), scaleT_log] with t hz hA ht i hi
  let A := slideBudget t
  have hb : ‖emb (unitScale m i : O)‖ ≤ exp (A/10000) := by
    refine (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr ?_
    intro w
    refine (unitSquare₂_conjugates_small hm (unitSquare_sub _ _ hi) w.embedding).trans ?_
    rw [exp_le_exp]
    unfold A slideBudget
    linarith only [ht.2.2,show (0:ℝ) ≤ t^100 by positivity]
  change geoConst K * ‖emb z‖ ≤ exp (A/10000) at hz
  refine (ht_le_norm_emb _).trans ?_
  rw [unitFrequency,emb_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (geoConst_pos K).le).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hz (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact slide_floor (by unfold A; linarith) (by unfold A; linarith)

theorem slide_spacing {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, let A := slideBudget t
      (slideScale A : ℝ) ≤ unitRoom (scaleT t)^2 ∧
      2 * (slideScale A + 40 * ⌊exp (2*A)⌋₊) ≤ gridSide δ (scaleT t) := by
  filter_upwards [slideRate_top.eventually (eventually_ge_atTop (1/δ)),
    slideBudget_top.eventually (eventually_ge_atTop 1000000), scaleT_log,
    scaleT_atTop.eventually (gridSide_bounds hδ)] with t hδ' hA ht h₀
  let A := slideBudget t
  change 1000000 ≤ A at hA
  have hT : 500 * A ≤ log (scaleT t:ℝ) := by
    unfold A slideBudget
    linarith only [ht.2.1]
  have hd := (slide_control_floor hA).2.2.2
  constructor
  · refine hd.trans ?_
    rw [unitRoom, ← exp_nat_mul, exp_le_exp]
    norm_num
    linarith
  have ht' : exp (500*A) ≤ (scaleT t : ℝ) := (exp_le_exp.mpr hT).trans_eq
    (exp_log (Nat.cast_pos.mpr ht.1))
  have h₁ : (slideScale A:ℝ) ≤ exp (2*A) := hd.trans (exp_le_exp.mpr (by linarith))
  have h₂ := Nat.floor_le (exp_pos (2*A)).le
  have h₃ : (2:ℝ) * (slideScale A + 40 * (⌊exp (2*A)⌋₊:ℝ)) ≤ 82 * exp (2*A) := by
    linarith only [h₁,h₂]
  have h₄ : 82 * exp (2*A) ≤ δ * exp (500*A) := by
    rw [← div_le_iff₀' hδ,div_eq_mul_one_div]
    change 1 / δ ≤ exp (A/10000) at hδ'
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (show 82 ≤ exp 82 by linarith [add_one_le_exp 82]) (exp_pos _).le)
        hδ' (by positivity) (by positivity)).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  refine Nat.cast_le (α:=ℝ) |>.mp ?_
  push_cast
  exact h₃.trans (h₄.trans ((mul_le_mul (by linarith : δ ≤ 4 * δ) ht' (exp_pos _).le
    (by positivity)).trans h₀.2.1))

end ConeSelection
end
end Seven
end

-- RealMass
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace ConeSelection

lemma slide_price_budget :
    ∀ᶠ t : ℝ in atTop, shellBudget (scaleT t) ≤ exp (0.001 * slideBudget t) := by
  filter_upwards [scaleT_shell_logs,scaleT_log,slideBudget_top.eventually
    (eventually_ge_atTop (12000000000:ℝ))] with t hlog ht hA
  let A := slideBudget t
  let L := log (shellY (scaleT t):ℝ)
  have hL : L ≤ 12000*A := by
    have h₀ : shellY (scaleT t) ≤ shellX (scaleT t) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by norm_num : 7 ≤ 8)) _
    have h₁ : 0 < shellY (scaleT t) := by have := ht.1; unfold shellY; positivity
    refine (log_le_log (by positivity) (Nat.cast_le.mpr h₀)).trans ?_
    exact hlog.2.1.trans_eq (by unfold A slideBudget; ring)
  have h₁ : 1 ≤ L := by
    have ha : 1 ≤ Real.log (scaleT t:ℝ) := by
      unfold slideBudget at hA
      linarith only [ht.2.1,hA]
    have he : scaleT t ≤ shellY (scaleT t) := by
      unfold shellY
      exact le_trans (by omega : scaleT t ≤ 7 * scaleT t)
        (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    exact ha.trans (log_le_log (Nat.cast_pos.mpr ht.1) (Nat.cast_le.mpr he))
  rw [shellBudget,exp_le_exp]
  change L ^ (1/120:ℝ) ≤ 0.001*A
  refine (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ)/120 ≤ 1/2)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  change 12000000000 ≤ A at hA
  refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
  nlinarith only [hL,mul_le_mul_of_nonneg_left hA (show 0 ≤ A by linarith)]

variable {m T h n : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

lemma slide_prod_le :
    (((∏ p ∈ q.D, (p-1):ℕ):ℝ)^3) ≤ shellBudget T := by
  have hu : 0 < ∏ p ∈ q.D, p := prod_pos fun p hp => (q.D_prime p hp).pos
  have hu' : (∏ p ∈ q.D, (p-1)) ≤ ∏ p ∈ q.D, p := by
    exact prod_le_prod fun p _ => Nat.sub_le p 1
  have hc : (∏ p ∈ q.D, (p-1):ℕ)^3 ≤ splitCost m q.D := by
    exact (Nat.pow_le_pow_left hu' 3).trans ((Nat.pow_le_pow_right hu (by decide : 3 ≤ 6)).trans
      (Nat.le_mul_of_pos_left _ (absNorm_pos (frozenLevel_ne m))))
  exact (show (((∏ p ∈ q.D, (p-1):ℕ):ℝ)^3) ≤ (splitCost m q.D:ℝ) by
    exact_mod_cast hc).trans ((Nat.cast_le.mpr (splitCost_mono q.hS q.hD)).trans q.hbudget)

lemma slide_price (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {h z ε δ c C S}
      (q : ConeSelection m z ε δ c C (scaleT t) h S), q.price ≤ exp (0.01 * slideBudget t) := by
  filter_upwards [slide_price_budget,slideBudget_large,scaleT_shell_logs,
    slideRate_top.eventually (eventually_ge_atTop (dedekindZeta_residue K)),
    slideRate_top.eventually (eventually_ge_atTop (Nat.card (O ⧸ frozenLevel m)ˣ:ℝ)),
    slideBudget_top.eventually (eventually_ge_atTop 1000000)] with t hb ht hl hz hu hA
  intro h z ε δ c C S q
  let A := slideBudget t
  have hlog : Real.log (shellX (scaleT t):ℝ) ≤ exp (0.001*A) := by
    refine hl.2.1.trans ((mul_le_mul (show 12 ≤ exp 12 by linarith [add_one_le_exp 12])
      ht (by positivity) (exp_pos _).le).trans ?_)
    rw [← exp_add,exp_le_exp]
    unfold A
    linarith
  unfold price coneCost
  refine (mul_le_mul hz (mul_le_mul (mul_le_mul hu (q.slide_prod_le.trans hb)
    (by positivity) (exp_pos _).le) hlog (log_natCast_nonneg _) (by positivity))
      (mul_nonneg (by positivity) (log_natCast_nonneg _)) (exp_pos _).le).trans ?_
  simp only [← exp_add,exp_le_exp]
  unfold A
  linarith

lemma slide_mass_price [Fintype (Γ n)] (he : 0 < ε) (he' : ε ≤ 1/1000) :
    (h:ℝ)^6 ≤ q.price * totalMass (q.F n) := by
  have hl : 6 * (1 - 2 * ε) * (h:ℝ)^6 ≤ (1 + ε) * q.price * totalMass (q.F n) := by
    rw [F_mass,price,← mul_assoc]
    exact q.hmass
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
  rw [← mul_assoc (1+ε) q.price]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [he']) (by positivity)) hl

lemma slide_penalty {A r : ℝ} (hA : 1000000 ≤ A) (hr : 0 ≤ r)
    (hr' : r ≤ exp (A/10000)) :
    20*r*(slideScale A:ℝ)^6*(r+1)*exp (-0.1*A)*64 ≤ exp (-0.01*A) := by
  have h₂ : r+1 ≤ exp (1 + A/10000) := by
    rw [exp_add]
    have h₀ : 1 ≤ exp (A/10000) := one_le_exp (by linarith)
    linarith only [h₀,hr',mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (A/10000)).le]
  have h₃ := (slide_control_floor hA).2.2.2
  have h₄ : 20*r ≤ exp 20 * exp (A/10000) :=
    mul_le_mul (by linarith only [add_one_le_exp 20]) hr' hr (exp_pos _).le
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul h₄ (pow_le_pow_left₀ (Nat.cast_nonneg _) h₃ 6) (by positivity) (by positivity))
    h₂ (by positivity) (by positivity)) (exp_pos (-0.1*A)).le)
    (show 64 ≤ exp 64 by linarith only [add_one_le_exp 64]) (by norm_num) (by positivity)).trans ?_
  rw [← exp_nat_mul]
  simp only [← exp_add,exp_le_exp]
  norm_num
  linarith

lemma slide_room [Fintype (Γ n)] {A r : ℝ} (hA : 1000000 ≤ A) (hr : 0 ≤ r)
    (hr' : r ≤ exp (A/10000)) (hp : q.price ≤ exp (0.01*A))
    (hs : 2 * (slideScale A + 40 * ⌊exp (2*A)⌋₊) ≤ h)
    (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ 1/1000) :
    20*r*(slideScale A:ℝ)^6*(r+1)*exp (-0.1*A)*slidePrice h (slideScale A) ⌊exp (2*A)⌋₊ 40 ≤
      totalMass (q.F n) := by
  have hs' : slidePrice h (slideScale A) ⌊exp (2*A)⌋₊ 40 ≤ 64*(h:ℝ)^6 := by
    unfold slidePrice
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _)
      (Nat.cast_le (α:=ℝ) |>.mpr (by omega :
        h + 2 * (slideScale A + 40 * ⌊exp (2*A)⌋₊) ≤ 2 * h)) 6
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow] at h₁
    exact h₁.trans_eq (by norm_num)
  have hM : 0 ≤ totalMass (q.F n) :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (h:ℝ)^6).trans
      (q.slide_mass_price he he')) (q.price_pos ht)
  refine (mul_le_mul_of_nonneg_left hs' (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (slide_penalty hA hr hr') (by positivity)).trans ?_
  rw [show -0.01*A = -(0.01*A) by ring,exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact (q.slide_mass_price he he').trans (mul_le_mul_of_nonneg_right hp hM)

end ConeSelection
end
end Seven
end

-- RealGrid
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace ConeSelection

structure SlideReady (m : ℕ) (z : O) (δ t : ℝ) : Prop where
  pos : 0 < t
  loglarge : 1 ≤ log t
  scale : 0 < scaleT t
  budget : 1000000 ≤ slideBudget t
  large : t^100 ≤ exp (slideBudget t/10000)
  geo : geoConst K ≤ exp (slideBudget t/10000)
  price : ∀ {h ε c C S} (q : ConeSelection m z ε δ c C (scaleT t) h S),
    q.price ≤ exp (0.01 * slideBudget t)
  room : (slideScale (slideBudget t) : ℝ) ≤ unitRoom (scaleT t)^2
  centers : 2 * (slideScale (slideBudget t) + 40 * ⌊exp (2*slideBudget t)⌋₊) ≤ gridSide δ (scaleT t)
  labels : ∀ i j : Fin 6, ∀ w ∈ unitSquare m (scaleT t),
    ht (unitFrequency m (z * direction i j) w) ≤ ⌊exp (0.0003 * slideBudget t)⌋₊

variable {m : ℕ} {z : O} {ε δ c C t : ℝ}

theorem slideReady_eventually (hm : 0 < m) (z : O) (hd : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, SlideReady m z δ t := by
  have hu : ∀ᶠ t : ℝ in atTop, ∀ i j : Fin 6, ∀ w ∈ unitSquare m (scaleT t),
      ht (unitFrequency m (z * direction i j) w) ≤ ⌊exp (0.0003 * slideBudget t)⌋₊ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => slide_disp hm _
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    scaleT_log,slideBudget_top.eventually (eventually_ge_atTop 1000000),slideBudget_large,
    slideRate_top.eventually (eventually_ge_atTop (geoConst K)),slide_price m,
    slide_spacing hd,hu] with t ht hl hs hb hg hgeo hp hr h
  exact ⟨ht,hl,hs.1,hb,hg,hgeo,fun q => hp q,hr.1,hr.2,h⟩

variable (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]
    {N : ℕ} [Fintype (Γ N)] {P : Type*} [Fintype P] (J : P → Ideal O)
    [∀ p, Fintype (O ⧸ J p)] [∀ p, Nontrivial (O ⧸ J p)]
    (hj : ∀ p, principalGrid N ≤ J p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
theorem slide_grid (ht : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hc : 0 ≤ c) (hl : principalGrid N ≤ principalGrid g.n)
    (hN : g.n ≤ N) (hJ : ∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*scaleT t))^6)
    (hcop : Pairwise (Function.onFun IsCoprime J))
    {R₁ : ℝ} (hR : R₁ ≤ 0.01 * slideBudget t)
    (hb : sieveB (fun p => O ⧸ J p) ≤ 0.005 * slideBudget t)
    (hb₀ : 0 < sieveB (fun p => O ⧸ J p))
    (hr : gainRate (fun p => O ⧸ J p) ≤ t^100)
    {v : ℝ} (hv : 1 ≤ v) (i j j₀ : Fin 6) {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ)
    (hu : ∀ r ∈ s, ∑ w ∈ unitSquare m (scaleT t), ‖u r w‖^2 ≤ 3 * (unitSquare m (scaleT t)).card / 2)
    (f : AddChar (Γ N) ℂ → ℝ)
    (hf : ∀ ξ ∈ tableEvent N (z * direction i j) m (scaleT t) s u (2*(v * lowBase t)), 2 ≤ f ξ)
    (k : ℕ) (hcert : ∀ y ≤ (0:ℝ), ∃ U,
      RowCertificate (fun p => O ⧸ J p) (slideMap J hj)
        (chargeSet (fun p => O ⧸ J p) (slideBudget t + R₁))
        (fun ξ => rampDiag f (gainRate (fun p => O ⧸ J p)) ξ - y)
        (penaltyRate (fun p => O ⧸ J p) k) (rampMask (fun p => O ⧸ J p) (slideMap J hj) k f)
        (exp (-0.1 * slideBudget t)^2) U) :
    gainRate (fun p => O ⧸ J p) *
      fiberWeight (q.slideSource g.n j₀)
        (tableEvent g.n (z * direction i j) m (scaleT t) s u (4*v*lowBase t)) ≤
      4 * totalMass (q.F g.n) := by
  let A := slideBudget t
  let F := fun p => O ⧸ J p
  have hA : 1000000 ≤ A := ht.budget
  have hA₀ : 0 ≤ A := by linarith
  have h₀ : gridSide δ (scaleT t) + 2*slideScale A < g.n := by
    refine Nat.cast_lt (α:=ℝ) |>.mp ?_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact lt_of_le_of_lt (by gcongr; exact ht.room) g.lo
  have hN' : slideScale A < N := by omega
  have hd := (slide_control_floor hA).1
  have hr₀ := (gainRate_pos F).le
  have hM := q.slide_room (n:=g.n) hA hr₀ (hr.trans ht.large) (ht.price q)
    ht.centers ht.scale he he'
  have hq : ∀ I ∈ chargeSet F (A+R₁), ∀ I' ∈ chargeSet F (A+R₁),
      (∏ p ∈ I ∪ I', Fintype.card (F p)) < ⌊exp A⌋₊^6 := by
    intro I hi I' hi'
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (union_volume F hA₀ hR hi hi').trans_lt (slide_crt_size hA).1
  have hL : ((realLabels F (chargeSet F (A+R₁))).card:ℝ) * exp (-4*A) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (labels_bound F hA₀ hR hb) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith
  have hw := slide_window_bound ht.pos ht.loglarge ht.large hv
  rw [mul_assoc 4 v]
  exact q.slide_final hl J hj h₀ hN' hc hJ hcop hd (slide_control_floor hA).2.1
    (slide_control hA ht.geo) hq (exp_pos _).le (slide_crt_size hA).2 hL hr₀
    (exp_pos _) (exp_le_one_iff.mpr (by unfold A; linarith [ht.budget])) hM _ _ _
    (ramp_lower f hr₀) (penaltyRate_pos F hb₀ k).le (ramp_fixed F (slideMap J hj) k f)
    (fun y hy => hcert y hy.2) j₀ _ _ (ramp_upper f hr₀ hf)
    (slide_table hl hN' hd ((exp_pos _).trans_le hw) (slide_window_cost hA hw)
      m (scaleT t) _ (ht.labels i j) s u hu _)

end ConeSelection
end
end Seven
end

-- RealTable
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace ConeSelection

/-- Local data for a weighted finite list of frequencies. The choice of
auxiliary ideals and of the large local grid can vary with the list. -/
def SlideInput (n : ℕ) (c t c₀ v : ℝ) (m : ℕ) (z' : O)
    {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ) : Prop :=
  ∃ (N : ℕ) (_ : Fintype (Γ N)) (P : Type) (_ : Fintype P)
    (J : P → Ideal O) (_ : ∀ p, Fintype (O ⧸ J p)) (_ : ∀ p, Nontrivial (O ⧸ J p))
    (hj : ∀ p, principalGrid N ≤ J p) (R₁ : ℝ) (f : AddChar (Γ N) ℂ → ℝ) (k : ℕ),
      principalGrid N ≤ principalGrid n ∧ n ≤ N ∧
      (∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*scaleT t))^6) ∧
      Pairwise (Function.onFun IsCoprime J) ∧ R₁ ≤ 0.01 * slideBudget t ∧
      sieveB (fun p => O ⧸ J p) ≤ 0.005 * slideBudget t ∧
      0 < sieveB (fun p => O ⧸ J p) ∧ gainRate (fun p => O ⧸ J p) ≤ t^100 ∧
      c₀ * v * sqrt v ≤ gainRate (fun p => O ⧸ J p) ∧
      (∀ ξ ∈ tableEvent N z' m (scaleT t) s u (2*(v * lowBase t)), 2 ≤ f ξ) ∧
      ∀ y ≤ (0:ℝ), ∃ U, RowCertificate (fun p => O ⧸ J p) (slideMap J hj)
        (chargeSet (fun p => O ⧸ J p) (slideBudget t + R₁))
        (fun ξ => rampDiag f (gainRate (fun p => O ⧸ J p)) ξ - y)
        (penaltyRate (fun p => O ⧸ J p) k) (rampMask (fun p => O ⧸ J p) (slideMap J hj) k f)
        (exp (-0.1 * slideBudget t)^2) U

def SlideSupply (n : ℕ) (c t c₀ K₀ : ℝ) (m : ℕ) (z : O) (R : ℕ) (A : ℝ) : Prop :=
  ∀ v : ℝ, K₀ ≤ v → v ≤ lowMax t → ∀ i j : Fin 6, i ≠ j →
    ∀ {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ), s.card ≤ R →
      (∀ r ∈ s, ∀ w ∈ unitSquare m (scaleT t), ‖u r w‖ ≤ A) →
      (∀ r ∈ s, ∑ w ∈ unitSquare m (scaleT t), ‖u r w‖^2 ≤
        3 * (unitSquare m (scaleT t)).card / 2) →
      SlideInput n c t c₀ v m (z * direction i j) s u

lemma slide_divide {v r c₀ M W : ℝ} (hv : 1 ≤ v) (hc : 0 < c₀)
    (h : c₀*v*sqrt v ≤ r) (hw : 0 ≤ W) (h₁ : r*W ≤ 4*M) :
    W ≤ 4/c₀ * M / (v * sqrt v) := by
  have hp : 0 < v := zero_lt_one.trans_le hv
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ hc]
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h hw).trans h₁)

variable {m : ℕ} {z : O} {ε δ c C t c₀ K₀ : ℝ}
    (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem slide_tableBound (ht : SlideReady m z δ t) (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hc : 0 ≤ c) (hc₀ : 0 < c₀) (hK : 1 ≤ K₀) {R : ℕ} {A : ℝ}
    (h : SlideSupply g.n c t c₀ K₀ m z R A) :
    q.tableBound g.n (4/c₀) K₀ (log t) (lowBase t) R A := by
  intro v hv hv' i j hij j₀ α s u hs hu hu'
  obtain ⟨N, hN₀, P, hP, J, hF, hf₀, hj, R₁, f, k, hl, hN, hJ, hcop,
    hR, hb, hb₀, hr, hgain, hf, hcert⟩ := h v hv hv' i j hij s u hs hu hu'
  exact slide_divide (hK.trans hv) hc₀ hgain (fiber_weight_nonneg _ _)
    (q.slide_grid g J hj ht he he' hc hl hN hJ hcop hR hb hb₀ hr (hK.trans hv)
      i j j₀ s u hu' f hf k hcert)

end ConeSelection
end
end Seven
end

-- SignalReady
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open ConeSelection
def baseBox (m : ℕ) (t : ℝ) := unitSquare m (scaleT t)
def wideBox (m : ℕ) (t : ℝ) := unitSquare₂ m (scaleT t)
def rankSize (m : ℕ) (t : ℝ) : ℝ := (baseBox m t).card
def threshold (m : ℕ) (t v : ℝ) := v * lowBase t * rankSize m t

structure Ready (m : ℕ) (z : O) (t c A : ℝ) : Prop where
  index : 0 < m
  unit : z ≠ 0
  scale : 1 ≤ log t
  pos : 0 < t
  cost : 2*unitIndexCost m ≤ log (t^100)
  card : t^100 / (2 * unitIndexCost m) ≤ sqrt (rankSize m t)
  total : ((wideBox m t).card:ℝ) ≤ 16*(t^100)^2
  cubic : ∀ j ∈ wideBox m t, cubicHeight (unitScale m j) ≤ exp (1*t^100)
  house : ∀ σ : K →+* ℂ, ∀ j ∈ baseBox m t, ‖σ (unitFrequency m z j)‖ ≤ exp (t^100)
  geo : CMGold.geoConst K ≤ exp (t^100)
  weight : 1 ≤ A
  cap : A^200 ≤ log (t^100)
  height : ∀ j ∈ baseBox m t, CMGold.ht (unitFrequency m z j) ≤ exp (t^100/2)
  width : exp (t^100/100000) < (c*(8*scaleT t))^6
  moments : MomentScale t 1 A

variable {m : ℕ} {z : O} {t c A v : ℝ}
theorem unitIndexCost_one (hm : 0 < m) : 1 ≤ unitIndexCost m := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) h) unitGridConst_one

variable (a : Ready m z t c A)
include a

theorem Ready.count : rankSize m t ≤ 16*(t^100)^2 :=
  (Nat.cast_le.mpr (Finset.card_le_card (unitSquare_sub m (scaleT t)))).trans a.total

lemma Ready.count_pos : 0 < rankSize m t := by
  unfold rankSize baseBox
  rw [unitSquare_card]
  positivity

lemma Ready.gain : t^100 ≤ log (t^100) * sqrt (rankSize m t) := by
  rw [mul_comm]
  exact ((div_le_iff₀ (mul_pos (by norm_num) (unitIndexCost_pos a.index))).mp a.card).trans
    (mul_le_mul_of_nonneg_left a.cost (sqrt_nonneg _))

lemma Ready.base (hv : 1 ≤ v) : 0 < v * lowBase t := by
  have ht := a.pos
  have hl := a.scale
  have hp : 0 < log t := by linarith
  have hv' : 0 < v := by linarith
  unfold lowBase
  positivity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
lemma Ready.thresh (hv : 1 ≤ v) : 0 < threshold m t v :=
  mul_pos (a.base hv) a.count_pos

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
lemma Ready.lower (hv : 1 ≤ v) :
    v * sqrt (log t) * t^100 / (2 * unitIndexCost m)^2 ≤ threshold m t v := by
  have ht := a.pos
  have hc := unitIndexCost_pos a.index
  have he := pow_le_pow_left₀ (by positivity) a.card 2
  rw [sq_sqrt a.count_pos.le] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (a.base hv).le)
  rw [lowBase]
  field_simp
  exact le_rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
lemma Ready.derivative {b R S : ℝ} {k : ℕ} (s : Region (t^100) b R S k)
    (hv : 1 ≤ v) (u : ℤ × ℤ → ℂ) (hu : ∀ i ∈ baseBox m t, ‖u i‖ ≤ A) :
    (∑ j ∈ baseBox m t, ‖u j‖ * (2*Real.pi*CMGold.ht (unitFrequency m z j))) ≤
      exp (t^100)*threshold m t v := by
  let L := t^100
  have hp := s.positive
  have hA : A ≤ L := (le_self_pow₀ a.weight (by decide : 200 ≠ 0)).trans
    (a.cap.trans (s.small.trans (by unfold L; linarith)))
  have hπ : 2*Real.pi ≤ L := by unfold L; linarith only [s.big,pi_lt_four]
  have h₁ : (1:ℝ)/L ≤ v*lowBase t := by
    rw [lowBase,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le hv
      (one_le_sqrt.mpr a.scale)) hp.le
  have h₂ : L * (L * exp (L/2)) ≤ exp L * (1/L) := by
    have he : L^3 ≤ exp (L/2) := exp_bound hp (by push_cast; unfold L; linarith only [s.small,hp])
    rw [show exp L * (1/L) = exp L/L by ring,le_div_iff₀ hp]
    apply le_trans (b := exp (L/2)*exp (L/2))
    · exact (le_of_eq (by ring : L * (L * exp (L/2)) * L = L^3 * exp (L/2))).trans
        (mul_le_mul_of_nonneg_right he (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ (exp_pos L).le)
  rw [threshold,rankSize,← mul_assoc,mul_comm _ ((baseBox m t).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j hj => le_trans ?_ h₃
  have hl : 0 < L := hp
  exact mul_le_mul ((hu j hj).trans hA)
    (mul_le_mul hπ (a.height j hj) (CMGold.ht_nonneg _) hl.le)
    (mul_nonneg (by positivity) (CMGold.ht_nonneg _)) hl.le

omit a in
lemma scale_log_top : Tendsto (fun t : ℝ => log (t^100)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_pow_atTop (by decide : 100 ≠ 0))

omit a in
set_option maxRecDepth 4096 in
theorem ready_width (hc : 0 < c) : ∀ᶠ t : ℝ in atTop,
    exp (t^100/100000) < (c*(8*scaleT t))^6 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),scaleT_log,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (-4 * log c))]
    with t ht hs hb
  have he : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr hs.1
  have hf : 0 < t^100 := pow_pos ht _
  rw [← lt_log_iff_exp_lt (by positivity),log_pow,log_mul hc.ne' (by positivity),
    log_mul (by norm_num) he.ne',Nat.cast_ofNat]
  linarith only [hb,hs.2.1,hf,log_nonneg (by norm_num : (1:ℝ) ≤ 8)]

omit a in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem ready_eventually (hm : 0 < m) (hz : z ≠ 0) (hc : 0 < c) (ha : 1 ≤ A) :
    ∀ᶠ t : ℝ in atTop, Ready m z t c A := by
  have ht : Tendsto (fun t : ℝ => exp (t^100/2)) atTop atTop :=
    tendsto_exp_atTop.comp
      ((tendsto_pow_atTop (by decide : 100 ≠ 0)).atTop_div_const (by norm_num))
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    scale_log_top.eventually (eventually_ge_atTop (2*unitIndexCost m)),
    scale_log_top.eventually (eventually_ge_atTop (A^200)),scaleT_card hm,scaleT_log,
    ht.eventually (eventually_ge_atTop (NumberField.house (z:K))),
    ht.eventually (eventually_ge_atTop (CMGold.geoConst K)),slide_disp hm z,
    ready_width hc,moment_scale_eventually 1 A] with t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hp : 0 < t^100 := pow_pos h1 _
  refine ⟨hm,hz,h2,h1,h3,h5.1,h5.2.2.1.trans ?_,?_,?_,h8.trans (exp_le_exp.mpr ?_),
    ha,h4,?_,h10,h11⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg hp.le (unitIndexCost_pos hm).le) (div_le_self hp.le (unitIndexCost_one hm)) 2)
      (by norm_num)
  · rw [one_mul]
    exact h5.2.2.2
  · intro σ j hj
    refine (unitSquare₂_constant hm (unitSquare_sub _ _ hj) z σ).trans
      ((mul_le_mul_of_nonneg_right h7 (exp_pos _).le).trans ?_)
    rw [← exp_add,exp_le_exp]
    linarith only [h6.2.2,hp]
  · linarith
  intro j hj
  refine (h9 _ hj).trans ((Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr ?_))
  unfold slideBudget
  linarith only [hp]

end Aux
end
end Seven
end

-- SignalApply
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open ConeSelection

variable {t v c A R S c₀ : ℝ} {m k n : ℕ} {z : O} {α : Type} {s : Finset α}
    {u : α → ℤ × ℤ → ℂ} {r : ℚ}

structure Table (m : ℕ) (t A : ℝ) {α : Type} (s : Finset α)
    (u : α → ℤ × ℤ → ℂ) : Prop where
  count : (s.card:ℝ) ≤ log (t^100)
  point : ∀ d ∈ s, ∀ i ∈ baseBox m t, ‖u d i‖ ≤ A
  square : ∀ d ∈ s, ∑ i ∈ baseBox m t, ‖u d i‖^2 ≤ 3 * rankSize m t / 2

def testSet (m : ℕ) (z : O) (D : ℕ) (B : Finset (ℤ × ℤ)) :=
  sparseDifferences B (unitFrequency m z) ∪ shortWindow B (unitFrequency m z) (2*D+2)

theorem test_finite (m : ℕ) (z : O) (D : ℕ) (B : Finset (ℤ × ℤ)) :
    (testSet m z D B).Finite :=
  (sparse_differences_finite _ _).union (shortWindow_finite _ _ _)

def Rare (m : ℕ) (z : O) (t v S : ℝ) (k D : ℕ) {α : Type} (s : Finset α)
    (u : α → ℤ × ℤ → ℂ) : Prop :=
  ∀ (N : ℕ) [Fintype (GridGroup N)],
    Set.InjOn (gridMap N) (testSet m z D (baseBox m t)) →
    chance (fun x : AddChar (GridGroup N) ℂ =>
      1/4 ≤ tableSignal (baseBox m t) m z s u (threshold m t v) x) ≤ exp (-10*(k+1:ℝ)*S)

variable [∀ p : Index R S, Fintype (residue p)] [∀ p : Index R S, Nontrivial (residue p)]
    (a : Ready m z t c A) (w : Table m t A s u)
    (g : Region (t^100) (sieveB (residue (R := R) (S := S))) R S k)

lemma slide_zero (hj : ∀ p : Index R S, principalGrid n ≤ ideal p) (p : Index R S)
    (y : O) (h : slideMap ideal hj p (gridMap n y) = 0) : y ∈ ideal p :=
  Ideal.Quotient.eq_zero_iff_mem.mp h

include a w g

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem Ready.sector [Fintype (GridGroup n)]
    (hr : |logBeta / logAlpha - (r:ℝ)| < 1 / (r.den : ℝ)^2) (ht : scaleLength r.den = t^100)
    (hv : 1 ≤ v) (hp : Paid (t^100) (threshold m t v) k)
    (hj : ∀ p : Index R S, principalGrid n ≤ ideal p)
    (hi : Set.InjOn (gridMap n)
      (testSet m z (2*sampleOrder (t^100) k) (wideBox m t)))
    (β : AddChar (GridGroup n) ℂ) :
    SectorEstimate residue (slideMap ideal hj)
      (fun x => 1 ≤ tableSignal (baseBox m t) m z s u (threshold m t v) x)
      β (feeRank (t^100)) k (log (t^100)^(10*k))⁻¹ := by
  have he : angleGap R = angleRad R ^ 2 := by
    rw [angleGap,angleRad,sq,← exp_add]
    congr 1
    ring
  exact signal_sector residue (slideMap ideal hj) ideal (fun _ _ h => coprime h) norm_lower
    (slide_zero hj) hr a.moments ht a.index a.unit (unitSquare_sub _ _)
    (fun _ hb _ hi => unitSquare_add hb hi) le_rfl a.cubic (exp_pos _).le a.house g.sample
    (g.moment_room rfl) (hi.mono Set.subset_union_left) (hi.mono Set.subset_union_right)
    (g.scale a.count a.gain (a.thresh hv) hp) g.moment_cover g.level.mass
    (by positivity : 0 ≤ 2*exp (-R)) tiny g.gap_price (exp_pos _)
    he g.gap_small g.radius_small (Nat.lt_succ_self _) (g.angle_price (g.units a.count))
    (low_price_paid a.total) (top_price_paid a.count) a.weight w.point w.square w.count a.cap β

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem Ready.slide {D : ℕ} (hn : 0 < n)
    (hr : |logBeta / logAlpha - (r:ℝ)| < 1 / (r.den : ℝ)^2) (ht : scaleLength r.den = t^100)
    (hv : 1 ≤ v) (hp : Paid (t^100) (threshold m t v) k)
    (hg : c₀*v*sqrt v ≤ gainRate (residue (R := R) (S := S)))
    (htail : Rare m z t v S k D s u) :
    SlideInput n c t c₀ v m z s u := by
  obtain ⟨N,hN,hN',hj,hf,hi⟩ := compatible_grid hn R S
    ((test_finite m z D (baseBox m t)).union
      (test_finite m z (2*sampleOrder (t^100) k) (wideBox m t)))
  let _ : NeZero N := ⟨(hn.trans_le hN).ne'⟩
  let _ : Fintype (GridGroup N) := Fintype.ofFinite _
  let f := tableSignal (n:=N) (baseBox m t) m z s u (threshold m t v)
  refine ⟨N,inferInstance,Index R S,inferInstance,ideal,inferInstance,inferInstance,hj,
    S,f,k,hN',hN,?_,fun _ _ h => coprime h,g.level.conditions.room,g.level.conditions.size,
    g.level.mass,?_,hg,fun ξ hξ => signal_event (a.base hv) hξ,?_⟩
  · intro p
    exact ⟨nontop p,((data p).2.2.trans (exp_le_exp.mpr g.last)).trans_lt a.width⟩
  · exact (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 64)).trans g.level.ele
  intro y hy
  refine Level.certificate residue (slideMap ideal hj) g.level g.index g.upper g.lower
    (fun p => (charge_range p).1) (fun p => (charge_range p).2) tiny
    (a.sector w g hr ht hv hp hj (hi.mono Set.subset_union_right)) ideal
    (fun _ _ h => coprime h) norm_lower (slide_zero hj) a.geo ?_
    (htail N (hi.mono Set.subset_union_left)) hy
  exact signal_step (a.thresh hv) (exp_pos _).le
    (fun d hd => a.derivative g hv (u d) (w.point d hd))

end Aux
end
end Seven
end

-- LowBand
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

def lowK (v : ℝ) := ⌈10*log v⌉₊
def lowStart (t v : ℝ) := 1000000 * lowK v * log (t^100)
abbrev lowEnd (t v : ℝ) := bandTop (lowStart t v) v
def lowOrder (t v : ℝ) := ⌈100 * (lowK v + 1:ℝ) * lowEnd t v⌉₊
def unitFactor (m : ℕ) := 2 * unitIndexCost m

variable {m : ℕ} {t v C : ℝ}

lemma factor_one (hm : 0 < m) : 1 ≤ unitFactor m :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (unitIndexCost_one hm)

lemma low_order_top (m : ℕ) :
    ∀ᶠ v in atTop, 10^19*(unitFactor m)^4*(log v)^2 ≤ sqrt v := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    ((tendsto_exp_div_pow_atTop 4).comp tendsto_log_atTop).eventually
    (eventually_ge_atTop ((10^19*(unitFactor m)^4)^2))] with v hv hl hh
  change _ ≤ exp (log v) / (log v)^4 at hh
  rw [exp_log hv,le_div_iff₀ (by positivity)] at hh
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow _ ((log v)^2),← pow_mul]
  exact hh

structure LowBand (t v C : ℝ) (m : ℕ) : Prop where
  index : 0 < m
  pos : 0 < t
  large : 2000 ≤ log t
  thin : log (t^100)^30 ≤ t^100
  cost : 1 ≤ C
  floor : 2*C ≤ log v
  first : 1 ≤ v
  last : v ≤ t^5
  cheap : 10^19*(unitFactor m)^4*(log v)^2 ≤ sqrt v
  primes : |bandSum (lowStart t v) (lowEnd t v) - 1.5*log v| ≤ C

namespace LowBand
variable (a : LowBand t v C m)
include a

lemma vpos : 0 < v := zero_lt_one.trans_le a.first
lemma v_log : 1 ≤ log v := by linarith only [a.cost,a.floor]
lemma t_log : 1 ≤ log t := by linarith only [a.large]
lemma t_one : 1 ≤ t := by linarith only [a.large,log_le_sub_one_of_pos a.pos]
lemma log_pos : 0 < log t := zero_lt_one.trans_le a.t_log
lemma long : 2000 ≤ log (t^100) := by linarith only [high_log t,a.large]
lemma log_le : log v ≤ 5 * log t := by
  have h := log_le_log a.vpos a.last
  rwa [log_pow,Nat.cast_ofNat] at h

lemma k_lower : 10*log v ≤ (lowK v:ℝ) := Nat.le_ceil _
lemma k_one : 1 ≤ (lowK v:ℝ) := by linarith only [a.k_lower,a.v_log]

lemma k_upper : (lowK v:ℝ)+1 ≤ 12 * log v := by
  have hh : (lowK v:ℝ) < 10 * log v + 1 :=
    Nat.ceil_lt_add_one (by linarith only [a.v_log])
  linarith only [a.v_log,hh]

lemma start : 1000000*log (t^100) ≤ lowStart t v :=
  mul_le_mul_of_nonneg_right (by linarith only [a.k_one]) (by linarith only [a.long])

lemma start_pos : 0 < lowStart t v := by linarith only [a.start,a.long]
lemma order : lowStart t v ≤ lowEnd t v := bandTop_ge a.start_pos.le a.first
lemma end_one : 1 ≤ lowEnd t v := by linarith only [a.start,a.long,a.order]
lemma order_lo : 100 * (lowK v + 1:ℝ) * lowEnd t v ≤ (lowOrder t v:ℝ) := Nat.le_ceil _
lemma order_pos : 0 < lowOrder t v := by
  have h := zero_lt_one.trans_le a.end_one
  exact Nat.cast_pos.mp ((by positivity : 0 < 100 * (lowK v + 1:ℝ) * lowEnd t v).trans_le a.order_lo)

lemma order_upper :
    (lowOrder t v:ℝ) ≤ 10^13 * (log v)^2 * log t * (v * sqrt v) := by
  have hp := a.vpos
  have hv := zero_lt_one.trans_le a.v_log
  have hl := a.log_pos
  have hh := zero_lt_one.trans_le a.end_one
  have hu : 1 ≤ 100 * (lowK v + 1:ℝ) * lowEnd t v :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (by linarith only [a.k_one])) a.end_one
  have he : (lowOrder t v:ℝ) ≤ 200 * (lowK v + 1:ℝ) * lowEnd t v := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 100 * (lowK v + 1:ℝ) * lowEnd t v by positivity)).le.trans
    linarith only [hu]
  apply he.trans
  have hk := a.k_upper
  have hk' : (lowK v:ℝ) ≤ 12 * log v := by linarith only [hk]
  rw [lowEnd,bandTop,lowStart,high_log]
  apply le_trans (b := 200*(12*log v)*(1000000*(12*log v)*(100*log t)*(v*sqrt v)))
  · gcongr
  linarith only [show 0 ≤ (log v)^2*log t*(v*sqrt v) by positivity]

lemma order_cost :
    1000000 * (lowOrder t v:ℝ) * unitFactor m ^ 4 ≤ v^2 * log t := by
  have hp := a.vpos
  have hl := a.log_pos
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a.order_upper
    (by norm_num : (0:ℝ) ≤ 1000000)) (by positivity : 0 ≤ unitFactor m ^ 4)).trans
  have he := mul_le_mul_of_nonneg_right a.cheap (show 0 ≤ log t * (v*sqrt v) by positivity)
  rw [show sqrt v * (log t * (v*sqrt v)) = v^2*log t by
    rw [show sqrt v * (log t * (v*sqrt v)) = (sqrt v)^2 * (v*log t) by ring,sq_sqrt hp.le]
    ring] at he
  exact (le_of_eq (by ring)).trans he

lemma order_room : (lowOrder t v:ℝ) ≤ t^20 := by
  have hl := a.log_pos
  have hv := a.vpos
  have ht := a.pos
  have h₁ : 1 ≤ unitFactor m ^ 4 := one_le_pow₀ (factor_one a.index)
  have he : (lowOrder t v:ℝ) ≤ v^2 * log t := by
    apply le_trans _ a.order_cost
    exact le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) (lowOrder t v)])
      (le_mul_of_one_le_right (by positivity) h₁)
  have h₂ : log t ≤ t := by linarith only [log_le_sub_one_of_pos ht]
  exact he.trans ((mul_le_mul (pow_le_pow_left₀ hv.le a.last 2) h₂ hl.le
    (sq_nonneg _)).trans ((le_of_eq (by ring : (t^5)^2 * t = t^11)).trans
      (pow_le_pow_right₀ a.t_one (by decide))))

lemma end_upper : lowEnd t v ≤ t^100/100000 := by
  have hh := zero_lt_one.trans_le a.end_one
  have hl : lowEnd t v ≤ t^20 := by
    apply le_trans _ (a.order_lo.trans a.order_room)
    exact le_mul_of_one_le_left hh.le (by linarith only [a.k_one])
  have ht : 2000 ≤ t := by linarith only [a.large,log_le_sub_one_of_pos a.pos]
  have he : 100000 ≤ t^80 := (show 100000 ≤ t^2 by nlinarith only [ht]).trans
    (pow_le_pow_right₀ a.t_one (by decide))
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul hl he (by norm_num) (by positivity)).trans_eq (by ring)

variable [∀ p : Index (lowStart t v) (lowEnd t v), Fintype (residue p)]

set_option maxRecDepth 4096 in
lemma region :
    Region (t^100) (sieveB (residue (R:=lowStart t v) (S:=lowEnd t v)))
      (lowStart t v) (lowEnd t v) (lowK v) := by
  obtain ⟨hm,hn⟩ := band_mass (R := lowStart t v) a.primes a.floor
  exact ⟨a.long,a.thin,a.v_log.trans hm,by linarith only [hn,a.log_le,a.large,high_log t],
    Nat.cast_pos.mp (zero_lt_one.trans_le a.k_one),by linarith only [a.k_lower,hn,a.v_log],
    by linarith only [a.k_upper,a.log_le,a.large,high_log t],le_rfl,a.order,a.end_upper⟩

set_option maxRecDepth 4096 in
lemma gain :
    exp (-C)/64*v*sqrt v ≤ gainRate (residue (R:=lowStart t v) (S:=lowEnd t v)) := by
  rw [mul_assoc]
  exact band_gain a.primes a.vpos a.start_pos

end LowBand

set_option maxRecDepth 4096 in
theorem lowBand_eventually (hm : 0 < m) :
    ∃ C K₀ : ℝ, 1 ≤ C ∧ 1 ≤ K₀ ∧ ∀ᶠ t : ℝ in atTop, ∀ v, K₀ ≤ v →
      v ≤ t^5 → LowBand t v C m := by
  obtain ⟨C,hC,hh⟩ := band_uniform
  obtain ⟨R₀,hR⟩ := eventually_atTop.1 hh
  obtain ⟨K₀,hh'⟩ := eventually_atTop.1 ((low_order_top m).and
    (tendsto_log_atTop.eventually (eventually_ge_atTop (2*C))))
  refine ⟨C,max 1 K₀,hC,le_max_left _ _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 2000),
    scale_log_top.eventually (eventually_ge_atTop R₀),
    ((tendsto_exp_div_pow_atTop 30).comp scale_log_top).eventually (eventually_ge_atTop 1)]
    with t h₀ hx hy hl v hv hu
  obtain ⟨hv',hk⟩ := max_le_iff.mp hv
  obtain ⟨hc,hv₂⟩ := hh' v hk
  have hp : 0 < log (t^100) := by linarith only [hx,high_log t]
  change 1 ≤ exp (log (t^100)) / log (t^100)^30 at hl
  rw [exp_log (pow_pos h₀ 100),one_le_div (pow_pos hp _)] at hl
  have hkv : 10 * log v ≤ (lowK v:ℝ) := Nat.le_ceil _
  have hs : R₀ ≤ lowStart t v := hy.trans
    (le_mul_of_one_le_left hp.le (by linarith only [hC,hv₂,hkv]))
  exact ⟨hm,h₀,hx,hl,hC,hv₂,hv',hu,hc,hR _ hs v hv'⟩

variable {c A : ℝ} {z : O}

set_option maxRecDepth 4096 in
lemma Ready.cash (a : Ready m z t c A) (hv : 1 ≤ v) {M : ℝ}
    (hh : M * unitFactor m ^ 4 ≤ v^2 * log t) :
    M * (t^100)^2 ≤ threshold m t v ^2 := by
  have h := a.pos
  have h₁ : 0 < 2 * unitIndexCost m := zero_lt_one.trans_le (factor_one a.index)
  have h₂ := zero_lt_one.trans_le hv
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (a.lower hv) 2)
  rw [div_pow,← pow_mul (2 * unitIndexCost m) 2 2,show 2*2 = 4 by decide,mul_pow,mul_pow v,
    sq_sqrt (zero_le_one.trans a.scale),le_div_iff₀ (pow_pos h₁ _)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

end Aux
end
end Seven
end

-- SignalSlide
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open ConeSelection
variable {m n : ℕ} {t v C c A : ℝ} {z : O}
    {α : Type} {s : Finset α} {u : α → ℤ × ℤ → ℂ} {r : ℚ}

namespace LowBand

variable (h : LowBand t v C m)
include h

lemma rare_enough {Y : ℝ} (hY : Y ≤ log (t^100)) :
    Y * (1/4:ℝ)^lowOrder t v ≤ exp (-10*(lowK v+1:ℝ)*lowEnd t v) := by
  have he : (1/4:ℝ) ≤ exp (-1) := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (exp_one_lt_three.le.trans (by norm_num))
  have hY' : Y ≤ exp (log (t^100)) := by linarith only [hY,add_one_le_exp (log (t^100))]
  apply (mul_le_mul hY' (pow_le_pow_left₀ (by norm_num) he _) (by positivity) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have hs := mul_nonneg (Nat.cast_nonneg (α := ℝ) (lowK v)) (zero_le_one.trans h.end_one)
  linarith only [h.start,h.order,h.order_lo,h.long,hs]

variable (a : Ready m z t c A)
include a

set_option maxRecDepth 4096 in
lemma paid : Paid (t^100) (threshold m t v) (lowK v) := by
  have he := a.cash h.first h.order_cost
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hh : log (t^100) ≤ lowEnd t v := by linarith only [h.long,h.order,h.start]
  linarith only [h.order_lo,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (lowK v)),
    h.end_one,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (lowK v)) (zero_le_one.trans h.end_one)]

set_option maxRecDepth 4096 in
lemma moment :
    1536 * lowOrder t v * ((t^100)^2 + 3 * rankSize m t / 2) ≤
      (threshold m t v / 4)^2 := by
  have he := a.cash h.first h.order_cost
  have hp := Nat.cast_nonneg (α:=ℝ) (lowOrder t v)
  rw [div_pow]
  linarith only [he,mul_le_mul_of_nonneg_left a.count hp,mul_nonneg hp (sq_nonneg (t^100))]

variable (w : Table m t A s u)
    (hr : |logBeta / logAlpha - (r:ℝ)| < 1 / (r.den : ℝ)^2) (ht : scaleLength r.den = t^100)
include w hr ht

set_option maxRecDepth 4096 in
lemma rare : Rare m z t v (lowEnd t v) (lowK v) (lowOrder t v) s u := by
  intro N hN hi
  exact (signal_tail hr a.moments ht a.index a.unit le_rfl
    (fun _ hj => a.cubic _ (unitSquare_sub _ _ hj))
    (hi.mono Set.subset_union_left) h.order_pos h.order_room (hi.mono Set.subset_union_right)
    a.weight w.point (a.thresh h.first) w.square (h.moment a)).trans (h.rare_enough w.count)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem slide (hn : 0 < n) : SlideInput n c t (exp (-C)/64) v m z s u := by
  let _ : ∀ p : Index (lowStart t v) (lowEnd t v), Fintype (residue p) := finiteType
  let _ : ∀ p : Index (lowStart t v) (lowEnd t v), Nontrivial (residue p) := nontrivial
  exact a.slide w h.region hn hr ht h.first (h.paid a) h.gain (h.rare a w hr ht)

end LowBand

namespace HighBand

variable (h : HighBand t v C) (a : Ready m z t c A)
include h a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
lemma paid : Paid (t^100) (threshold m t v) (highK t) := by
  have hl := h.log_pos
  have hp := zero_lt_one.trans_le (factor_one a.index)
  have hb : unitFactor m ≤ log (t^100) := a.cost
  have hk : (highK t:ℝ) ≤ 8 * log (t^100) := by linarith only [(highK_bounds h.log_one).2.2]
  have ht : log (t^100) = 100*log t := high_log t
  have ht' : 0 < log (t^100) := by linarith
  apply a.cash h.v_one
  apply le_trans (b := 10000000*(8*log (t^100))*log (t^100)*log (t^100)^4)
  · gcongr
  have h₁ : log t ^ 5 ≤ v := (pow_le_pow_left₀ hl.le
    (show log t ≤ t by linarith only [log_le_sub_one_of_pos h.pos]) 5).trans h.first
  have h₂ : 80000000000000000000 ≤ log t ^ 5 :=
    (show (80000000000000000000:ℝ) ≤ 1000000^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) h.large 5)
  rw [ht]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 2) hl.le)
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ log t ^ 6 by positivity)]

set_option maxRecDepth 4096 in
lemma threshold_ge : 100*t^100*v/highWidth t ≤ threshold m t v := by
  have hp := h.pos
  have hv := h.vpos
  have hl := h.log_pos
  have hf : 0 < 2*unitIndexCost m := mul_pos (by norm_num) (unitIndexCost_pos a.index)
  have he : 100*(2*unitIndexCost m)^2 ≤ highWidth t := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le a.cost 2)
      (by norm_num : (0:ℝ) ≤ 100)).trans
    rw [high_log, highWidth]
    have hh := pow_le_pow_right₀ h.log_one (by decide : 3 ≤ 10)
    linarith only [hh,mul_le_mul_of_nonneg_right h.large (sq_nonneg (log t))]
  have hw : 0 < highWidth t := pow_pos hl _
  apply le_trans _ (a.lower h.v_one)
  rw [div_le_div_iff₀ hw (pow_pos hf _)]
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ v*t^100 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (one_le_sqrt.mpr h.log_one)
    (show 0 ≤ v*t^100*highWidth t by positivity)
  linarith only [h₁,h₂]

variable (w : Table m t A s u)
    (hr : |logBeta / logAlpha - (r:ℝ)| < 1 / (r.den : ℝ)^2) (ht : scaleLength r.den = t^100)
    (hscale : HighScale t 1 A)
include w hr ht hscale

set_option maxRecDepth 4096 in
lemma rare : Rare m z t v (highEnd t v) (highK t) (highOrder t v) s u := by
  intro N hN hi
  have hV : 3 * rankSize m t / 2 ≤ highWidth t * (t^100)^2 := by
    linarith only [a.count,mul_le_mul_of_nonneg_right hscale.large (sq_nonneg (t^100)),
      sq_nonneg (t^100)]
  exact (signal_high_tail hr hscale ht a.index a.unit le_rfl
    (fun _ hj => a.cubic _ (unitSquare_sub _ _ hj))
    (hi.mono Set.subset_union_left) h.first h.last (hi.mono Set.subset_union_right)
    a.weight w.point (fun d hd => (w.square d hd).trans hV) w.count
    (h.threshold_ge a)).trans (exp_le_exp.mpr (by linarith only [h.tail]))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem slide (hn : 0 < n) :
    SlideInput n c t (exp (-C)/64 * (log t)^3/sqrt v) v m z s u := by
  let _ : ∀ p : Index (highStart t) (highEnd t v), Fintype (residue p) := finiteType
  let _ : ∀ p : Index (highStart t) (highEnd t v), Nontrivial (residue p) := nontrivial
  exact a.slide w h.region hn hr ht h.v_one (h.paid a) h.gain (h.rare a w hr ht hscale)

end HighBand

end Aux
end
end Seven
end

-- StripJoint
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open scoped BigOperators ComplexConjugate
namespace Strip
variable {ι Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def wave (x : ι → Γ) (S : Finset ι) (χ : AddChar Γ ℂ) := ∑ i ∈ S, χ (x i)

def coeff (x : ι → Γ) (U : ℕ → Finset ι) (I : Finset ℕ) (p n : Multiset ι) :=
  𝔼 χ : AddChar Γ ℂ, χ ((p.map x).sum - (n.map x).sum) *
    ∏ j ∈ I, ((‖wave x (U j) χ‖^2:ℝ):ℂ)

lemma square_sum (x : ι → Γ) (S : Finset ι) (χ : AddChar Γ ℂ) :
    ((‖wave x S χ‖^2:ℝ):ℂ) = ∑ i ∈ S, ∑ j ∈ S, χ (x i) * χ (-x j) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj, wave,map_sum]
  simp_rw [← AddChar.inv_apply_eq_conj,AddChar.map_neg_eq_inv]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => mul_sum _ _ _

lemma coeff_insert (x : ι → Γ) (U : ℕ → Finset ι) (I : Finset ℕ)
    (p n : Multiset ι) {j : ℕ} (hj : j ∉ I) :
    coeff x U (insert j I) p n =
      ∑ u ∈ U j, ∑ v ∈ U j, coeff x U I (u ::ₘ p) (v ::ₘ n) := by
  unfold coeff
  simp_rw [prod_insert hj,square_sum,sum_mul,mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [expect_sum_comm]
  refine sum_congr rfl fun v _ => ?_
  apply expect_congr rfl
  intro χ _
  rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,
    show x u + (p.map x).sum - (x v + (n.map x).sum) =
      ((p.map x).sum - (n.map x).sum) + (x u + -x v) by abel,
    AddChar.map_add_eq_mul χ _ (x u + -x v),AddChar.map_add_eq_mul]
  ring

lemma coeff_empty (x : ι → Γ) (U : ℕ → Finset ι) (p n : Multiset ι) :
    ‖coeff x U ∅ p n‖ ≤ 1 ∧ (coeff x U ∅ p n ≠ 0 → (p.map x).sum = (n.map x).sum) := by
  simp only [coeff,prod_empty,mul_one]
  by_cases he : (p.map x).sum = (n.map x).sum
  · simp [he]
  rw [AddChar.expect_apply_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr he)]
  simp

lemma coeff_root (x : ι → Γ) (U : ℕ → Finset ι) (I : Finset ℕ) :
    ‖coeff x U I 0 0‖ = 𝔼 χ, ∏ j ∈ I, ‖wave x (U j) χ‖^2 := by
  have hp : 0 ≤ 𝔼 χ, ∏ j ∈ I, ‖wave x (U j) χ‖^2 :=
    expect_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hp,← Complex.norm_real]
  congr 1
  simp only [coeff, Multiset.map_zero,Multiset.sum_zero,sub_zero,AddChar.map_zero_eq_one,
    one_mul,Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_prod,
    Complex.ofReal_natCast]

variable {x : ι → Γ} {U : ℕ → Finset ι} {S : Finset ι} {y : ι → ℝ}
  {I : Finset ℕ} {D : ℕ} {B M r : ℝ} {b : ℕ → ℝ}

structure Rows (S : Finset ι) (y : ι → ℝ) (U : ℕ → Finset ι) (I : Finset ℕ)
    (b : ℕ → ℝ) (r B M : ℝ) : Prop where
  small : 0 < r
  unit : r ≤ 1/2
  mass : 0 ≤ M
  size : 0 ≤ B
  pos : ∀ i ∈ I, 0 < b i
  mem : ∀ i ∈ I, U i ⊆ S
  large : ∀ i ∈ I, ∀ u ∈ U i, b i ≤ y u
  few : ∀ i ∈ I, ((U i).card:ℝ) ≤ B
  jump : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ u ∈ U i, y u ≤ r * b j
  near : ∀ i ∈ I, ∀ T ⊆ U i, (∀ u ∈ T, ∀ v ∈ T, |y u - y v| ≤ 4*r*b i) → (T.card:ℝ) ≤ M

lemma Rows.subset (h : Rows S y U I b r B M) {J : Finset ℕ} (hj : J ⊆ I) :
    Rows S y U J b r B M :=
  ⟨h.small,h.unit,h.mass,h.size,fun i hi => h.pos i (hj hi),fun i hi => h.mem i (hj hi),
    fun i hi => h.large i (hj hi),fun i hi => h.few i (hj hi),
    fun i hi j hj' => h.jump i (hj hi) j (hj hj'),fun i hi => h.near i (hj hi)⟩

def mass (y : ι → ℝ) (p n : Multiset ι) := (p.map y).sum - (n.map y).sum

lemma mass_cons (y : ι → ℝ) (p n : Multiset ι) (u v : ι) :
    mass y (u ::ₘ p) (v ::ₘ n) = mass y p n + y u - y v := by
  simp only [mass,Multiset.map_cons,Multiset.sum_cons]
  ring

lemma pick_nonzero {A : Finset ι} {f : ι → ι → ℂ}
    (hf : ∑ u ∈ A, ∑ v ∈ A, f u v ≠ 0) :
    ∃ u ∈ A, ∃ v ∈ A, f u v ≠ 0 := by
  by_contra! h
  exact hf (sum_eq_zero fun u hu => sum_eq_zero fun v hv => h u hu v hv)

lemma sparse_double {A : Finset ι} {f : ι → ι → ℂ} {E : ℝ} (hb : (A.card:ℝ) ≤ B)
    (hm : 0 ≤ M) (he : 0 ≤ E)
    (hn : ∀ u ∈ A, ((A.filter fun v => f u v ≠ 0).card:ℝ) ≤ M)
    (hf : ∀ u ∈ A, ∀ v ∈ A, ‖f u v‖ ≤ E) :
    ‖∑ u ∈ A, ∑ v ∈ A, f u v‖ ≤ B * M * E := by
  rw [mul_assoc]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (mul_nonneg hm he))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun u hu => ?_
  rw [← sum_filter_of_ne (s := A) (p := fun v => f u v ≠ 0) (f := f u) (fun _ _ h => h)]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hn u hu) he)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun v hv => hf _ hu _ (mem_filter.mp hv).1

set_option maxHeartbeats 850000 in
theorem coeff_estimate (h : Rows S y U I b r B M) (hq : shortPreserves S x y D)
    (p n : Multiset ι) (hp : ∀ u ∈ p, u ∈ S) (hn : ∀ u ∈ n, u ∈ S)
    (hp' : p.card + I.card ≤ D) (hn' : n.card + I.card ≤ D) :
    ‖coeff x U I p n‖ ≤ (B*M)^I.card ∧
      (coeff x U I p n ≠ 0 → ∀ H : ℝ, 0 ≤ H → (∀ i ∈ I, ∀ u ∈ U i, y u ≤ H) →
        |mass y p n| ≤ 2*H) := by
  induction I using Finset.induction_on_max generalizing p n with
  | empty =>
    obtain ⟨h₁,h₂⟩ := coeff_empty x U p n
    refine ⟨by simpa using h₁,?_⟩
    intro he H hH _
    simp only [card_empty,add_zero] at hp' hn'
    rw [mass,hq p n hp hn hp' hn' (h₂ he),sub_self,abs_zero]
    positivity
  | insert j J hj ih =>
    have hj' : j ∉ J := fun hh => (hj _ hh).false
    have hj₁ : j ∈ insert j J := mem_insert_self _ _
    have hj₂ : J ⊆ insert j J := subset_insert _ _
    have hJ := h.subset hj₂
    rw [card_insert_of_notMem hj'] at hp' hn' ⊢
    have step (u) (hu : u ∈ U j) (v) (hv : v ∈ U j) :=
      ih hJ (u ::ₘ p) (v ::ₘ n)
        (by simpa using And.intro (h.mem j hj₁ hu) hp)
        (by simpa using And.intro (h.mem j hj₁ hv) hn)
        (by rw [Multiset.card_cons]; omega) (by rw [Multiset.card_cons]; omega)
    have hpos := h.pos j hj₁
    have available (u) (hu : u ∈ U j) (v) (hv : v ∈ U j)
        (hz : coeff x U J (u ::ₘ p) (v ::ₘ n) ≠ 0) :
        |mass y p n + y u - y v| ≤ 2 * (r*b j) := by
      rw [← mass_cons]
      exact (step u hu v hv).2 hz _ (mul_nonneg h.small.le hpos.le)
        (fun i hi => h.jump i (hj₂ hi) j hj₁ (hj i hi))
    rw [coeff_insert x U J p n hj',pow_succ'] 
    constructor
    · apply sparse_double (h.few j hj₁) h.mass (pow_nonneg (mul_nonneg h.size h.mass) _)
        _ (fun u hu v hv => (step u hu v hv).1)
      intro u hu
      apply h.near j hj₁ _ (filter_subset _ _)
      intro v hv w hw
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hw
      obtain ⟨h₅,h₆⟩ := abs_le.mp (available u hu v h₁ h₂)
      obtain ⟨h₇,h₈⟩ := abs_le.mp (available u hu w h₃ h₄)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    intro he H hH hupp
    obtain ⟨u,hu,v,hv,hz⟩ := pick_nonzero he
    obtain ⟨h₁,h₂⟩ := abs_le.mp (available u hu v hv hz)
    have h₃ := mul_le_mul_of_nonneg_right h.unit hpos.le
    have hu' := h.large _ hj₁ _ hu
    have hv' := h.large _ hj₁ _ hv
    have hu₁ := hupp _ hj₁ _ hu
    have hv₁ := hupp _ hj₁ _ hv
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem joint (h : Rows S y U I b r B M) (hq : shortPreserves S x y D) (hi : I.card ≤ D) :
    (𝔼 χ, ∏ i ∈ I, ‖wave x (U i) χ‖^2) ≤ (B*M)^I.card := by
  rw [← coeff_root]
  exact (coeff_estimate h hq 0 0 (by simp) (by simp) (by simpa) (by simpa)).1

end Strip

end Aux
end
end Seven
end

-- StripRare
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open scoped BigOperators
namespace Strip
variable {ι Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def separated (I : Finset ℕ) := ∀ i ∈ I, ∀ j ∈ I, i < j → i+2 ≤ j

theorem separate (I : Finset ℕ) :
    ∃ J ⊆ I, I.card ≤ 2*J.card ∧ separated J := by
  let p := fun i : ℕ => i % 2 = 0
  have hc : I.card = (I.filter p).card + (I.filter (fun i => ¬p i)).card :=
    (card_filter_add_card_filter_not p).symm
  by_cases h : (I.filter (fun i => ¬p i)).card ≤ (I.filter p).card
  · refine ⟨I.filter p,filter_subset _ _,by omega,?_⟩
    intro i hi j hj hij
    have hi' : i % 2 = 0 := (mem_filter.mp hi).2
    have hj' : j % 2 = 0 := (mem_filter.mp hj).2
    omega
  refine ⟨I.filter (fun i => ¬p i),filter_subset _ _,by omega,?_⟩
  intro i hi j hj hij
  have hi' : i % 2 ≠ 0 := (mem_filter.mp hi).2
  have hj' : j % 2 ≠ 0 := (mem_filter.mp hj).2
  omega

def choices (I : Finset ℕ) (k : ℕ) := I.powerset.filter (fun J => J.card ≤ k)

lemma mem_choices {I J : Finset ℕ} {k : ℕ} :
    J ∈ choices I k ↔ J ⊆ I ∧ J.card ≤ k := by simp [choices]

theorem choices_bound (I : Finset ℕ) (k : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hs : (I.card:ℝ)*exp (-a) ≤ a*k) :
    ((choices I k).card:ℝ) ≤ exp (2*a*k) := by
  have h : ((choices I k).card:ℝ)*exp (-a*k) ≤ exp (a*k) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (b := ∑ J ∈ choices I k, ∏ _j ∈ J, exp (-a))
    · refine sum_le_sum fun J hJ => ?_
      rw [prod_const,← exp_nat_mul,exp_le_exp,mul_comm _ (-a)]
      exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (mem_choices.mp hJ).2)
        (by linarith)
    apply le_trans (b := ∑ J ∈ I.powerset, ∏ _j ∈ J, exp (-a))
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => prod_nonneg fun _ _ => (exp_pos _).le
    rw [← prod_one_add,prod_const]
    apply (pow_le_pow_left₀ (by positivity)
      (show 1 + exp (-a) ≤ exp (exp (-a)) by linarith only [add_one_le_exp (exp (-a))])
      I.card).trans
    rwa [← exp_nat_mul,exp_le_exp]
  apply le_of_mul_le_mul_right _ (exp_pos (-a*k))
  exact h.trans_eq (by rw [← exp_add]; congr 1; ring)

variable {x : ι → Γ} {U : ℕ → Finset ι} {S : Finset ι} {y : ι → ℝ}
  {I : Finset ℕ} {D k : ℕ} {B M r a δ : ℝ} {b : ℕ → ℝ}

def Active (x : ι → Γ) (U : ℕ → Finset ι) (δ : ℝ) (I : Finset ℕ)
    (χ : AddChar Γ ℂ) := ∀ j ∈ I, δ ≤ ‖wave x (U j) χ‖

lemma activity_bound (hq : shortPreserves S x y D) (hi : I.card ≤ D)
    (h : Rows S y U I b r B M) (hd : 0 < δ)
    (he : B*M ≤ exp (-16*a)*δ^2) :
    chance (Active x U δ I) ≤ exp (-16*a*I.card) := by
  apply le_of_mul_le_mul_right _ (pow_pos (sq_pos_of_pos hd) I.card)
  rw [chance,expect_mul]
  apply le_trans _ ((joint h hq hi).trans ?_)
  · refine expect_le_expect fun χ _ => ?_
    split
    · rename_i hχ
      rw [one_mul,← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j hj =>
        pow_le_pow_left₀ hd.le (hχ _ hj) 2
    rw [zero_mul]
    exact prod_nonneg fun _ _ => sq_nonneg _
  rw [mul_comm (-16*a) _,exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg h.size h.mass) he _

theorem active_bound (hq : shortPreserves S x y D) (hi : I.card ≤ D)
    (h : ∀ J ⊆ I, separated J → Rows S y U J b r B M)
    (ha : 0 ≤ a) (hd : 0 < δ) (he : B*M ≤ exp (-16*a)*δ^2)
    (hk : k ≤ I.card) : chance (Active x U δ I) ≤ exp (-8*a*k) := by
  obtain ⟨J,hJ,hc,hj⟩ := separate I
  have he' := activity_bound hq ((card_le_card hJ).trans hi) (h _ hJ hj) hd he
  apply le_trans _ (he'.trans (exp_le_exp.mpr ?_))
  · apply expect_le_expect
    intro χ _
    split
    · rename_i hχ
      rw [ite_eq_left (show Active x U δ J χ from fun i h => hχ i (hJ h))]
    split <;> norm_num
  have hc' : (k:ℝ) ≤ 2 * J.card := by exact_mod_cast hk.trans hc
  linarith only [mul_le_mul_of_nonneg_left hc' ha]

def loud (x : ι → Γ) (U : ℕ → Finset ι) (δ : ℝ) (I : Finset ℕ)
    (χ : AddChar Γ ℂ) := I.filter fun i => δ ≤ ‖wave x (U i) χ‖

lemma many_bound (hq : shortPreserves S x y D) (hi : I.card ≤ D)
    (h : ∀ J ⊆ I, separated J → Rows S y U J b r B M)
    (ha : 0 ≤ a) (hd : 0 < δ) (he : B*M ≤ exp (-16*a)*δ^2)
    (hs : (I.card:ℝ)*exp (-a) ≤ a*k) :
    chance (fun χ => k ≤ (loud x U δ I χ).card) ≤ exp (-6*a*k) := by
  apply le_trans (b := ((I.powersetCard k).card:ℝ)*exp (-8*a*k))
  · refine chance_cover _ _ (fun J => Active x U δ J) ?_ ?_
    · intro χ hχ
      obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq hχ
      exact ⟨J,mem_powersetCard.mpr ⟨hJ.trans (filter_subset _ _),hc⟩,
        fun i hi => (mem_filter.mp (hJ hi)).2⟩
    intro J hJ
    obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJ
    exact active_bound hq ((card_le_card hj).trans hi)
      (fun A hh => h A (hh.trans hj)) ha hd he hc.ge
  have hu : I.powersetCard k ⊆ choices I k := by
    intro J hJ
    obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJ
    exact mem_choices.mpr ⟨hj,hc.le⟩
  apply (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hu)).trans (choices_bound I k ha hs)) (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

end Strip

end Aux
end
end Seven
end

-- StripTable
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

namespace Strip
variable {ι Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def pick (S : Finset ι) (f : ι → ℕ) (I : Finset ℕ) := S.filter fun i => f i ∈ I
def row (S : Finset ι) (f : ι → ℕ) (j : ℕ) := S.filter fun i => f i = j

variable {I : Finset ℕ} {f g : ι → ℕ} {S : Finset ι} {δ : ℝ}

lemma pick_split (x : ι → Γ) (S : Finset ι) (f : ι → ℕ) (I : Finset ℕ)
    (χ : AddChar Γ ℂ) :
    wave x (pick S f I) χ = ∑ j ∈ I, wave x (row S f j) χ := by
  exact (sum_fiberwise_eq_sum_filter S I f (fun u => χ (x u))).symm

lemma pick_card (S : Finset ι) (f : ι → ℕ) (I : Finset ℕ) :
    (pick S f I).card = ∑ j ∈ I, (row S f j).card := by
  simpa [pick,row] using (sum_fiberwise_eq_sum_filter S I f (fun _ => (1:ℕ))).symm

lemma pick_full (hf : ∀ i ∈ S, f i ∈ I) : pick S f I = S := filter_true_of_mem hf

theorem trim (x : ι → Γ) (hf : ∀ i ∈ S, f i ∈ I) (hd : 0 ≤ δ) (χ : AddChar Γ ℂ) :
    ‖wave x S χ‖ ≤ ‖wave x (pick S f (loud x (row S f) δ I χ)) χ‖ + I.card*δ := by
  let p j := δ ≤ ‖wave x (row S f j) χ‖
  have he : wave x S χ = ∑ j ∈ I, wave x (row S f j) χ := by
    rw [← pick_split,pick_full hf]
  rw [he,pick_split,← sum_filter_add_sum_filter_not I p]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le I (fun j => ¬p j))) hd)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => le_of_not_ge (mem_filter.mp hj).2

lemma wave_card (x : ι → Γ) (S : Finset ι) (χ : AddChar Γ ℂ) :
    ‖wave x S χ‖ ≤ S.card := by
  unfold wave
  exact (norm_sum_le _ _).trans_eq (by simp [AddChar.norm_apply])

lemma grid_card (S : Finset ι) (f g : ι → ℕ) (I J : Finset ℕ) {C : ℝ}
    (h : ∀ i j, ((row (row S f i) g j).card:ℝ) ≤ C) :
    ((pick (pick S f I) g J).card:ℝ) ≤ J.card*(I.card*C) := by
  rw [pick_card,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => ?_
  have he : row (pick S f I) g j = pick (row S g j) f I := by
    ext
    simp [row,pick,and_comm,and_assoc,and_left_comm]
  rw [he,pick_card,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  have he' : row (row S g j) f i = row (row S f i) g j := by
    ext
    simp [row,and_comm,and_assoc,and_left_comm]
  rw [he']
  exact h i j

variable {x : ι → Γ} {k : ℕ} {C a T : ℝ}

theorem large_cover (hf : ∀ i ∈ S, f i ∈ I) (hg : ∀ i ∈ S, g i ∈ I)
    (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (h : ∀ i j, ((row (row S f i) g j).card:ℝ) ≤ C)
    (hs : 2*I.card*δ + k*(k*C) < T)
    (χ : AddChar Γ ℂ) (hx : T ≤ ‖wave x S χ‖) :
    k ≤ (loud x (row S f) δ I χ).card ∨
      ∃ J ∈ choices I k, k ≤ (loud x (row (pick S f J) g) δ I χ).card := by
  let J := loud x (row S f) δ I χ
  let K := loud x (row (pick S f J) g) δ I χ
  by_cases hj : k ≤ J.card
  · exact Or.inl hj
  have hj' := (lt_of_not_ge hj).le
  refine Or.inr ⟨J,mem_choices.mpr ⟨filter_subset _ _,hj'⟩,?_⟩
  change k ≤ K.card
  by_contra hk
  have hg' : ∀ i ∈ pick S f J, g i ∈ I := fun i hi => hg i (mem_filter.mp hi).1
  have hb : ‖wave x (pick (pick S f J) g K) χ‖ ≤ (k:ℝ)*(k*C) := by
    apply (wave_card _ _ _).trans
    apply (grid_card S f g J K h).trans
    gcongr
    exact (lt_of_not_ge hk).le
  have ht : T ≤ ‖wave x (pick S f J) χ‖ + I.card*δ := hx.trans (trim x hf hd χ)
  have ht' : ‖wave x (pick S f J) χ‖ ≤
      ‖wave x (pick (pick S f J) g K) χ‖ + I.card*δ := trim x hg' hd χ
  linarith only [hs,hb,ht,ht']

lemma union_bound {Ω : Type*} [Fintype Ω] {E U V : Ω → Prop}
    (h : ∀ x, E x → U x ∨ V x) : chance E ≤ chance U + chance V := by
  unfold chance
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases he : E x
  · rcases h x he with hu|hv
    · rw [ite_eq_left he,ite_eq_left hu]; split <;> norm_num
    rw [ite_eq_left he,ite_eq_left hv]; split <;> norm_num
  rw [ite_eq_right he]
  split <;> split <;> norm_num

def Occurs (x : ι → Γ) (S : Finset ι) (f : ι → ℕ) (I : Finset ℕ) (k : ℕ) (δ : ℝ) :=
  fun χ => k ≤ (loud x (row S f) δ I χ).card

set_option maxHeartbeats 700000 in
theorem wave_bound (hf : ∀ i ∈ S, f i ∈ I) (hg : ∀ i ∈ S, g i ∈ I)
    (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (h : ∀ i j, ((row (row S f i) g j).card:ℝ) ≤ C)
    (hs : 2*I.card*δ + k*(k*C) < T)
    (ha : 0 ≤ a) (hk : 1 ≤ a*k) (hI : (I.card:ℝ)*exp (-a) ≤ a*k)
    (h₁ : chance (Occurs x S f I k δ) ≤ exp (-6*a*k))
    (h₂ : ∀ W ⊆ S, chance (Occurs x W g I k δ) ≤ exp (-6*a*k)) :
    chance (fun χ => T ≤ ‖wave x S χ‖) ≤ exp (-3*a*k) := by
  have hw := chance_cover (fun χ => ∃ J ∈ choices I k, Occurs x (pick S f J) g I k δ χ)
    (choices I k) (fun J => Occurs x (pick S f J) g I k δ) (fun _ h => h)
    (fun J _ => h₂ _ (filter_subset _ _))
  have he := union_bound (U := Occurs x S f I k δ)
    (V := fun χ => ∃ J ∈ choices I k, Occurs x (pick S f J) g I k δ χ)
    (large_cover hf hg hd hc h hs)
  apply he.trans
  apply (add_le_add h₁ (hw.trans
    (mul_le_mul_of_nonneg_right (choices_bound I k ha hI) (exp_pos _).le))).trans
  rw [← exp_add]
  have h₃ : exp (-6*a*k) ≤ exp (2*a*k + -6*a*k) := exp_le_exp.mpr (by linarith only [hk])
  have h₄ : 2 ≤ exp (a*k) := by linarith only [add_one_le_exp (a*k),hk]
  apply le_trans (b := 2 * exp (2*a*k + -6*a*k)) (by linarith only [h₃])
  apply (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

end Strip

end Aux
end
end Seven
end

-- StripAxis
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

namespace Strip
variable {ι Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
variable {L h B M : ℝ} {S : Finset ι} {y : ι → ℝ}

def label (L h : ℝ) (y : ι → ℝ) (i : ι) := ⌊(y i + 2*L)/h⌋₊
def slots (L h : ℝ) := range (⌊3*L/h⌋₊ + 1)
def base (L h : ℝ) (j : ℕ) := j*h - 2*L

lemma slot_count (hh : 0 < h) (hl : h ≤ L) :
    ((slots L h).card:ℝ) ≤ 4*L/h := by
  have hp := hh.trans_le hl
  rw [slots,card_range,Nat.cast_add,Nat.cast_one]
  apply (add_le_add (Nat.floor_le (by positivity : 0 ≤ 3*L/h)) le_rfl).trans
  rw [div_add_one hh.ne',div_le_div_iff_of_pos_right hh]
  linarith

lemma label_bound (hh : 0 < h) {i : ι} (hi : y i ∈ Set.Icc (-2*L) L) :
    y i ∈ Set.Icc (base L h (label L h y i)) (base L h (label L h y i) + h) := by
  have hp : 0 ≤ (y i + 2*L)/h := div_nonneg (by linarith only [hi.1]) hh.le
  have hl := (le_div_iff₀ hh).mp (Nat.floor_le hp)
  have hu := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((y i + 2*L)/h))
  unfold base label
  exact ⟨by linarith,by linarith⟩

lemma label_mem (hh : 0 < h) {i : ι} (hi : y i ∈ Set.Icc (-2*L) L) :
    label L h y i ∈ slots L h := by
  rw [slots,mem_range,Nat.lt_succ_iff]
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith only [hi.2]) hh.le)

lemma label_row (hh : 0 < h) (hy : ∀ i ∈ S, y i ∈ Set.Icc (-2*L) L) {j : ℕ} :
    ∀ i ∈ row S (label L h y) j, y i ∈ Set.Icc (base L h j) (base L h j + h) := by
  intro i hi
  obtain ⟨hi',rfl⟩ := mem_filter.mp hi
  exact label_bound hh (hy _ hi')

lemma close_logs {a b c w : ℝ} (ha : c ≤ a) (hb : c ≤ b) (hw : 0 ≤ w)
    (he : |exp a - exp b| ≤ w * exp c) : |a-b| ≤ w := by
  have hl {x z : ℝ} (hz : c ≤ z) (hh : exp x - exp z ≤ w*exp c) : x-z ≤ w := by
    have hx := mul_le_mul_of_nonneg_right (add_one_le_exp (x-z)) (exp_pos z).le
    rw [← exp_add,sub_add_cancel] at hx
    apply le_of_mul_le_mul_right _ (exp_pos z)
    linarith only [hx,hh,mul_le_mul_of_nonneg_left (exp_le_exp.mpr hz) hw]
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [hl ha (by linarith only [h₁] :
    exp b - exp a ≤ w*exp c)],hl hb h₂⟩

structure Axis (S : Finset ι) (y : ι → ℝ) (L h B M : ℝ) : Prop where
  pos : 0 < h
  small : exp (-h) ≤ 1/2
  bound : 0 ≤ B
  mass : 0 ≤ M
  place : ∀ i ∈ S, y i ∈ Set.Icc (-2*L) L
  few : ∀ W ⊆ S, ∀ a : ℝ, (∀ i ∈ W, y i ∈ Set.Icc a (a+h)) → (W.card:ℝ) ≤ B
  near : ∀ W ⊆ S, ∀ a : ℝ, (∀ i ∈ W, y i ∈ Set.Icc a (a+8*exp (-h))) → (W.card:ℝ) ≤ M

variable (g : Axis S y L h B M)
include g

lemma Axis.box (W : Finset ι) (hw : W ⊆ S) {J : Finset ℕ} (hs : separated J) :
    Rows S (fun i => exp (y i)) (row W (label L h y)) J
      (fun i => exp (base L h i)) (exp (-h)) B M := by
  have hp := g.pos
  have hr (j : ℕ) := label_row (j:=j) hp (fun i hi => g.place i (hw hi))
  refine ⟨exp_pos _,g.small,g.mass,g.bound,fun _ _ => exp_pos _,
    fun _ _ => (filter_subset _ _).trans hw,
    fun i _ u hu => exp_le_exp.mpr (hr i u hu).1,
    fun i _ => g.few _ ((filter_subset _ _).trans hw) _ (hr i),?_,?_⟩
  · intro i hi j hj hij u hu
    have hl : (i:ℝ)+2 ≤ j := by exact_mod_cast hs i hi j hj hij
    rw [← exp_add,exp_le_exp]
    apply (hr i u hu).2.trans
    unfold base
    linarith only [mul_le_mul_of_nonneg_right hl hp.le]
  intro i hi T hT hnear
  rcases T.eq_empty_or_nonempty with h₀|⟨v,hv⟩
  · simpa [h₀] using g.mass
  apply g.near T (hT.trans ((filter_subset _ _).trans hw)) (y v - 4*exp (-h))
  intro u hu
  obtain ⟨h₁,h₂⟩ := abs_le.mp (close_logs (hr i _ (hT hu)).1 (hr i _ (hT hv)).1
    (by positivity : 0 ≤ 4*exp (-h)) (hnear u hu v hv))
  exact ⟨by linarith,by linarith⟩

lemma Axis.event {x : ι → Γ} {k D : ℕ} {a δ : ℝ}
    (hq : shortPreserves S x (fun i => exp (y i)) D)
    (hi : (slots L h).card ≤ D) (ha : 0 ≤ a) (hd : 0 < δ)
    (he : B*M ≤ exp (-16*a)*δ^2)
    (hs : ((slots L h).card:ℝ)*exp (-a) ≤ a*k) (W : Finset ι) (hw : W ⊆ S) :
    chance (Occurs x W (label L h y) (slots L h) k δ) ≤ exp (-6*a*k) :=
  many_bound hq hi (fun _ _ hj => g.box W hw hj) ha hd he hs

end Strip

end Aux
end
end Seven
end

