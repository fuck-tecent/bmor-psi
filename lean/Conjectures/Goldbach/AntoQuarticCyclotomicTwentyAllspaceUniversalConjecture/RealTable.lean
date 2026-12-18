import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.RealBound
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.FiberShell

/- Adapted from @zhengjieji, Seven, Part018 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Updated geometric error terms for eight-dimensional cells, four conjugate pairs
   and the configuration of four positions. -/

open Seven
-- RealRates
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Twenty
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
    exp (3*A) < (⌊exp A⌋₊ : ℝ)^8 ∧
    (32 * (⌊exp (1.5*A)⌋₊:ℝ) / (⌊exp (2*A)⌋₊:ℝ))^40 * (⌊exp A⌋₊:ℝ)^8 ≤ exp (-4*A) := by
  have hH := slide_floor (show 0.9*A + 1 ≤ A by linarith)
  have hl := slide_floor (show 1.9*A + 1 ≤ 2*A by linarith)
  have hl₀ := (exp_pos _).trans_le hl
  constructor
  · refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le hH 8)
    rw [← exp_nat_mul,exp_lt_exp]
    norm_num
    linarith
  have hB : 32 * (⌊exp (1.5*A)⌋₊:ℝ) / (⌊exp (2*A)⌋₊:ℝ) ≤ exp (-0.3*A) := by
    rw [div_le_iff₀ hl₀]
    refine (mul_le_mul (show 32 ≤ exp 32 by linarith [add_one_le_exp 32])
      (Nat.floor_le (exp_pos _).le) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hB 40)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos A).le) 8)
    (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  norm_num
  linarith

lemma slide_window_cost {A a : ℝ} (hA : 1000000 ≤ A) (ha : exp (-(A/10000)) ≤ a) :
    32 * (⌊exp (0.0003*A)⌋₊:ℝ) / (slideScale A:ℝ) ≤ a^2 / 2 := by
  have hd := (slide_control_floor hA).2.2.1
  rw [div_le_div_iff₀ ((exp_pos _).trans_le hd) (by norm_num)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (show 32 ≤ exp 32 by linarith [add_one_le_exp 32])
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
end Twenty
end

-- RealMass
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Twenty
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
        (Nat.le_self_pow (by decide : 8 ≠ 0) _)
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
    (((∏ p ∈ q.D, (p-1):ℕ):ℝ)^4) ≤ shellBudget T := by
  have hu : 0 < ∏ p ∈ q.D, p := prod_pos fun p hp => (q.D_prime p hp).pos
  have hu' : (∏ p ∈ q.D, (p-1)) ≤ ∏ p ∈ q.D, p := by
    exact prod_le_prod fun p _ => Nat.sub_le p 1
  have hc : (∏ p ∈ q.D, (p-1):ℕ)^4 ≤ splitCost m q.D := by
    exact (Nat.pow_le_pow_left hu' 4).trans ((Nat.pow_le_pow_right hu (by decide : 4 ≤ 8)).trans
      (Nat.le_mul_of_pos_left _ (absNorm_pos (frozenLevel_ne m))))
  exact (show (((∏ p ∈ q.D, (p-1):ℕ):ℝ)^4) ≤ (splitCost m q.D:ℝ) by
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
    (h:ℝ)^8 ≤ q.price * totalMass (q.F n) := by
  have hl : 4 * (1 - 2 * ε) * (h:ℝ)^8 ≤ (1 + ε) * q.price * totalMass (q.F n) := by
    rw [F_mass,price,← mul_assoc]
    exact q.hmass
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
  rw [← mul_assoc (1+ε) q.price]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [he']) (by positivity)) hl

lemma slide_penalty {A r : ℝ} (hA : 1000000 ≤ A) (hr : 0 ≤ r)
    (hr' : r ≤ exp (A/10000)) :
    20*r*(slideScale A:ℝ)^8*(r+1)*exp (-0.1*A)*256 ≤ exp (-0.01*A) := by
  have h₂ : r+1 ≤ exp (1 + A/10000) := by
    rw [exp_add]
    have h₀ : 1 ≤ exp (A/10000) := one_le_exp (by linarith)
    linarith only [h₀,hr',mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (A/10000)).le]
  have h₃ := (slide_control_floor hA).2.2.2
  have h₄ : 20*r ≤ exp 20 * exp (A/10000) :=
    mul_le_mul (by linarith only [add_one_le_exp 20]) hr' hr (exp_pos _).le
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul h₄ (pow_le_pow_left₀ (Nat.cast_nonneg _) h₃ 8) (by positivity) (by positivity))
    h₂ (by positivity) (by positivity)) (exp_pos (-0.1*A)).le)
    (show 256 ≤ exp 256 by linarith only [add_one_le_exp 256]) (by norm_num) (by positivity)).trans ?_
  rw [← exp_nat_mul]
  simp only [← exp_add,exp_le_exp]
  norm_num
  linarith

lemma slide_room [Fintype (Γ n)] {A r : ℝ} (hA : 1000000 ≤ A) (hr : 0 ≤ r)
    (hr' : r ≤ exp (A/10000)) (hp : q.price ≤ exp (0.01*A))
    (hs : 2 * (slideScale A + 40 * ⌊exp (2*A)⌋₊) ≤ h)
    (ht : 0 < T) (he : 0 < ε) (he' : ε ≤ 1/1000) :
    20*r*(slideScale A:ℝ)^8*(r+1)*exp (-0.1*A)*slidePrice h (slideScale A) ⌊exp (2*A)⌋₊ 40 ≤
      totalMass (q.F n) := by
  have hs' : slidePrice h (slideScale A) ⌊exp (2*A)⌋₊ 40 ≤ 256*(h:ℝ)^8 := by
    unfold slidePrice
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _)
      (Nat.cast_le (α:=ℝ) |>.mpr (by omega :
        h + 2 * (slideScale A + 40 * ⌊exp (2*A)⌋₊) ≤ 2 * h)) 8
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow] at h₁
    exact h₁.trans_eq (by norm_num)
  have hM : 0 ≤ totalMass (q.F n) :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (h:ℝ)^8).trans
      (q.slide_mass_price he he')) (q.price_pos ht)
  refine (mul_le_mul_of_nonneg_left hs' (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (slide_penalty hA hr hr') (by positivity)).trans ?_
  rw [show -0.01*A = -(0.01*A) by ring,exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact (q.slide_mass_price he he').trans (mul_le_mul_of_nonneg_right hp hM)

end ConeSelection
end
end Twenty
end

-- RealGrid
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Twenty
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
  labels : ∀ i j : Fin 4, ∀ w ∈ unitSquare m (scaleT t),
    ht (unitFrequency m (z * direction i j) w) ≤ ⌊exp (0.0003 * slideBudget t)⌋₊

variable {m : ℕ} {z : O} {ε δ c C t : ℝ}

theorem slideReady_eventually (hm : 0 < m) (z : O) (hd : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, SlideReady m z δ t := by
  have hu : ∀ᶠ t : ℝ in atTop, ∀ i j : Fin 4, ∀ w ∈ unitSquare m (scaleT t),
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
    (hN : g.n ≤ N) (hJ : ∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*scaleT t))^8)
    (hcop : Pairwise (Function.onFun IsCoprime J))
    {R₁ : ℝ} (hR : R₁ ≤ 0.01 * slideBudget t)
    (hb : sieveB (fun p => O ⧸ J p) ≤ 0.005 * slideBudget t)
    (hb₀ : 0 < sieveB (fun p => O ⧸ J p))
    (hr : gainRate (fun p => O ⧸ J p) ≤ t^100)
    {v : ℝ} (hv : 1 ≤ v) (i j j₀ : Fin 4) {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ)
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
      (∏ p ∈ I ∪ I', Fintype.card (F p)) < ⌊exp A⌋₊^8 := by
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
end Twenty
end

-- RealTable
section
open Filter Real Finset NumberField CMGold
open scoped Classical BigOperators
namespace Twenty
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
      (∀ p, J p ≠ ⊤ ∧ ((J p).absNorm : ℝ) < (c * (8*scaleT t))^8) ∧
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
  ∀ v : ℝ, K₀ ≤ v → v ≤ lowMax t → ∀ i j : Fin 4, i ≠ j →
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
end Twenty
end

