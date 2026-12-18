import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Ramp
import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.RealTable

/- Adapted from @zhengjieji, Seven, 18 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/
open Seven

-- SignalReady
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open Fifteen.ConeSelection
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
  width : exp (t^100/100000) < (c*(8*scaleT t))^8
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
    exp (t^100/100000) < (c*(8*scaleT t))^8 := by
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
end Fifteen
end

-- SignalApply
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open Fifteen.ConeSelection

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
end Fifteen
end

-- LowBand
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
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
end Fifteen
end

-- SignalSlide
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

open Fifteen.ConeSelection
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
end Fifteen
end
