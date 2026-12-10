import Conjectures.Goldbach.Type2SixCellLossTail.UpperBandGeometry

/- Adapted from the project proof FrontierType2B3B4, including the mixed-band sieve of xuanyou-li, PR 2489 (Apache-2.0). The lower endpoint of the divisor band here is the Vaughan cutoff itself. -/

namespace SixCellUpper
/-! The geometric atom estimate and its finite aggregation adapt muxkin's Goldbach PR #2468,
revision 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9, Apache-2.0. Here the two endpoints
can differ, and the common step cap rises to the exponent 47/96. -/
namespace CornerFour
open Finset Filter MeasureTheory Topology
noncomputable section

private theorem middle_hpLog (n : ℕ) (hn : 2≤n) :
    (Nat.log 2 (n+2):ℝ) ≤ 4*Real.log n := by
  have hb := Real.natLog_le_logb (n+2) 2
  rw [Real.logb] at hb
  push_cast at hb
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : (2:ℝ)≤n := by exact_mod_cast hn
  have hh : (n:ℝ)+2 ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (show 0≤(n:ℝ)-2 by linarith) (show 0≤(n:ℝ)+1 by linarith)]
  have hl := Real.log_le_log (by positivity : 0<(n:ℝ)+2) hh
  rw [Real.log_pow] at hl
  norm_num at hl
  have hx' := (le_div_iff₀ (by linarith : 0<Real.log 2)).mp hb
  have hm := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 (n+2)) : (0:ℝ)≤_)
  linarith only [hl,hx',hm]


def middleCut (n : ℕ) := ⌊(n:ℝ)^(55/96:ℝ)⌋₊
def middleM (n : ℕ) := ⌊(n:ℝ)^(47/96:ℝ)⌋₊

theorem middleScale : ∀ᶠ n : ℕ in atTop,
    0<n ∧ 1≤ middleCut n ∧ 1≤cutB n ∧ 0<cutH n ∧ cutB n≤ middleM n ∧ middleM n≤n ∧
    n/(middleCut n+1)*cutU n≤ middleM n ∧ 4*cutH n*middleM n≤n := by
  have hlim : Tendsto (fun n : ℕ=>(Real.log n)^2/(n:ℝ)^(17/96:ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2:ℕ) (show (0:ℝ)<17/96 by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast,Function.comp_def] using h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,hlim.eventually_lt_const (show (0:ℝ)<1/16384 by norm_num)] with n hn hlog
  have hn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hB : 1≤cutB n := Nat.le_floor (Real.one_le_rpow hn' (by norm_num))
  have hlog2 : 1≤Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have hH : 0<cutH n := Nat.mul_pos (Nat.mul_pos (by decide) hB) (pow_pos hlog2 _)
  have hbc : (cutB n:ℝ)≤(n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  have hmc : (middleM n:ℝ)≤(n:ℝ)^(47/96:ℝ) := Nat.floor_le (by positivity)
  have hUc : (cutU n:ℝ)≤(n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  refine ⟨by omega,Nat.le_floor (Real.one_le_rpow hn' (by norm_num)),hB,hH,
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/3:ℝ)≤47/96)),?_,?_,?_⟩
  · apply Nat.floor_le_of_le
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show (47/96:ℝ)≤1 by norm_num)
  · apply Nat.le_floor
    push_cast
    have ht := Nat.lt_floor_add_one ((n:ℝ)^(55/96:ℝ))
    change (n:ℝ)^(55/96:ℝ) < (middleCut n:ℝ)+1 at ht
    have hd : (n/(middleCut n+1):ℕ)*(middleCut n+1)≤n := Nat.div_mul_le_self ..
    have hd' : ((n/(middleCut n+1):ℕ):ℝ)*((middleCut n:ℝ)+1)≤n := by exact_mod_cast hd
    have hw : ((n/(middleCut n+1):ℕ):ℝ)≤(n:ℝ)^(41/96:ℝ) := by
      apply (le_of_mul_le_mul_right (a:=(n:ℝ)^(55/96:ℝ)) · (by positivity))
      calc
        _ ≤ ((n/(middleCut n+1):ℕ):ℝ)*((middleCut n:ℝ)+1) := by gcongr
        _ ≤ _ := hd'
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    calc
      _ ≤ (n:ℝ)^(41/96:ℝ)*(n:ℝ)^(1/16:ℝ) := mul_le_mul hw hUc (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _)
      _ ≤ _ := by rw [← Real.rpow_add hn0]; exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  · have hs : (Nat.log 2 (n+2):ℝ)^2 ≤ (4*Real.log n)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (middle_hpLog n hn) _
    have hz := (div_lt_iff₀ (Real.rpow_pos_of_pos hn0 (17/96:ℝ))).mp hlog
    have h16384 : (16384:ℝ)*(Real.log n)^2≤(n:ℝ)^(17/96:ℝ) := by linarith
    have bound : 4*(256*(cutB n:ℝ)*(Nat.log 2 (n+2):ℝ)^2)*(middleM n:ℝ)≤n := calc
      _ ≤ 4*(256*((n:ℝ)^(1/3:ℝ))*(4*Real.log n)^2)*((n:ℝ)^(47/96:ℝ)) := by gcongr
      _ = (16384*(Real.log n)^2)*((n:ℝ)^(1/3:ℝ)*(n:ℝ)^(47/96:ℝ)) := by ring
      _ ≤ ((n:ℝ)^(17/96:ℝ))*((n:ℝ)^(1/3:ℝ)*(n:ℝ)^(47/96:ℝ)) := by gcongr
      _ = n := by rw [← Real.rpow_add hn0,← Real.rpow_add hn0]; norm_num
    exact_mod_cast bound

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem middleBudget (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ M B H : ℕ,
      (M:ℝ) ≤ (n:ℝ)^(47/96:ℝ) → ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ≤ B → B≤H →
      cornerBudget n M B H ≤ ε*n := by
  obtain ⟨C,hC,htau⟩ := divisorPower 960 (by decide)
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hy := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/480)).comp hc
  have hl := ((isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1/480)).comp_tendsto hc).bound (by norm_num : (0:ℝ)<1/4)
  filter_upwards [eventually_ge_atTop (2:ℕ),hc.eventually_ge_atTop C,hy.eventually_ge_atTop 2,
    hy.eventually_ge_atTop (3/ε),hl] with n hn hCn hy2 hyε hl
  intro M B H hM hB hH
  let y := (n:ℝ)^(1/480:ℝ)
  change 2≤y at hy2
  change 3/ε≤y at hyε
  have hy1 : 1≤y := by linarith
  have hy0 : 0≤y := by linarith
  have hn0 : 0<n := by omega
  have hnr : (2:ℝ)≤n := by exact_mod_cast hn
  have hypow (a : ℕ) : y^a=(n:ℝ)^((1/480:ℝ)*a) := by
    dsimp only [y]; rw [Real.rpow_mul (Nat.cast_nonneg n),Real.rpow_natCast]
  have h480 : y^480=(n:ℝ) := by rw [hypow]; norm_num
  have h160 : y^160=(n:ℝ)^(1/3:ℝ) := by rw [hypow]; norm_num
  have h235 : y^235=(n:ℝ)^(47/96:ℝ) := by rw [hypow]; norm_num
  have hm235 : (M:ℝ)≤y^235 := h235 ▸ hM
  have hmn : M≤n := by
    exact_mod_cast hm235.trans ((pow_le_pow_right₀ hy1 (by decide : 235≤480)).trans_eq h480)
  have hfloor := Nat.lt_floor_add_one ((n:ℝ)^(1/3:ℝ))
  have hb' : (⌊(n:ℝ)^(1/3:ℝ)⌋₊:ℝ)≤B := by exact_mod_cast hB
  have hb159 : y^159≤(B:ℝ) := by
    rw [←h160] at hfloor hb'
    have h159 : 1≤y^159 := one_le_pow₀ hy1
    have hh := mul_le_mul_of_nonneg_left hy2 (pow_nonneg hy0 159)
    nlinarith only [hfloor,hb',h159,hh]
  have hbpos : 0<B := by
    have h1 := (one_le_pow₀ hy1 (n:=159)).trans hb159
    exact_mod_cast h1
  have hτ (k : ℕ) (hk : 0<k) (hkn : k≤n) : (k.divisors.card:ℝ)≤y := by
    apply le_of_pow_le_pow_left₀ (n:=960) (by decide) hy0
    calc
      _ ≤ C*k := htau k hk
      _ ≤ (n:ℝ)*n := mul_le_mul hCn (by exact_mod_cast hkn) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = y^960 := by rw [←h480]; ring
  have hyLog : 0≤cornerLog n ∧ cornerLog n≤y := by
    have hlog : 0≤Real.log (n:ℝ) := Real.log_nonneg (by linarith)
    change ‖(Real.log (n:ℝ))^(1:ℝ)‖≤(1/4:ℝ)*‖y‖ at hl
    rw [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg hlog,Real.norm_eq_abs,abs_of_nonneg hy0] at hl
    have hln : Real.log ((n:ℝ)+2) ≤ 2*Real.log (n:ℝ) := by
      rw [show (2:ℝ)*Real.log (n:ℝ)=Real.log ((n:ℝ)^2) by simp [Real.log_pow]]
      exact Real.log_le_log (by positivity) (by nlinarith only [mul_nonneg (show 0≤(n:ℝ)-2 by linarith only [hnr]) (show 0≤(n:ℝ)+1 by linarith only [hnr])])
    unfold cornerLog
    exact ⟨by linarith [Real.log_nonneg (show 1≤(n:ℝ)+2 by linarith)],by linarith⟩
  have hyH : harmonicBox M≤y := by
    have h := harmonic_le_one_add_log M
    have hbox : harmonicBox M≤1+Real.log (M:ℝ) := by
      simpa only [harmonicBox,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using h
    by_cases hm0 : M=0
    · simp [harmonicBox,hm0,hy0]
    · apply hbox.trans
      have hlog := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hm0) : 0<(M:ℝ)) (by linarith [show (M:ℝ)≤n by exact_mod_cast hmn] : (M:ℝ)≤(n:ℝ)+2)
      exact (add_le_add le_rfl hlog).trans hyLog.2
  have hex : (n:ℝ)/B≤y^321 := by
    apply (div_le_iff₀ (by exact_mod_cast hbpos)).mpr
    rw [←h480]
    calc
      y^480 = y^321*y^159 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb159 (pow_nonneg hy0 _)
  have htotal : (∑ u ∈ Icc 1 M,∑ v ∈ Icc 1 M,cornerCost n M B H u v)≤3*y^472 := by
    apply (cornerCost_sum n M B H hn0 hbpos hH).trans
    have hm2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hm235 2
    have hl2 := pow_le_pow_left₀ hyLog.1 hyLog.2 2
    have hh2 := pow_le_pow_left₀ (harmonicBox_nonneg M) hyH 2
    have hh3 := pow_le_pow_left₀ (harmonicBox_nonneg M) hyH 3
    have h1 := mul_le_mul hm2 hl2 (sq_nonneg _) (sq_nonneg _)
    have h2 := mul_le_mul hm2 hh2 (sq_nonneg _) (sq_nonneg _)
    have h3 := mul_le_mul (mul_le_mul hex (hτ n hn0 le_rfl) (Nat.cast_nonneg _) (pow_nonneg hy0 321)) hh3 (pow_nonneg (harmonicBox_nonneg M) _) (by positivity)
    have hsmall : y^325 ≤ y^472 := pow_le_pow_right₀ hy1 (by decide)
    nlinarith only [h1,h2,h3,hsmall]
  have hweighted : cornerBudget n M B H ≤ y^4*(∑ u ∈ Icc 1 M,∑ v ∈ Icc 1 M,cornerCost n M B H u v) := by
    unfold cornerBudget
    simp_rw [mul_sum]
    apply sum_le_sum; intro u hu
    apply sum_le_sum; intro v hv
    apply mul_le_mul_of_nonneg_right _ (cornerCost_nonneg ..)
    have hmul := mul_le_mul (hτ u (mem_Icc.mp hu).1 ((mem_Icc.mp hu).2.trans hmn)) (hτ v (mem_Icc.mp hv).1 ((mem_Icc.mp hv).2.trans hmn)) (Nat.cast_nonneg _) hy0
    exact (mul_le_mul hmul (pow_le_pow_left₀ hyLog.1 hyLog.2 2) (sq_nonneg _) (mul_nonneg hy0 hy0)).trans_eq (by ring)
  have hε' := (div_le_iff₀ hε).mp hyε
  calc
    _ ≤ y^4*(3*y^472) := hweighted.trans (mul_le_mul_of_nonneg_left htotal (pow_nonneg hy0 4))
    _ ≤ ε*y^477 := by nlinarith only [mul_le_mul_of_nonneg_right hε' (pow_nonneg hy0 476)]
    _ ≤ ε*n := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hy1 (by decide : 477≤480)).trans_eq h480) hε.le

def Jmix (n U T V B H : ℕ) : ℂ := ∫ t in (0:ℝ)..1, (wide n B H)ᶜ.indicator
  (fun x=>freq4 n U T x * freq4 n U V x * phase (-(n:ℝ)*x)) t

theorem mix_atom_sum (n U T V B H : ℕ) (hT : 1≤T) (hV : 1≤V) :
    Jmix n U T V B H = ∑ ij∈(pairs n U T) ×ˢ (pairs n U V),
      (cf ij.1*cf ij.2)*atom n B H (step ij.1) (step ij.2)
        (T/ij.1.2) (n/step ij.1) (V/ij.2.2) (n/step ij.2) := by
  classical
  let S (L : ℕ) := pairs n U L
  let W (L : ℕ) (i : ℕ×ℕ) := wave (step i) (L/i.2) (n/step i)
  let F (ij : (ℕ×ℕ)×(ℕ×ℕ)) := osc n (step ij.1) (step ij.2)
    (T/ij.1.2) (n/step ij.1) (V/ij.2.2) (n/step ij.2)
  let c (ij : (ℕ×ℕ)×(ℕ×ℕ)) := cf ij.1*cf ij.2
  let D := (wide n B H)ᶜ
  have hS (L : ℕ) (hL : 1≤L) (t : ℝ) : freq4 n U L t = -(∑ i∈S L,cf i*W L i t) := by
    rw [freq4,expansion n U L hL]
    unfold S pairs
    rw [sum_product]
    rfl
  have hid (t : ℝ) : D.indicator (fun x=>freq4 n U T x*freq4 n U V x*phase (-(n:ℝ)*x)) t =
      ∑ ij∈S T×ˢS V,c ij*D.indicator (F ij) t := by
    by_cases ht : t∈D
    · simp only [Set.indicator_of_mem ht,hS T hT,hS V hV,neg_mul_neg,sum_product,sum_mul,mul_sum]
      rw [sum_comm (s := S V) (t := S T)]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      unfold F c W osc
      ring
    · simp [Set.indicator_of_notMem ht]
  have hI (ij : (ℕ×ℕ)×(ℕ×ℕ)) : IntervalIntegrable (fun t=>c ij*D.indicator (F ij) t) volume 0 1 := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hc : Continuous (F ij) := by unfold F osc wave phase; fun_prop
    exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (wideMeas' ..).compl
  unfold Jmix
  change (∫ t in (0:ℝ)..1,D.indicator _ t)=_
  simp_rw [hid]
  rw [intervalIntegral.integral_finsetSum (fun ij _=>hI ij)]
  apply sum_congr rfl
  intro ij _
  exact intervalIntegral.integral_const_mul ..


theorem mix_sum_budget (n U T V B H M : ℕ) (hT : 1≤T) (hV : 1≤V) (hm : n/(T+1)*U≤M) (hv : n/(V+1)*U≤M)
    (C : ℝ) (hC : 0≤C) (F : ℕ→ℕ→ℝ) (hF : ∀ u v,0≤F u v)
    (bound : ∀ i∈pairs n U T, ∀ j∈pairs n U V,
      ‖atom n B H (step i) (step j) (T/i.2) (n/step i) (V/j.2) (n/step j)‖ ≤ C*F (step i) (step j)) :
    ‖Jmix n U T V B H‖ ≤ C * ∑ u∈Icc 1 M, ∑ v∈Icc 1 M,
      (u.divisors.card:ℝ)*v.divisors.card*(1+Real.log ((n:ℝ)+2))^2 * F u v := by
  classical
  let L := 1+Real.log ((n:ℝ)+2)
  let S (L : ℕ) := pairs n U L
  have hL : 0≤L := by dsimp [L]; have := Real.log_nonneg (show 1≤(n:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) n]); linarith
  rw [mix_atom_sum n U T V B H hT hV]
  apply (norm_sum_le ..).trans
  rw [sum_product]
  calc
    _ ≤ ∑ i∈S T,∑ j∈S V,C*(L^2*F (step i) (step j)) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_mul]
      calc
        _ ≤ (L*L)*(C*F (step i) (step j)) := by
          have := cf_bound n U T hi; have := cf_bound n U V hj
          exact mul_le_mul (mul_le_mul (cf_bound n U T hi) (cf_bound n U V hj) (norm_nonneg _) hL)
            (bound i hi j hj) (norm_nonneg _) (mul_nonneg hL hL)
        _ = _ := by ring
    _ = C*∑ i∈S T,∑ j∈S V,L^2*F (step i) (step j) := by simp [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ ≤ ∑ i∈S T,∑ v∈Icc 1 M, (v.divisors.card:ℝ)*(L^2*F (step i) v) :=
          sum_le_sum fun i _=>pairs_le_fibers n U V M hv _ (fun v=>mul_nonneg (sq_nonneg L) (hF _ _))
        _ ≤ ∑ u∈Icc 1 M,(u.divisors.card:ℝ)*∑ v∈Icc 1 M,(v.divisors.card:ℝ)*(L^2*F u v) :=
          pairs_le_fibers n U T M hm _ (fun u=>sum_nonneg (fun v _=>
            mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg L) (hF u v))))
        _ = _ := by simp [L,mul_sum,mul_assoc]
theorem mix_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ T V : ℕ, middleCut n ≤ T → middleCut n ≤ V →
      ‖Jmix n (cutU n) T V (cutB n) (cutH n)‖ ≤ ε*n := by
  obtain ⟨C,hC,away⟩ := awayBound
  let K := C+2*Real.pi
  have hK : 0<K := by unfold K; positivity
  filter_upwards [middleScale, middleBudget (ε/K) (div_pos hε hK)] with n hs budget
  obtain ⟨hn,ht,hb,hh,hbm,hmn,hm,hscale⟩ := hs
  intro T V hT hV
  have hBH : cutB n ≤ cutH n := by
    have hL : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
    have hL2 : 1 ≤ (Nat.log 2 (n+2))^2 := one_le_pow₀ hL
    unfold cutH
    nlinarith [Nat.mul_le_mul_left (256*cutB n) hL2]
  have cap (L : ℕ) (hL : middleCut n ≤ L) : n/(L+1)*cutU n ≤ middleM n := by
    apply (Nat.mul_le_mul_right (cutU n) _).trans hm
    exact Nat.div_le_div_left (by omega) (by omega)
  have bounds (L : ℕ) (hL : middleCut n ≤ L) (i : ℕ×ℕ) (hi : i ∈ pairs n (cutU n) L) :
      0 < step i ∧ step i ≤ middleM n := by
    obtain ⟨hb,hd⟩ := mem_product.mp hi
    obtain ⟨hlo,hup⟩ := mem_Ioc.mp hb
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    exact ⟨Nat.mul_pos (by omega) hd1, (Nat.mul_le_mul hup hd2).trans (cap L hL)⟩
  have h := mix_sum_budget n (cutU n) T V (cutB n) (cutH n) (middleM n)
    (ht.trans hT) (ht.trans hV) (cap T hT) (cap V hV) K hK.le (cornerCost n (middleM n) (cutB n) (cutH n))
    (fun _ _ => cornerCost_nonneg ..) (by
      intro i hi j hj
      obtain ⟨hip, him⟩ := bounds _ hT i hi
      obtain ⟨hjp, hjm⟩ := bounds _ hV j hj
      have hg := (Nat.mul_le_mul_left (4*cutH n) ((Nat.gcd_le_left (step j) hip).trans him)).trans hscale
      exact assemble_atom _ _ _ _ _ _ _ _ _ _ hn hh hip hjp him hjm le_rfl le_rfl C hC.le
        (away _ _ _ _ _ _ _ _ hip hjp him hjm hmn le_rfl le_rfl)
        (common_peak _ _ _ _ _ _ _ _ _ _ hn hip hjp him hbm hg))
  change _ ≤ K*cornerBudget n (middleM n) (cutB n) (cutH n) at h
  have hb' := budget (middleM n) (cutB n) (cutH n) (Nat.floor_le (by positivity)) le_rfl hBH
  exact h.trans ((mul_le_mul_of_nonneg_left hb' hK.le).trans_eq (by field_simp))
end
end CornerFour


open Finset MeasureTheory

namespace CornerFour.B34

noncomputable section

/-- The frozen Vaughan coefficient for the half-open divisor band `(L,V]`. -/
def band (U L V m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => L < a ∧ a ≤ V ∧ U < m / a),
    (∑ d ∈ a.divisors.filter (fun d => U < d), muR d) * ArithmeticFunction.vonMangoldt (m/a)

theorem band_eq_sub_tails (U L V m : ℕ) (h : L ≤ V) :
    band U L V m = tau4 U L m - tau4 U V m := by
  unfold band tau4
  simp only [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases hL : L < a <;> by_cases hV : a ≤ V <;> by_cases hU : U < m / a <;>
    simp_all [not_lt.mpr, not_le.mp] <;> omega

theorem band_split (U L X V m : ℕ) (h₁ : L ≤ X) (h₂ : X ≤ V) :
    band U L V m = band U L X m + tau4 U X m - tau4 U V m := by
  rw [band_eq_sub_tails _ _ _ _ (h₁.trans h₂), band_eq_sub_tails _ _ _ _ h₁]
  ring

theorem band_cut_difference (U L X m : ℕ) (h₁ : U ≤ L) (h₂ : L ≤ X) :
    band U L X m = band U U X m - band U U L m := by
  rw [band_eq_sub_tails _ _ _ _ h₂, band_eq_sub_tails _ _ _ _ (h₁.trans h₂),
    band_eq_sub_tails _ _ _ _ h₁]
  ring

def freq (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ range (n+1), (a m : ℂ) * phase ((m:ℝ)*t)

def pair (n U V B H : ℕ) (a : ℕ → ℝ) : ℂ := ∫ t in (0:ℝ)..1,
  (wide n B H)ᶜ.indicator (fun x => freq n a x * freq4 n U V x * phase (-(n:ℝ)*x)) t

theorem freq_add (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    freq n (fun m => a m + b m) t = freq n a t + freq n b t := by
  simp [freq, add_mul, sum_add_distrib]

theorem freq_sub (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    freq n (fun m => a m - b m) t = freq n a t - freq n b t := by
  simp [freq, sub_mul, sum_sub_distrib]

private theorem integrable_pair (n U V B H : ℕ) (a : ℕ → ℝ) :
    IntervalIntegrable (fun t => (wide n B H)ᶜ.indicator
      (fun x => freq n a x * freq4 n U V x * phase (-(n:ℝ)*x)) t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : Continuous (fun x => freq n a x * freq4 n U V x * phase (-(n:ℝ)*x)) := by
    unfold freq freq4 phase
    fun_prop
  exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (wideMeas' ..).compl

theorem pair_add (n U V B H : ℕ) (a b : ℕ → ℝ) :
    pair n U V B H (fun m => a m + b m) = pair n U V B H a + pair n U V B H b := by
  unfold pair
  rw [← intervalIntegral.integral_add (integrable_pair n U V B H a) (integrable_pair n U V B H b)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ (wide n B H)ᶜ <;> simp [ht, freq_add, add_mul]

theorem pair_sub (n U V B H : ℕ) (a b : ℕ → ℝ) :
    pair n U V B H (fun m => a m - b m) = pair n U V B H a - pair n U V B H b := by
  unfold pair
  rw [← intervalIntegral.integral_sub (integrable_pair n U V B H a) (integrable_pair n U V B H b)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ (wide n B H)ᶜ <;> simp [ht, freq_sub, sub_mul]

theorem pair_band_split (n U L X V B H : ℕ) (h₁ : L ≤ X) (h₂ : X ≤ V) :
    pair n U V B H (band U L V) =
      pair n U V B H (band U L X) + pair n U V B H (tau4 U X) - J4 n U V B H := by
  have h : band U L V = fun m => (band U L X m + tau4 U X m) - tau4 U V m :=
    funext (fun m => band_split U L X V m h₁ h₂)
  rw [h, pair_sub, pair_add]
  rfl

theorem pair_band_cut_difference (n U L X V B H : ℕ) (h₁ : U ≤ L) (h₂ : L ≤ X) :
    pair n U V B H (band U L X) =
      pair n U V B H (band U U X) - pair n U V B H (band U U L) := by
  have h : band U L X = fun m => band U U X m - band U U L m :=
    funext (fun m => band_cut_difference U L X m h₁ h₂)
  rw [h, pair_sub]

def splitCut (n : ℕ) : ℕ := ⌊(n:ℝ)^(55/96:ℝ)⌋₊

theorem split_cut_bounds (n : ℕ) (hn : 0 < n) :
    cutU n ≤ cutB n ∧ cutB n ≤ splitCut n ∧ splitCut n ≤ cutT n := by
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1/16:ℝ) ≤ 1/3)),
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1/3:ℝ) ≤ 55/96)),
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (55/96:ℝ) ≤ 2/3))⟩

end
end CornerFour.B34
end SixCellUpper
