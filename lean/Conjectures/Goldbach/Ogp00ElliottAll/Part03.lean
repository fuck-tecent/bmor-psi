import Conjectures.Goldbach.Ogp00ElliottAll.Part02
import Conjectures.Goldbach.Ogp00ElliottAll.Part00
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.Stage2Elliott.SpectralBin
namespace AllScalesEPSElliott.Stage2Graph.Data
open Real Finset DirectedSpectral
open scoped Classical NNReal
noncomputable section
variable (G : Stage2Graph.Data)

private theorem good_compression {A C₂ : ℝ} (ha : G.Admissible A) (hW : 10 ≤ G.W)
    (hc : 0 < C₂) (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (ha' : ∀ e, ‖a e‖ ≤ 1)
    (hok : ¬G.exceptional j t minus a (exp 1*(G.K*(C₂*sqrt G.W)^G.J))) :
    ‖G.compressedOp j t minus a‖ ≤ 6 * exp 1 * G.K * (max 3 C₂ * sqrt G.W)^G.J := by
  let c := max 3 C₂
  let m : ℝ := 2 * exp 1 * G.K * (c * sqrt G.W)^G.J
  have hc3 : 3 ≤ c := le_max_left ..
  have hce : C₂ ≤ c := le_max_right ..
  have hc0 := hc.trans_le hce
  have hw0 : 0 < G.W := by linarith
  have hk : 0 < G.K := exp_pos _
  have hs : 1 ≤ sqrt G.W := one_le_sqrt.mpr (by linarith)
  have he : 1 ≤ exp 1 := one_le_exp (by norm_num)
  have hb1 : 1 ≤ (c * sqrt G.W)^G.J := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hs)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  let mn : ℝ≥0 := ⟨m,hm⟩
  have hlo : 2*G.K ≤ m := by
    calc
      _ ≤ 2*exp 1*G.K*1 := by linarith only [mul_le_mul_of_nonneg_right he hk.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hz : exp 1*(G.K*(C₂*sqrt G.W)^G.J) ≤ m := by
    dsimp [m]; rw [← mul_assoc (exp 1), show 2 * exp 1 * G.K = 2*(exp 1*G.K) by ring]
    apply mul_le_mul _ (pow_le_pow_left₀ (mul_nonneg hc.le (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hce (sqrt_nonneg _)) _) (by positivity) (by positivity)
    linarith only [mul_nonneg (exp_nonneg 1) hk.le]
  have hp : (8*G.W)^G.J ≤ ((c * sqrt G.W)^G.J)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul,mul_pow c _ 2,sq_sqrt hw0.le]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (by nlinarith only [hc3,sq_nonneg (c-3)] : (8:ℝ) ≤ c^2) hw0.le) _
  have hsquare : (2*G.K)^2*(8*G.W)^G.J ≤ m^2 := by
    apply (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    dsimp [m]
    gcongr
    linarith only [he]
  have hcomp := G.compressedOp_le j t minus a mn (fun ⟨z,hz',v,hv,he'⟩ =>
    hok ⟨z,hz.trans hz',v,hv,he'⟩) (G.schurWeight t) (G.level t)
    (fun i => sqrt_pos.mpr (G.siteWeight_pos _))
    (fun d i => by unfold level; positivity) (fun d i => (G.level_le t d i).trans hlo)
    (G.labelMatrix_level j t minus a) (G.labelMatrix_row ha j t minus a ha')
    (fun i hi => (G.level_sum_sq ha hw0 t i (mem_filter.mp hi).2).trans hsquare)
  change _ ≤ 3*m at hcomp
  exact hcomp.trans_eq (by dsimp [m,c]; ring)

theorem regular_bin_estimate {A C₂ : ℝ} (ha : G.Admissible A) (hW : 10 ≤ G.W)
    (hc : 0 < C₂) (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ)
    (hph : ∀ d q, ‖a d q‖ ≤ 1) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (htrace : G.wordMoment j ≤ (G.K*(C₂*sqrt G.W)^G.J)^(2*⌊G.L⌋₊))
    (hwt : ∀ i : Fin G.M, let N := ⌊G.T j⌋₊
      (∑ t ∈ range N, let n : ℤ := blockSite t i.val
        if (degree G.Q n : ℝ) ≤ 400 * log G.L then G.siteWeight n else 0) ≤
          2 * (N : ℝ) * G.S)
    {R : ℕ} (hR : ∀ e ∈ G.binPairs j, G.h*e.2*e.1 ≤ R) (hN : G.M ≤ ⌊G.T j⌋₊) :
    ‖G.binCorrelation j a f g true‖ ≤
      12*exp 1*G.S/G.L*G.K*(max 3 C₂ * sqrt G.W)^G.J +
      (G.K/G.L*(5:ℝ)^(400*log G.L)*(8*G.W)^G.J) *
      (R/G.M + 2*(G.M:ℝ)/⌊G.T j⌋₊ + 1/G.T j + 2*exp (-(2*⌊G.L⌋₊ : ℕ) : ℝ)) := by
  have hL := zero_lt_one.trans_le ha.1
  have hK : 0 < G.K := exp_pos _
  have hw : 0 < G.W := by linarith
  have ht : 0 < G.T j := mul_pos ((exp_pos _).trans_le ha.2.1) (exp_pos _)
  have hc' : 0 < max 3 C₂ := hc.trans_le (le_max_right ..)
  have H := G.averaged_correlation j a f g hL (Nat.ceil_pos.mpr (exp_pos _)) hN hR
    (D := G.K/G.L*(5:ℝ)^(400*log G.L)*(8*G.W)^G.J) (by positivity) (by positivity)
    (fun n hn => G.cut_prefix_row ha hw j n hn a f g hph hf hg) ht hf hg hwt
    (fun s => G.exceptional_fraction j s _ (fun e => hph e.val.1 e.val.2) (by positivity) htrace)
    (fun t _ s => G.good_compression ha hW hc j t s _ (fun e => hph e.val.1 e.val.2))
  exact H.trans_eq (by ring)

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.HighFrequency.CorrelationScales
namespace AllScalesEPSElliott
open Filter Real
noncomputable section

def bandCount (L W : ℝ) : ℕ := ⌊log L / (1200*W)⌋₊

theorem eta_at_correlation_scale {κ W u : ℝ} :
    exp (-(bandCount (exp (κ*√u)) W : ℝ)) ≤ exp 1 * exp (-(κ/(1200*W))*√u) := by
  have h := Nat.lt_floor_add_one (log (exp (κ*√u))/(1200*W))
  rw [log_exp] at h
  rw [← exp_add, exp_le_exp]
  unfold bandCount
  rw [log_exp]
  have hid : -(κ/(1200*W))*√u = -(κ*√u/(1200*W)) := by ring
  linarith

theorem centering_modulus_scale {L W l : ℝ} (hL : 1 ≤ L) (hW : 10 ≤ W)
    (hl : l ≤ L^(1/100 : ℝ)) :
    l * (2:ℝ)^bandCount L W * exp (bandCount L W) * L^(-(1/20):ℝ) ≤
      exp (-(bandCount L W : ℝ)) := by
  let J := bandCount L W
  have hlog := log_nonneg hL
  have hwpos : 0 < 1200*W := by linarith
  have hJ : (J:ℝ) * (1200*W) ≤ log L :=
    (le_div_iff₀ hwpos).mp (Nat.floor_le (div_nonneg hlog hwpos.le))
  have hJsmall : 12000*(J:ℝ) ≤ log L := by
    nlinarith only [hJ, mul_le_mul_of_nonneg_left hW (show 0 ≤ 1200*(J:ℝ) by positivity)]
  have hb : (2:ℝ)^J ≤ exp J := by
    rw [show (J:ℝ) = (J:ℝ)*1 by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  change l * 2^J * exp J * _ ≤ _
  calc
    _ ≤ L^(1/100:ℝ) * exp J * exp J * L^(-(1/20):ℝ) := by
      gcongr
    _ ≤ _ := by
      rw [rpow_def_of_pos hLpos, rpow_def_of_pos hLpos, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      change _ ≤ -(J:ℝ)
      linarith only [hJsmall, Nat.cast_nonneg (α:=ℝ) J]

theorem spectral_scale {C W : ℝ} (hC : 0 ≤ C)
    (hCW : C / √W ≤ exp (-6)) (J : ℕ) :
    exp (4*J) / exp (-(J:ℝ)) * (C / √W)^J ≤ exp (-(J:ℝ)) := by
  have h := pow_le_pow_left₀ (div_nonneg hC (sqrt_nonneg W)) hCW J
  calc
    _ ≤ exp (4*J) / exp (-(J:ℝ)) * (exp (-6))^J := by gcongr
    _ = _ := by rw [← exp_sub, ← exp_nat_mul, ← exp_add]; congr 1; ring

theorem correlation_scale_ranges {κ : ℝ} (hκ : 0 < κ) (hshort : κ ≤ 1/1280) :
    ∀ᶠ u : ℝ in atTop, ∀ l : ℝ, l ≤ exp (4*u^(1/4:ℝ)) →
      l ≤ (exp (κ*√u))^(1/100:ℝ) ∧ u ≤ exp (κ*√u) ∧
      exp (-√u/640) ≤ (exp (κ*√u))^(-2:ℝ) := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop (400/κ)
  have huE := (tendsto_exp_mul_div_rpow_atTop 2 κ hκ).comp tendsto_sqrt_atTop
  filter_upwards [hlim, huE.eventually_ge_atTop 1, eventually_gt_atTop (0:ℝ)]
    with u hu hex hpos l hl
  have hp : 0 < u^(1/4:ℝ) := rpow_pos_of_pos hpos _
  have hs : (u^(1/4:ℝ))^2 = √u := by
    rw [← rpow_mul_natCast hpos.le, sqrt_eq_rpow]
    norm_num
  have h400 : 400 ≤ κ*u^(1/4:ℝ) := by
    change 400/κ ≤ u^(1/4:ℝ) at hu
    rw [div_le_iff₀ hκ] at hu
    linarith
  have hx : u ≤ exp (κ*√u) := by
    change 1 ≤ exp (κ*√u) / (√u)^(2:ℝ) at hex
    rw [rpow_two, sq_sqrt hpos.le, one_le_div hpos] at hex
    exact hex
  refine ⟨hl.trans ?_, hx, ?_⟩
  · rw [← exp_mul, exp_le_exp, ← hs]
    nlinarith only [mul_le_mul_of_nonneg_right h400 hp.le]
  · rw [← exp_mul, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hshort (sqrt_nonneg u)]

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.TruncatedPadding.PrimeBands
namespace AllScalesEPSElliott
open Real Finset
noncomputable section

def primeBandEdge (L W : ℝ) (i : ℕ) : ℝ :=
  exp ((199/200)*log L + 6*W*i)

def centeredPrimeBand (L W : ℝ) (l i : ℕ) : Finset ℕ :=
  (primesTo (exp L)).filter fun p =>
    p % 5=1 ∧ primeBandEdge L W i ≤ log p ∧ log p < primeBandEdge L W (i+1) ∧ ¬p ∣ l

theorem last_primeBandEdge_le {L W : ℝ} (hL : 1 ≤ L) (hW : 0 < W) :
    primeBandEdge L W (bandCount L W) ≤ L := by
  have hf := Nat.floor_le (div_nonneg (log_nonneg hL) (show 0 ≤ 1200*W by positivity))
  have hj := (le_div_iff₀ (show 0 < 1200*W by positivity)).mp hf
  change (bandCount L W:ℝ) * (1200*W) ≤ log L at hj
  apply (le_log_iff_exp_le (zero_lt_one.trans_le hL)).mp
  linarith only [hj]

private theorem edge_sum_le {L W : ℝ} (hW : 1 ≤ W) (n : ℕ) :
    (∑ i ∈ range n, primeBandEdge L W (i+1)) ≤ 2 * primeBandEdge L W n := by
  have hg : 2 ≤ exp (6*W) := by linarith [add_one_le_exp (6*W)]
  induction n with
  | zero => simp [primeBandEdge, (exp_pos _).le]
  | succ n ih =>
    rw [sum_range_succ]
    have he : primeBandEdge L W (n+1) = primeBandEdge L W n * exp (6*W) := by
      rw [primeBandEdge, primeBandEdge, ← exp_add]
      push_cast
      congr 1
      ring
    rw [he]
    have h := mul_le_mul_of_nonneg_left hg (exp_nonneg ((199/200)*log L+6*W*n))
    change primeBandEdge L W n * 2 ≤ primeBandEdge L W n * exp (6*W) at h
    linarith only [ih,h]

theorem centered_label_log_le {L W : ℝ} (hL : 1 ≤ L) (hW : 1 ≤ W) (l : ℕ)
    (p : ℕ → ℕ) (hp : ∀ i < bandCount L W, p i ∈ centeredPrimeBand L W l i) :
    log ((∏ i ∈ range (bandCount L W), p i : ℕ) : ℝ) ≤ 2*L := by
  push_cast
  rw [Real.log_prod]
  · calc
      _ ≤ ∑ i ∈ range (bandCount L W), primeBandEdge L W (i+1) :=
        sum_le_sum fun i hi => (mem_filter.mp (hp i (mem_range.mp hi))).2.2.2.1.le
      _ ≤ 2 * primeBandEdge L W (bandCount L W) := edge_sum_le hW _
      _ ≤ 2*L := by gcongr; exact last_primeBandEdge_le hL (zero_lt_one.trans_le hW)
  · intro i hi
    exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp (hp i (mem_range.mp hi))).1).ne_zero

theorem centeredPrimeBand_disjoint {L W : ℝ} (hW : 0 ≤ W) (l : ℕ) {i j : ℕ} (hij : i < j) :
    Disjoint (centeredPrimeBand L W l i) (centeredPrimeBand L W l j) := by
  apply disjoint_left.mpr
  intro p hpi hpj
  have hlo := (mem_filter.mp hpj).2.2.1
  have hhi := (mem_filter.mp hpi).2.2.2.1
  have hm : primeBandEdge L W (i+1) ≤ primeBandEdge L W j := by
    unfold primeBandEdge
    gcongr
    exact_mod_cast hij
  exact (not_lt_of_ge (hm.trans hlo)) hhi

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.SpectralScales
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real Filter
noncomputable section

def spectralRowBound (G : Stage2Graph.Data) : ℝ :=
  (G.K/G.L) * (5:ℝ)^(400*log G.L) * (8*G.W)^G.J

def maxStep (G : Stage2Graph.Data) := ⌊exp (102*G.L)⌋₊

theorem spectral_supply_bounds (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 1 ≤ G.W) : 1 ≤ G.S ∧ G.W^G.J ≤ G.V ∧ 1 ≤ G.V ∧
      (G.J:ℝ) ≤ log G.L ∧ (G.bins.card:ℝ) ≤ 101*G.L/G.η := by
  have hS : 1 ≤ G.S := one_le_prod₀ (fun p _ => by
    change (1:ℝ) ≤ 1+4/p
    exact le_add_of_nonneg_right (by positivity))
  have hmass := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have hV : G.W^G.J ≤ G.V := by
    rw [← show (∏ _i : Fin G.J, G.W) = G.W^G.J by simp]
    exact prod_le_prod₀ (fun _ _ => zero_le_one.trans hW) (fun i _ => (hmass i).1)
  have hJ := (ha.2.2.2.2.2.2.2.2.2.2.1).trans (div_le_self (log_nonneg ha.1) (by linarith only [hW]))
  refine ⟨hS,hV,(one_le_pow₀ hW).trans hV,hJ,?_⟩
  have hη : 0 < G.η := exp_pos _
  have hη1 : G.η ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hL := ha.1
  have hm : 1 ≤ G.L/G.η := (one_le_div hη).mpr (hη1.trans hL)
  have h0 : 0 ≤ 100*G.L/G.η := div_nonneg (by linarith only [hL]) hη.le
  simp only [bins,Nat.card_Icc,Nat.sub_zero,Nat.cast_add_one]
  have hf := Nat.floor_le h0
  rw [mul_div_assoc] at hf ⊢
  rw [mul_div_assoc (101:ℝ)]
  linarith only [hf,hm]

private theorem row_bound_eventually {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.W = W → G.Admissible A →
      G.spectralRowBound ≤ exp (L/2) := by
  let c := 4+400*log 5+log (8*W)
  have hw : 1 ≤ 8*W := by linarith only [hW]
  have hc : 0 < c := by dsimp [c]; linarith only [log_nonneg hw,log_nonneg (by norm_num : (1:ℝ)≤5)]
  have ht := (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).bound
    (show 0 < 1/(2*c) by positivity)
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with L ht hL G A hGL hGW ha
  have hJ := (G.spectral_supply_bounds ha (by rw [hGW]; linarith only [hW])).2.2.2.1
  rw [hGL] at hJ
  simp only [rpow_one,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL),abs_of_nonneg (zero_le_one.trans hL)] at ht
  have ht' : c*log L ≤ L/2 := by
    rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)] at ht
    linarith only [ht]
  have hWpos : 0 < 8*W := zero_lt_one.trans_le hw
  have hh : (8*W)^G.J = exp (G.J*log (8*W)) := by rw [exp_nat_mul,exp_log hWpos]
  unfold spectralRowBound K
  rw [hGL,hGW,hh,rpow_def_of_pos (by norm_num : (0:ℝ)<5)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_self (exp_nonneg _) hL) (exp_nonneg _)) (exp_nonneg _)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  dsimp [c] at ht'
  linarith only [ht',hJ,mul_le_mul_of_nonneg_right hJ (log_nonneg hw)]

private theorem step_le (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j : ℕ} (hj : j ∈ G.bins) (e : ℕ × ℕ) (he : e ∈ G.binPairs j) :
    G.h * e.2 * e.1 ≤ G.maxStep := by
  have hL := ha.1
  have hη : 0 < G.η := exp_pos _
  have hη1 : G.η ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hjle : (j:ℝ)*G.η ≤ 100*G.L := (le_div_iff₀ hη).mp
    ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity)))
  have hq := (mem_filter.mp he).2.2.2
  have hpos : 0 < ((e.1*e.2:ℕ):ℝ) ∨ ((e.1*e.2:ℕ):ℝ) = 0 :=
    (Nat.cast_nonneg (α:=ℝ) (e.1*e.2)).lt_or_eq.imp_right Eq.symm
  rcases hpos with hp | hz
  · have hlog := (log_lt_iff_lt_exp hp).mp hq
    rw [Nat.cast_add_one,add_mul,one_mul] at hlog
    have hh : (G.h:ℝ) ≤ exp G.L := (ha.2.2.2.1).trans ((by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL (by norm_num : (1/100:ℝ)≤1) :
      G.L^(1/100:ℝ) ≤ G.L).trans (by linarith only [add_one_le_exp G.L]))
    apply Nat.le_floor
    push_cast
    calc
      _ = (G.h:ℝ) * ((e.1 * e.2 : ℕ):ℝ) := by push_cast; ring
      _ ≤ exp G.L * exp (j*G.η+G.η) := mul_le_mul hh hlog.le hp.le (exp_nonneg _)
      _ ≤ _ := by rw [←exp_add,exp_le_exp]; linarith only [hL,hjle,hη1]
  · have hz' : e.1*e.2 = 0 := by exact_mod_cast hz
    rw [mul_right_comm,mul_assoc,hz',mul_zero]
    exact Nat.zero_le _

theorem block_error_scale {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.W = W → 1000 ≤ A →
      G.Admissible A → ∀ j ∈ G.bins,
      let N := ⌊G.T j⌋₊
      0 < G.M ∧ G.M ≤ N ∧ (∀ e ∈ G.binPairs j, G.h*e.2*e.1 ≤ G.maxStep) ∧
        G.spectralRowBound * ((G.maxStep:ℝ)/G.M + 2*(G.M:ℝ)/N + 1/G.T j +
          2*exp (-(2*⌊L⌋₊:ℕ):ℝ)) ≤ 5*exp (-L/2) := by
  filter_upwards [row_bound_eventually hW,eventually_ge_atTop (110:ℝ)] with L hD hL G A hGL hGW hA ha j hj
  let N := ⌊G.T j⌋₊
  have h1 : 1 ≤ L := by linarith only [hL]
  have he2 : 2 ≤ exp L := by linarith only [add_one_le_exp L,hL]
  have hp := zero_lt_one.trans_le h1
  have hMlo : exp (103*L) ≤ (G.M:ℝ) := hGL ▸ Nat.le_ceil _
  have hMpos : 0 < (G.M:ℝ) := (exp_pos _).trans_le hMlo
  have hMhi : (G.M:ℝ) ≤ exp (104*L) := by
    have hceil := Nat.ceil_lt_add_one (exp_nonneg (103*L))
    have hr : 1 ≤ exp (103*L) := one_le_exp (by positivity)
    have hh := mul_le_mul_of_nonneg_left he2 (exp_nonneg (103*L))
    rw [← exp_add,show 103*L+L=104*L by ring] at hh
    change (⌈exp (103*G.L)⌉₊ : ℝ) ≤ _
    rw [hGL]
    linarith only [hceil,hr,hh]
  have hx := ha.2.1
  rw [hGL] at hx
  have hT : exp (107*L) ≤ G.T j := by
    have hh : 107*L ≤ L^A := by
      refine (by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hp.le,hL] : 107*L ≤ L^2).trans ?_
      simpa using rpow_le_rpow_of_exponent_le h1 (by linarith only [hA] : (2:ℝ)≤A)
    apply ((exp_le_exp.mpr hh).trans hx).trans
    exact le_mul_of_one_le_right ((exp_pos _).trans_le hx).le (one_le_exp (by unfold η; positivity))
  have hNlo : exp (106*L) ≤ (N:ℝ) := by
    have hr := mul_le_mul_of_nonneg_left he2 (exp_nonneg (106*L))
    rw [← exp_add,show 106*L+L=107*L by ring] at hr
    have ho : 1 ≤ exp (106*L) := one_le_exp (by positivity)
    have hfl := Nat.lt_floor_add_one (G.T j)
    change G.T j < (N:ℝ)+1 at hfl
    linarith only [hfl,hT,hr,ho]
  have hN := (exp_pos _).trans_le hNlo
  have hTf := (exp_pos _).trans_le hT
  have hR : (G.maxStep:ℝ) ≤ exp (102*L) := by change (⌊exp (102*G.L)⌋₊:ℝ) ≤ _; rw [hGL]; exact Nat.floor_le (exp_nonneg _)
  have hb₁ : (G.maxStep:ℝ)/G.M ≤ exp (-L) := by
    refine (div_le_div₀ (exp_nonneg _) hR (exp_pos _) hMlo).trans_eq ?_
    rw [← exp_sub]; congr 1; ring
  have hb₂ : (G.M:ℝ)/N ≤ exp (-L) := by
    apply (div_le_div₀ (exp_nonneg _) hMhi (exp_pos _) hNlo).trans
    rw [←exp_sub,exp_le_exp]; linarith only [hL]
  have hb₃ : 1/G.T j ≤ exp (-L) := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr (by linarith only [hL])).trans hT)
  have hb₄ : 2*exp (-(2*⌊L⌋₊:ℕ):ℝ) ≤ exp (-L) := by
    rw [← le_div_iff₀ (exp_pos _),← exp_sub]
    push_cast
    have hf := Nat.lt_floor_add_one L
    exact (by linarith only [add_one_le_exp (1:ℝ)] : 2 ≤ exp 1).trans
      (exp_le_exp.mpr (by linarith only [hL,hf]))
  refine ⟨by exact_mod_cast hMpos,by exact_mod_cast (hMhi.trans ((exp_le_exp.mpr
    (by linarith only [hL] : 104*L≤106*L)).trans hNlo)), G.step_le ha hj,?_⟩
  have hd := hD G hGL hGW ha
  change G.spectralRowBound * ((G.maxStep:ℝ)/G.M + 2*(G.M:ℝ)/N + 1/G.T j +
    2*exp (-(2*⌊L⌋₊:ℕ):ℝ)) ≤ _
  calc
    _ ≤ exp (L/2) * (5*exp (-L)) := by
      apply mul_le_mul hd _ (by positivity) (exp_nonneg _)
      rw [mul_div_assoc]
      linarith only [hb₁,hb₂,hb₃,hb₄]
    _ = _ := by rw [mul_left_comm,← exp_add]; congr 2; ring

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.SpectralSumScale
namespace AllScalesEPSElliott.Stage2Graph.Data

open Filter Finset Real
noncomputable section

theorem exists_spectral_width (C₃ : ℝ) (hC : 0 ≤ C₃) :
    ∃ W : ℝ, 10 ≤ W ∧ exp 5*C₃ / sqrt W ≤ exp (-1) := by
  let v := exp 6 * C₃
  let W := max 10 (v^2)
  have hv : 0 ≤ v := mul_nonneg (exp_nonneg _) hC
  have hW : (10:ℝ) ≤ W := le_max_left ..
  have h₁ : v ≤ sqrt W := (le_sqrt hv (by linarith only [hW])).mpr (le_max_right ..)
  refine ⟨W,hW,(div_le_iff₀ (sqrt_pos.mpr (by linarith only [hW]))).mpr ?_⟩
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h₁ (exp_nonneg (-1)))
  dsimp [v]
  rw [← mul_assoc,← exp_add]
  norm_num

private theorem cut_factors {G : Stage2Graph.Data} {A : ℝ} (ha : G.Admissible A)
    (hW : 10 ≤ G.W) (hlarge : log G.L ≤ G.L^(9/10:ℝ)) :
    2^G.J * (G.K⁻¹ + G.L^(-100:ℝ) + exp (-2*G.W*G.J)) + exp (-(G.L^(9/10:ℝ))) ≤
      4*exp (-(G.J:ℝ)) := by
  have hJ := (G.spectral_supply_bounds ha (by linarith only [hW])).2.2.2.1
  have hj := Nat.cast_nonneg (α:=ℝ) G.J
  have hLp := zero_lt_one.trans_le ha.1
  have hb : (2:ℝ)^G.J ≤ exp G.J := by
    simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num)
      (by linarith only [add_one_le_exp (1:ℝ)] : 2 ≤ exp 1) G.J
  have h1 : 2^G.J*G.K⁻¹ ≤ exp (-(G.J:ℝ)) := by
    rw [K,← exp_neg]
    apply (mul_le_mul_of_nonneg_right hb (exp_nonneg _)).trans
    rw [←exp_add,exp_le_exp]; linarith only [hj]
  have h2 : 2^G.J*G.L^(-100:ℝ) ≤ exp (-(G.J:ℝ)) := by
    rw [rpow_def_of_pos hLp]
    apply (mul_le_mul_of_nonneg_right hb (exp_nonneg _)).trans
    rw [←exp_add,exp_le_exp]; linarith only [hJ,hj]
  have h3 : 2^G.J*exp (-2*G.W*G.J) ≤ exp (-(G.J:ℝ)) := by
    apply (mul_le_mul_of_nonneg_right hb (exp_nonneg _)).trans
    rw [←exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hW hj,hj]
  have h4 := exp_le_exp.mpr (neg_le_neg (hJ.trans hlarge))
  linarith only [h1,h2,h3,h4]

private theorem principal_bins {G : Stage2Graph.Data} {A C : ℝ} (ha : G.Admissible A)
    (hW : 10 ≤ G.W) (hC : 0 ≤ C) (hfit : exp 5*C/sqrt G.W ≤ exp (-1)) :
    (G.bins.card:ℝ) * (12*exp 1*G.S/G.L*G.K*(C*sqrt G.W)^G.J) ≤
      (101*12*exp 1)*(G.S*G.V)*exp (-(G.J:ℝ)) := by
  obtain ⟨hS,hV,_,_,hbins⟩ := G.spectral_supply_bounds ha (by linarith only [hW])
  have hw : 0 < G.W := by linarith only [hW]
  have hK := exp_pos (4*G.J)
  have hη := exp_pos (-(G.J:ℝ))
  have hs := zero_lt_one.trans_le hS
  have hl := zero_lt_one.trans_le ha.1
  let B := C*sqrt G.W
  have hstep : exp 5*B ≤ exp (-1)*G.W := by
    have h₁ := (div_le_iff₀ (sqrt_pos.mpr hw)).mp hfit
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg G.W)
    dsimp [B]
    nlinarith only [h₂,mul_assoc (exp (-1)) (sqrt G.W) (sqrt G.W),
      congrArg (fun y : ℝ => exp (-1)*y) (Real.mul_self_sqrt hw.le)]
  have hpow := pow_le_pow_left₀ (mul_nonneg (exp_nonneg _) (mul_nonneg hC (sqrt_nonneg _))) hstep G.J
  rw [mul_pow (exp 5) B,mul_pow (exp (-1)) G.W,← exp_nat_mul,← exp_nat_mul,mul_neg,mul_one] at hpow
  have hke : G.K / G.η = exp (G.J*5) := by
    rw [K,η,← exp_sub]; congr 1; ring
  have hmaj : G.K / G.η * B^G.J ≤ G.V*exp (-(G.J:ℝ)) :=
    hke ▸ hpow.trans ((mul_le_mul_of_nonneg_left hV (exp_nonneg _)).trans_eq (mul_comm ..))
  change _ * (12*exp 1*G.S/G.L*G.K*B^G.J) ≤ _
  calc
    _ ≤ (101*G.L/G.η) * (12*exp 1*G.S/G.L*G.K*B^G.J) :=
      mul_le_mul_of_nonneg_right hbins (by dsimp [B]; have : 0 ≤ G.K := hK.le; positivity)
    _ = (101*12*exp 1*G.S)*(G.K/G.η*B^G.J) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmaj (by positivity)).trans_eq (by ring)

theorem regular_cut_sum_scale {W C Ccut : ℝ} (hW : 10 ≤ W) (hC : 0 ≤ C) (hcut : 0 ≤ Ccut)
    (hfit : exp 5*C/sqrt W ≤ exp (-1)) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.W = W → G.Admissible A →
      G.J = ⌊log L/(2400*W)⌋₊ → ∀ F R : ℕ → ℂ,
      (∀ j ∈ G.bins, ‖R j‖ ≤ 12*exp 1*G.S/L*G.K*(C*sqrt W)^G.J + 5*exp (-L/2)) →
      (∑ j ∈ G.bins, ‖F j-R j‖) ≤ Ccut*G.S*G.V*
        (2^G.J*(G.K⁻¹+L^(-100:ℝ)+exp (-2*W*G.J)) + exp (-(L^(9/10:ℝ)))) →
      ‖∑ j ∈ G.bins, F j‖ ≤ ((101*12*exp 1+505+4*Ccut)*exp 1) * G.S*G.V *
        L^(-(1/(2400*W)):ℝ) := by
  have h₁ := (isLittleO_log_rpow_atTop (r:=9/10) (by norm_num)).bound (show (0:ℝ)<1 by norm_num)
  have h₂ := (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).bound (show (0:ℝ)<1/6 by norm_num)
  filter_upwards [h₁,h₂,eventually_ge_atTop (1:ℝ)] with L h₁ h₂ hL G A hGL hGW ha hJ F R hreg hdel
  have hLp := zero_lt_one.trans_le hL
  have hW' : 10 ≤ G.W := hGW ▸ hW
  obtain ⟨hS,_,hV,hj,hbins⟩ := G.spectral_supply_bounds ha (by linarith only [hW'])
  rw [hGL] at hj hbins
  have hs := zero_lt_one.trans_le hS
  have hv := zero_lt_one.trans_le hV
  have hsv : 1 ≤ G.S*G.V := one_le_mul_of_one_le_of_one_le hS hV
  simp only [rpow_one,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL),
    abs_of_nonneg (rpow_nonneg hLp.le _),abs_of_nonneg hLp.le,one_mul] at h₁ h₂
  let η := exp (-(G.J:ℝ))
  have hη : 0 < η := exp_pos _
  have hscale : η ≤ exp 1 * L^(-(1/(2400*W)):ℝ) := by
    rw [rpow_def_of_pos hLp,←exp_add]
    apply exp_le_exp.mpr
    have hf := Nat.lt_floor_add_one (log L/(2400*W))
    rw [← hJ] at hf
    rw [show log L * -(1/(2400*W)) = -(log L/(2400*W)) by ring]
    linarith only [hf]
  have hbulk : (G.bins.card:ℝ)*(5*exp (-L/2)) ≤ 505 * (G.S*G.V)*η := by
    have he : L*exp (G.J:ℝ)*exp (-L/2) ≤ η := by
      nth_rw 1 [←exp_log hLp]
      rw [←exp_add,←exp_add]
      apply exp_le_exp.mpr
      linarith only [hj,h₂]
    have hηinv : G.η⁻¹ = exp G.J := by rw [Data.η,←exp_neg,neg_neg]
    calc
      _ ≤ (101*L/G.η)*(5*exp (-L/2)) := mul_le_mul_of_nonneg_right hbins (by positivity)
      _ = 505*(L*exp G.J*exp (-L/2)) := by rw [div_eq_mul_inv,hηinv]; ring
      _ ≤ 505*η := mul_le_mul_of_nonneg_left he (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hsv]) hη.le
  have hmain := principal_bins ha hW' hC (hGW ▸ hfit)
  rw [hGL,hGW] at hmain
  have hfac := cut_factors ha hW' (by simpa only [hGL] using h₁)
  rw [hGL,hGW] at hfac
  have hd := hdel.trans (mul_le_mul_of_nonneg_left hfac (mul_nonneg (mul_nonneg hcut hs.le) hv.le))
  have hreg' := sum_le_sum hreg
  simp only [sum_const,nsmul_eq_mul,mul_add] at hreg'
  have hsum := sum_le_sum (s:=G.bins) (fun j _ => norm_le_insert' (F j) (R j))
  rw [sum_add_distrib] at hsum
  refine (norm_sum_le ..).trans (hsum.trans ?_)
  calc
    _ ≤ ((101*12*exp 1+505+4*Ccut)*(G.S*G.V))*η := by
      dsimp [η] at hbulk ⊢
      linarith only [hd,hmain,hbulk,hreg']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (by positivity)).trans_eq (by ring)

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.SpectralCorrelation
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Filter Real
noncomputable section

theorem directed_graph_correlation (input : OpenAI007WordwiseTraceAndCutInput) :
    ∃ A ≥ (1000:ℝ), ∃ W ≥ (10:ℝ), ∃ Cspec > (0:ℝ),
      ∀ᶠ L : ℝ in atTop, ∀ G : Stage2Graph.Data, G.L = L → G.W = W → G.Admissible A →
      G.J = ⌊log L/(2400*W)⌋₊ → ∀ (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ),
        (∀ d q, ‖a d q‖ ≤ 1) → (∀ n, 0 < n → ‖f n‖ ≤ 1) → (∀ n, 0 < n → ‖g n‖ ≤ 1) →
        ‖∑ j ∈ G.bins, G.binCorrelation j a f g false‖ ≤ Cspec * G.S*G.V * L^(-(1/(2400*W))) := by
  obtain ⟨C₁,_,C₂,h₂,Ccut,hcut,hinput⟩ := input.estimate
  let A := max 1000 (C₁+21)
  have hA : 1000 ≤ A := le_max_left ..
  have hA' : C₁+20 < A := (by linarith : C₁+20<C₁+21).trans_le (le_max_right ..)
  let C := max 3 C₂
  have hC : 0 ≤ C := h₂.le.trans (le_max_right ..)
  obtain ⟨W,hW,hfit⟩ := exists_spectral_width C hC
  refine ⟨A,hA,W,hW,(101*12*exp 1+505+4*Ccut)*exp 1,by positivity,?_⟩
  filter_upwards [hinput A hA hA' W hW,block_error_scale hW,regular_cut_sum_scale hW hC hcut.le hfit]
    with L hI hE hsum G hL hGW ha hJ a f g hph hf hg
  obtain ⟨htrace,hdel,hweight⟩ := hI G hL hGW ha
  apply hsum G hL hGW ha hJ (fun j => G.binCorrelation j a f g false) (fun j => G.binCorrelation j a f g true)
  · intro j hj
    obtain ⟨_,hn,hr,herr⟩ := hE G hL hGW hA ha j hj
    have ht := htrace j hj
    rw [← hGW,← hL] at ht
    have H := G.regular_bin_estimate ha (hGW ▸ hW) h₂ j a f g hph hf hg ht (by simpa only [hL] using hweight j hj) hr hn
    rw [← hL] at herr
    refine H.trans ?_
    rw [← hGW,← hL]
    exact add_le_add le_rfl herr
  · apply (sum_le_sum (fun j _ => G.complex_deletion_le_envelope j a f g hph hf hg
      ((exp_nonneg _).trans ha.2.1))).trans
    exact hdel

end
end AllScalesEPSElliott.Stage2Graph.Data
