import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Filter Topology

theorem Conjectures.TriangleLogSaving.N04a : (∀ (Ncnt Tb : ℝ → ℝ) (C1 C2 : ℝ),
  0 ≤ C1 → 0 ≤ C2 →
  (∀ T : ℝ, 2 * Real.pi * Real.exp 1 ≤ T →
    |Ncnt T - (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))|
      ≤ C1 * Real.log T) →
  (∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N →
    let Ta : ℝ := Real.rpow N (1 / 4 : ℝ)
    let x0 : ℝ := (N / 2) * (1 - Real.rpow N (-1 / 10 : ℝ))
    Ta ≤ Tb N ∧
    |(Ncnt (Tb N) - Ncnt Ta) - Real.sqrt x0 / 4|
      ≤ C2 * Real.log (Tb N + 2)) →
  (∃ C3 N1 : ℝ, 0 < C3 ∧ ∀ N : ℝ, N1 ≤ N →
    |Real.log (Tb N) - ((1 / 2 : ℝ) * Real.log N - Real.log (Real.log N))| ≤ C3) ∧
  Filter.Tendsto
    (fun N : ℝ =>
      (1 / (6 * Real.pi)) *
        ((Real.log (Tb N / (2 * Real.pi))) ^ 3 -
         (Real.log (Real.rpow N (1 / 4 : ℝ) / (2 * Real.pi))) ^ 3) /
        (Real.log N) ^ 3)
    Filter.atTop (nhds (7 / (384 * Real.pi)))) := by
  intro Z T C D hc hd formula budget
  obtain ⟨N0, budget⟩ := budget
  let p := 2 * Real.pi
  have pp : 0 < p := by unfold p; positivity
  have p1 : 1 ≤ p := by unfold p; linarith [Real.two_le_pi]
  let b := Real.log (p * Real.exp 1)
  have bp : 0 ≤ b := Real.log_nonneg (one_le_mul_of_one_le_of_one_le p1
    (Real.one_le_exp_iff.mpr zero_le_one))
  let K := 16 + 2*p
  have kp : 0 < K := by unfold K; positivity
  let B := |Real.log p| + |Real.log 24| + |Real.log (4*K)| + 1
  have bpos : 0 < B := by unfold B; positivity
  let a := fun N : ℝ => N ^ (1/4:ℝ)
  have ta : Tendsto a atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)
  have tl := Real.tendsto_log_atTop.comp ta
  have tr : Tendsto (fun N : ℝ => Real.rpow N (-1/10:ℝ)) atTop (𝓝 0) := by
    rw [neg_div]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have main : ∀ᶠ N : ℝ in atTop, 0 < T N ∧
      |Real.log (T N) - (1/2*Real.log N - Real.log (Real.log N))| ≤ B := by
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop N0, ta.eventually (eventually_ge_atTop 2),
      ta.eventually (eventually_ge_atTop (p*Real.exp 1)), ta.eventually (eventually_ge_atTop (4*p*C)),
      ta.eventually (eventually_ge_atTop (16*p*D)),ta.eventually (eventually_ge_atTop K),
      tl.eventually (eventually_ge_atTop 1),tl.eventually (eventually_ge_atTop (2*b)),
      tr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with N hn hn0 a2 ap ac ad ak l1 lb ht
    let t := a N
    let u := T N
    let x := N/2*(1-Real.rpow N (-1/10:ℝ))
    obtain ⟨tu,err⟩ := budget N hn0
    change t ≤ u at tu
    change |Z u - Z t - Real.sqrt x/4| ≤ D * Real.log (u+2) at err
    change 2 ≤ t at a2
    change p*Real.exp 1 ≤ t at ap
    change 4*p*C ≤ t at ac
    change 16*p*D ≤ t at ad
    change K ≤ t at ak
    change 1 ≤ Real.log t at l1
    change 2*b ≤ Real.log t at lb
    change Real.rpow N (-1/10:ℝ) < 1/2 at ht
    have tp : 0 < t := by linarith
    have up := tp.trans_le tu
    have lu := Real.log_le_log tp tu
    have bounds (y : ℝ) (hy : t ≤ y) :
        y*Real.log y ≤ 4*p*Z y ∧ p*Z y ≤ 2*y*Real.log y := by
      have yp := tp.trans_le hy
      have ly := Real.log_le_log tp hy
      have lp : 0 ≤ Real.log y := by linarith
      have h := formula y (ap.trans hy)
      change |Z y - y/p * Real.log (y/(p*Real.exp 1))| ≤ C*Real.log y at h
      rw [Real.log_div yp.ne' (by positivity)] at h
      change |Z y - y/p*(Real.log y-b)| ≤ _ at h
      obtain ⟨h1,h2⟩ := abs_le.mp h
      field_simp at h1 h2
      have ec := mul_le_mul_of_nonneg_right (ac.trans hy) lp
      constructor
      · nlinarith only [ec,h1,mul_le_mul_of_nonneg_left (lb.trans ly) yp.le]
      · nlinarith only [ec,h2,mul_nonneg yp.le bp,mul_nonneg yp.le lp]
    have t4 : t^4 = N := by
      unfold t a
      rw [← Real.rpow_mul_natCast hn.le]
      norm_num
    have h0 : 0 < Real.rpow N (-1/10:ℝ) := Real.rpow_pos_of_pos hn _
    have xp : 0 ≤ x := by unfold x; exact mul_nonneg (by positivity) (by linarith)
    have sl : t^2/2 ≤ Real.sqrt x := by
      apply (Real.le_sqrt (by positivity) xp).mpr
      unfold x
      nlinarith only [t4,mul_lt_mul_of_pos_left ht hn]
    have su : Real.sqrt x ≤ t^2 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      unfold x
      nlinarith only [t4,mul_pos hn h0,hn]
    have ul : Real.log (u+2) ≤ 2*Real.log u := by
      have h := Real.log_le_log (by positivity : 0 < u+2) (show u+2 ≤ u^2 by nlinarith)
      rwa [Real.log_pow,Nat.cast_ofNat] at h
    have e : 8*p*(D*Real.log (u+2)) ≤ u*Real.log u := by
      nlinarith only [mul_le_mul_of_nonneg_left ul (by positivity : 0 ≤ p*D),
        mul_le_mul_of_nonneg_right (ad.trans tu) (by linarith : 0 ≤ Real.log u)]
    obtain ⟨lo,hi⟩ := abs_le.mp err
    have bt := bounds t le_rfl
    have bu := bounds u tu
    have uq : u*Real.log u ≤ K*t^2 := by
      unfold K
      nlinarith only [bu.1,bt.2,e,mul_le_mul_of_nonneg_left hi pp.le,
        mul_le_mul_of_nonneg_left su pp.le,
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos tp) tp.le,tp]
    have lq : p*t^2 ≤ 24*(u*Real.log u) := by
      nlinarith only [bu.2,bt.1,e,mul_le_mul_of_nonneg_left lo pp.le,
        mul_le_mul_of_nonneg_left sl pp.le, mul_nonneg tp.le (by linarith : 0 ≤ Real.log t),
        mul_nonneg up.le (by linarith : 0 ≤ Real.log u)]
    have logt : Real.log t = 1/4 * Real.log N := Real.log_rpow hn _
    have lp : 0 < Real.log N := by linarith
    have un : u ≤ N := by
      rw [← t4]
      calc
        _ ≤ u*Real.log u := le_mul_of_one_le_right up.le (l1.trans lu)
        _ ≤ K*t^2 := uq
        _ ≤ t*t^2 := mul_le_mul_of_nonneg_right ak (sq_nonneg _)
        _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by decide)
    have low : p*t^2 ≤ 24*(u*Real.log N) :=
      lq.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.log_le_log up un) up.le) (by norm_num))
    have high : u*Real.log N ≤ 4*K*t^2 := by
      nlinarith only [uq,mul_le_mul_of_nonneg_left lu up.le,congrArg (fun z => u*z) logt]
    have lh := Real.log_le_log (by positivity) low
    have uh := Real.log_le_log (by positivity) high
    rw [Real.log_mul pp.ne' (by positivity),Real.log_pow,Nat.cast_ofNat,
      Real.log_mul (x := (24:ℝ)) (by norm_num) (by positivity),Real.log_mul up.ne' lp.ne'] at lh
    rw [Real.log_mul up.ne' lp.ne', Real.log_mul (x := 4*K) (by positivity) (by positivity),
      Real.log_pow,Nat.cast_ofNat] at uh
    refine ⟨up,abs_le.mpr ?_⟩
    change -B ≤ Real.log u - _ ∧ Real.log u - _ ≤ B
    unfold B
    constructor <;> linarith only [lh,uh,logt,neg_le_abs (Real.log p),le_abs_self (Real.log 24),
      le_abs_self (Real.log (4*K)),abs_nonneg (Real.log p),abs_nonneg (Real.log 24),
      abs_nonneg (Real.log (4*K))]
  constructor
  · obtain ⟨m,hm⟩ := eventually_atTop.mp main
    exact ⟨B,m,bpos,fun N hN => (hm N hN).2⟩
  have ll : Tendsto (fun N => Real.log (Real.log N)/Real.log N) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have ln := Real.tendsto_log_atTop
  have bb := ln.const_div_atTop B
  have lm : Tendsto (fun N => 1/2 - Real.log (Real.log N)/Real.log N) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/2:ℝ))).sub ll
  have lt : Tendsto (fun N => Real.log (T N)/Real.log N) atTop (𝓝 (1/2:ℝ)) := by
    have box : ∀ᶠ N in atTop,
        |Real.log (T N)/Real.log N - (1/2 - Real.log (Real.log N)/Real.log N)| ≤ B/Real.log N := by
      filter_upwards [main,ln.eventually (eventually_gt_atTop 0)] with N h hp
      have eq : Real.log (T N)/Real.log N - (1/2 - Real.log (Real.log N)/Real.log N) =
          (Real.log (T N) - (1/2*Real.log N - Real.log (Real.log N))) / Real.log N := by
        field_simp
        <;> ring
      rw [eq,abs_div,abs_of_pos hp]
      exact div_le_div_of_nonneg_right h.2 hp.le
    have low := lm.sub bb
    have high := lm.add bb
    rw [sub_zero] at low
    rw [add_zero] at high
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
    · filter_upwards [box] with N h
      linarith [(abs_le.mp h).1]
    · filter_upwards [box] with N h
      linarith [(abs_le.mp h).2]
  have lp := ln.const_div_atTop (Real.log p)
  have endlim := (((lt.sub lp).pow 3).sub
    (((tendsto_const_nhds (x := (1/4:ℝ)) (f := atTop (α := ℝ))).sub lp).pow 3)).const_mul (1/(6*Real.pi))
  have val : 1/(6*Real.pi) * (((1:ℝ)/2 - 0)^3 - (1/4 - 0)^3) = 7/(384*Real.pi) := by ring
  rw [val] at endlim
  refine endlim.congr' ?_
  filter_upwards [main,eventually_gt_atTop (0:ℝ),ln.eventually (eventually_gt_atTop 0)] with N h hn hL
  change 1/(6*Real.pi) * ((Real.log (T N)/Real.log N - Real.log p/Real.log N)^3 -
    (1/4 - Real.log p/Real.log N)^3) = 1/(6*Real.pi) *
    ((Real.log (T N / p))^3 - (Real.log (a N / p))^3) / Real.log N ^ 3
  rw [Real.log_div h.1.ne' pp.ne', Real.log_div (by unfold a; positivity) pp.ne',
    show Real.log (a N) = 1/4*Real.log N by exact Real.log_rpow hn _]
  field_simp
  <;> ring
