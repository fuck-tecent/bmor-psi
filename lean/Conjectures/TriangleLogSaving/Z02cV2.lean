import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.RhSchoenfeldPsi
open Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section
open Filter MeasureTheory

private def aaRh : Prop := (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
  ∀ x : ℝ, (73.2:ℝ) ≤ x →
  |(∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n) - x| ≤ Real.sqrt x * Real.log x^2 / (8*Real.pi)
private def jE (k : ℕ) := ∑ n ∈ Icc 1 k, (vonMangoldt n - 1)
private def jP (x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n
private def jD (H x : ℝ) := jP (x+H)-jP x-H
private def jS (N H : ℝ) (v : ℝ → ℝ) (x : ℝ) := ∑ n ∈ Icc 1 ⌊2*N⌋₊,
    if x < (n:ℝ) ∧ (n:ℝ) ≤ x+H then (vonMangoldt n-1)*v n else 0
private def jI (N H : ℝ) := (range (⌊Real.logb 2 N⌋₊+1)).filter (fun r => 2*H ≤ N/(2:ℝ)^r)
private def jA (N : ℝ) (r : ℕ) := Set.Icc (N/(2:ℝ)^r) (2*(N/(2:ℝ)^r))
private lemma jEeq (k : ℕ) : jE k = (∑ n ∈ Icc 1 k, vonMangoldt n) - k := by
  simp [jE,sum_sub_distrib,Nat.card_Icc]
private lemma jLog {N : ℝ} (hn : 4 ≤ N) : 1 ≤ Real.log (2*N) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ 2*N by linarith)
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith
private lemma jEB (H : aaRh) (rh : RiemannHypothesis) {N X : ℝ} (hn : 4 ≤ N) (hx : 1 ≤ X)
    (hx' : X ≤ N) {k : ℕ} (hk : (k:ℝ) ≤ 5*X) :
    |jE k| ≤ 6000*Real.sqrt X*Real.log (2*N)^2 := by
  have hr : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs ht he
    have hz : ¬∃ n : ℕ, s = -2 * (n+1) := by
      rintro ⟨n,rfl⟩
      norm_num at hs
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact hs.ne (rh s he hz ht).symm
  have hs : 1 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hl := jLog hn
  rw [jEeq]
  by_cases h : (73.2:ℝ) ≤ k
  · have hh := H hr k h
    rw [Nat.floor_natCast] at hh
    have h1 : Real.sqrt k ≤ 3*Real.sqrt X := Real.sqrt_le_iff.mpr
      ⟨by positivity,by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ X)]⟩
    have h2 := Real.log_le_log (by linarith : (0:ℝ) < k) (show (k:ℝ) ≤ (2*N)^2 by nlinarith)
    rw [Real.log_pow,Nat.cast_ofNat] at h2
    refine hh.trans ((div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans ?_)
    have hh' := mul_le_mul h1 (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h2 2)
      (sq_nonneg _) (by positivity)
    linarith [mul_nonneg (Real.sqrt_nonneg X) (sq_nonneg (Real.log (2*N)))]
  have h1 : (∑ n ∈ Icc 1 k, vonMangoldt n) ≤ ∑ _ ∈ Icc 1 k, (74:ℝ) := by
    refine sum_le_sum fun n hn' => (vonMangoldt_le_log).trans ?_
    have h2 : (n:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hn').2
    have h3 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn').1
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<n by linarith)]
  simp [Nat.card_Icc] at h1
  have h2 : 0 ≤ ∑ n ∈ Icc 1 k, vonMangoldt n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have h3 := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hl (n:=2))
  rw [abs_le]
  constructor <;> linarith

private lemma jAbel {a b : ℕ} (hab : a ≤ b) (v : ℝ → ℝ) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hv : ∀ i : ℕ, |v i-v (i+1:ℕ)| ≤ D) (h : ∀ i : ℕ, i ≤ b → |jE i| ≤ C) :
    |(∑ i ∈ Ioc a b,(vonMangoldt i-1)*v i)-(jE b-jE a)*v b| ≤
      2*C*D*((b:ℝ)-a) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hi := ih (fun i hi => h i (by omega))
    have he : jE (b+1) = jE b + (vonMangoldt (b+1)-1) := by
      unfold jE;rw [sum_Icc_succ_top (by omega)]
    have hf : Ioc a (b+1) = insert (b+1) (Ioc a b) := by
      ext;simp only [mem_insert,mem_Ioc];omega
    rw [hf,sum_insert (by simp),he]
    have hh : |(jE b-jE a)*(v b-v (b+1:ℕ))| ≤ 2*C*D := by
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (by linarith [h b (by omega),h a (by omega)] : _ ≤ 2*C))
        (hv b) (abs_nonneg _) (by positivity)
    have hu := (abs_add_le _ _).trans (add_le_add hi hh)
    convert hu using 1
    · congr 1;ring
    · push_cast;ring

private lemma jSum {N H x : ℝ} (v : ℝ → ℝ) (hv : ∀ t, 2*N ≤ t → v t = 0)
    (hn : 4 ≤ N) (hx : -H ≤ x) :
    jS N H v x = ∑ n ∈ Ioc ⌊x⌋₊ ⌊x+H⌋₊,(vonMangoldt n-1)*v n := by
  unfold jS
  rw [← sum_filter]
  have he (n : ℕ) (hn' : 1 ≤ n) : x < (n:ℝ) ↔ ⌊x⌋₊ < n := by
    rcases le_or_gt 0 x with h|h
    · exact (Nat.floor_lt h).symm
    rw [Nat.floor_of_nonpos h.le]
    exact iff_of_true (h.trans_le (Nat.cast_nonneg n)) hn'
  apply sum_subset
  · intro n hy
    obtain ⟨hy,h1,h2⟩ := mem_filter.mp hy
    exact mem_Ioc.mpr ⟨(he n (mem_Icc.mp hy).1).mp h1,Nat.le_floor h2⟩
  intro n hy hnot
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hy
  have h3 : 1 ≤ n := by omega
  have hn' : 2*N ≤ (n:ℝ) := by
    by_contra! h
    exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,Nat.le_floor h.le⟩,
      (he n h3).mpr h1,(Nat.le_floor_iff (by linarith : 0 ≤ x+H)).mp h2⟩)
  rw [hv _ hn',mul_zero]

private lemma jLip {v : ℝ → ℝ} {N : ℝ} (hv : ContDiff ℝ 1 v)
    (hd : ∀ x, 0 ≤ v x ∧ v x ≤ 1 ∧ |deriv v x| ≤ 2/N) (i : ℕ) :
    |v i-v (i+1:ℕ)| ≤ 2/N := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f:=v)
    (fun x _ => hv.differentiable (by norm_num) x) (fun x _ => show ‖deriv v x‖ ≤ 2/N by
      rw [Real.norm_eq_abs];exact (hd x).2.2)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ ((i+1:ℕ):ℝ)) (Set.mem_univ (i:ℝ))
  simpa [Real.norm_eq_abs] using h

private def jR (N H : ℝ) := 48000*Real.sqrt N*Real.log (2*N)^2*H/N
private def jB (N H : ℝ) := 4+2*jR N H^2
private def jC (N H : ℝ) := 300000000*H*Real.log (2*N)^4
private lemma jEst (Z : aaRh) (rh : RiemannHypothesis) {N H x : ℝ} {v : ℝ → ℝ}
    (hn : 4 ≤ N) (hh : 1 ≤ H) (hh' : H ≤ N)
    (hv : ContDiff ℝ 1 v) (hd : ∀ x, 0 ≤ v x ∧ v x ≤ 1 ∧ |deriv v x| ≤ 2/N)
    (hz : ∀ x, 2*N ≤ x → v x = 0) (hx : -H ≤ x) (hx' : x ≤ 2*N) :
    jS N H v x ^ 2 ≤ 2*(jE ⌊x+H⌋₊-jE ⌊x⌋₊)^2+2*jR N H^2 := by
  let a := ⌊x⌋₊
  let b := ⌊x+H⌋₊
  have hab : a ≤ b := Nat.floor_mono (by linarith : x ≤ x+H)
  have hb : (b:ℝ) ≤ x+H := Nat.floor_le (by linarith)
  have ha : x < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hn0 : 0 < N := by linarith
  have hh0 : 0 < H := by linarith
  have he := jAbel hab v (by positivity : 0 ≤ 6000*Real.sqrt N*Real.log (2*N)^2)
    (by positivity : 0 ≤ 2/N) (jLip hv hd) (fun i hi => jEB Z rh hn (by linarith : 1 ≤ N)
      le_rfl ((Nat.cast_le.mpr hi).trans (by linarith)))
  rw [← jSum v hz hn hx] at he
  have hR : |jS N H v x-(jE b-jE a)*v b| ≤ jR N H := by
    apply he.trans
    have ht := mul_le_mul_of_nonneg_left (show (b:ℝ)-a ≤ 2*H by linarith)
      (by positivity : 0 ≤ 2*(6000*Real.sqrt N*Real.log (2*N)^2)*(2/N))
    exact ht.trans_eq (by unfold jR;ring)
  have h0 : |jS N H v x| ≤ |jE b-jE a|+jR N H := by
    have ht := abs_sub_le (jS N H v x) ((jE b-jE a)*v b) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (hd b).1] at ht
    linarith [mul_le_of_le_one_right (abs_nonneg (jE b-jE a)) (hd b).2.1]
  have hh2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  rw [sq_abs] at hh2
  change _ ≤ 2*(jE b-jE a)^2+_
  nlinarith only [hh2,sq_abs (jE b-jE a),sq_nonneg (|jE b-jE a|-jR N H)]

private lemma jLow (Z : aaRh) (rh : RiemannHypothesis) {N H x : ℝ}
    (hn : 4 ≤ N) (hh : 1 ≤ H) (hh' : H ≤ N) (hx : -H ≤ x) (hx' : x ≤ 4*H) :
    2*(jE ⌊x+H⌋₊-jE ⌊x⌋₊)^2 ≤ jC N H := by
  have hb : (⌊x+H⌋₊:ℝ) ≤ 5*H := (Nat.floor_le (by linarith)).trans (by linarith)
  have ha := (Nat.cast_le.mpr (Nat.floor_mono (by linarith : x ≤ x+H))).trans hb
  have h := (abs_sub _ _).trans (add_le_add (jEB Z rh hn hh hh' hb) (jEB Z rh hn hh hh' ha))
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  have he : (6000*Real.sqrt H*Real.log (2*N)^2 + 6000*Real.sqrt H*Real.log (2*N)^2)^2 =
      144000000*H*Real.log (2*N)^4 := by
    calc
      _ = 144000000*(Real.sqrt H)^2*Real.log (2*N)^4 := by ring
      _ = _ := by rw [Real.sq_sqrt (by linarith : 0 ≤ H)]
  unfold jC
  linarith [mul_nonneg (by linarith : 0 ≤ H) (by positivity : 0 ≤ Real.log (2*N)^4)]

private lemma jHigh {H x : ℝ} (hh : 1 ≤ H) (hx : 0 ≤ x) :
    2*(jE ⌊x+H⌋₊-jE ⌊x⌋₊)^2 ≤ 4*jD H x^2+4 := by
  have h : |(jE ⌊x+H⌋₊-jE ⌊x⌋₊)-jD H x| ≤ 1 := by
    rw [jEeq,jEeq,jD,jP,jP,abs_le]
    constructor <;> linarith [Nat.floor_le hx,Nat.floor_le (by linarith : 0 ≤ x+H),
      Nat.lt_floor_add_one x,Nat.lt_floor_add_one (x+H)]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  nlinarith only [h2,sq_nonneg ((jE ⌊x+H⌋₊-jE ⌊x⌋₊)-2*jD H x)]

private lemma jCover {N H x : ℝ} (hn : 4 ≤ N) (hh : 1 ≤ H) (hx : 4*H ≤ x) (hx' : x ≤ 2*N) :
    ∃ r ∈ jI N H, x ∈ jA N r := by
  have hp : 0 < x := by linarith
  obtain ⟨r,hr,hr'⟩ := exists_nat_pow_near
    ((one_le_div hp).mpr hx') (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hp] at hr
  rw [div_lt_iff₀ hp,pow_succ] at hr'
  have he : N/(2:ℝ)^r ≤ x := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he' : x ≤ 2*(N/(2:ℝ)^r) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  have hN : (2:ℝ)^r ≤ N := by
    nlinarith only [hr,mul_le_mul_of_nonneg_left (by linarith : 2 ≤ x) (by positivity : 0 ≤ (2:ℝ)^r)]
  have hl : (r:ℝ) ≤ Real.logb 2 N :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr (by rw [Real.rpow_natCast];exact hN)
  exact ⟨r,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hl)),by linarith⟩,he,he'⟩

private def jM (N H : ℝ) (r : ℕ) (x : ℝ) := (jA N r).indicator (fun u => jD H u ^ 2) x
private lemma jMnon (N H : ℝ) (r : ℕ) (x : ℝ) : 0 ≤ jM N H r x :=
  Set.indicator_nonneg (fun u _ => sq_nonneg _) _
private lemma jMge {N H x : ℝ} (hn : 4 ≤ N) (hh : 1 ≤ H) (hx : 4*H ≤ x) (hx' : x ≤ 2*N) :
    jD H x ^ 2 ≤ ∑ r ∈ jI N H, jM N H r x := by
  obtain ⟨r,hr,he⟩ := jCover hn hh hx hx'
  have h := single_le_sum (f:=fun r => jM N H r x) (fun i _ => jMnon N H i x) hr
  simpa only [jM,Set.indicator_of_mem he] using h

private lemma jMeas (H : ℝ) : Measurable (jD H) := by
  have hp : Measurable jP := by
    have hm : Measurable (fun k : ℕ => ∑ n ∈ Icc 1 k, ArithmeticFunction.vonMangoldt n) :=
      measurable_of_countable _
    exact hm.comp measurable_id.nat_floor
  exact ((hp.comp (measurable_id.add_const H)).sub hp).sub_const H

private lemma jMS (N H : ℝ) (v : ℝ → ℝ) : Measurable (jS N H v) := by
  unfold jS
  apply Finset.measurable_fun_sum
  intro n _
  exact Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
    (measurableSet_le measurable_const (measurable_id.add_const H))) measurable_const measurable_const

private lemma jMint (N H : ℝ) (r : ℕ) : Integrable (jM N H r) := by
  let B := 2*(N/(2:ℝ)^r)
  let D := jP (B+H)+jP B+|H|
  have hb (x y : ℝ) (h : x ≤ y) : 0 ≤ jP x ∧ jP x ≤ jP y := by
    exact ⟨sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg,
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.floor_mono h))
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)⟩
  have hi : IntegrableOn (fun _ : ℝ => D^2) (jA N r) := by
    unfold jA
    exact integrableOn_const measure_Icc_lt_top.ne
  have hf : IntegrableOn (fun x => jD H x ^ 2) (jA N r) := by
    refine hi.mono_nonneg ((jMeas H).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet (jA N r) from measurableSet_Icc)] with x hx
    have hx' : x ≤ B := hx.2
    have h1 := hb x B hx'
    have h2 := hb (x+H) (B+H) (by linarith)
    have h3 : |jD H x| ≤ D := by
      unfold jD D
      rw [abs_le]
      constructor <;> linarith [le_abs_self H,neg_le_abs H]
    simpa using pow_le_pow_left₀ (abs_nonneg _) h3 2
  exact hf.integrable_indicator measurableSet_Icc

private def jRect (a b c : ℝ) := (Set.Icc a b).indicator (fun _ => c)
private lemma jRectInt (a b c : ℝ) : Integrable (jRect a b c) :=
  (show IntegrableOn (fun _ => c) (Set.Icc a b) volume from integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
private lemma jRectEq {a b : ℝ} (h : a ≤ b) (c : ℝ) :
    (∫ x : ℝ, jRect a b c x) = (b-a)*c := by
  rw [jRect,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr h),smul_eq_mul]
private def jG (N H x : ℝ) := jRect (-H) (2*N) (jB N H) x + jRect (-H) (4*H) (jC N H) x +
    4*(∑ r ∈ jI N H, jM N H r x)
private lemma jDom (Z : aaRh) (rh : RiemannHypothesis) {N H : ℝ} {v : ℝ → ℝ}
    (hn : 4 ≤ N) (hh : 1 ≤ H) (hh' : H ≤ N)
    (hv : ContDiff ℝ 1 v) (hd : ∀ x, 0 ≤ v x ∧ v x ≤ 1 ∧ |deriv v x| ≤ 2/N)
    (hz : ∀ x, 2*N ≤ x → v x = 0) (x : ℝ) : jS N H v x^2 ≤ jG N H x := by
  have h0 : 0 < H := by linarith
  have hb : 0 ≤ jB N H := by unfold jB;positivity
  have hc : 0 ≤ jC N H := by unfold jC;positivity
  have h1 : 0 ≤ jRect (-H) (2*N) (jB N H) x := Set.indicator_nonneg (fun _ _ => hb) _
  have h2 : 0 ≤ jRect (-H) (4*H) (jC N H) x := Set.indicator_nonneg (fun _ _ => hc) _
  have h3 : 0 ≤ ∑ r ∈ jI N H, jM N H r x := sum_nonneg fun r _ => jMnon _ _ _ _
  unfold jG
  by_cases hx : x ∈ Set.Icc (-H) (2*N)
  · have he := jEst Z rh hn hh hh' hv hd hz hx.1 hx.2
    rw [show jRect (-H) (2*N) (jB N H) x = jB N H from Set.indicator_of_mem hx _,jB]
    rcases le_or_gt x (4*H) with h|h
    · rw [show jRect (-H) (4*H) (jC N H) x = jC N H from
        Set.indicator_of_mem (show x ∈ Set.Icc (-H) (4*H) from ⟨hx.1,h⟩) _]
      linarith [jLow Z rh hn hh hh' hx.1 h]
    linarith [jHigh hh (by linarith : 0 ≤ x),jMge hn hh h.le hx.2]
  have he : jS N H v x = 0 := by
    apply sum_eq_zero
    intro n hn'
    rw [if_neg]
    rintro ⟨hy,hy'⟩
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn').1
    have hn2 := (Nat.le_floor_iff (by linarith : 0 ≤ 2*N)).mp (mem_Icc.mp hn').2
    exact hx ⟨by linarith,by linarith⟩
  rw [he];linarith

private lemma jCost {N H : ℝ} (hn : 4 ≤ N) (hh : 1 ≤ H) (hh' : H ≤ N) :
    (2*N- -H)*jB N H+(4*H- -H)*jC N H ≤
      20000000000*(N+H^2*Real.log (2*N)^4) := by
  have hn0 : 0 < N := by linarith
  have he : N*jR N H^2 = 2304000000*H^2*Real.log (2*N)^4 := by
    unfold jR
    field_simp
    rw [Real.sq_sqrt hn0.le];ring
  have h1 := mul_le_mul_of_nonneg_right hh' (sq_nonneg (jR N H))
  unfold jB jC
  linarith [show 0 ≤ H^2*Real.log (2*N)^4 by positivity]


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Z02cV2 : (RiemannHypothesis →
let ψ : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
let J : ℝ → ℝ → ℝ := fun X H =>
  ∫ x in Set.Icc X (2*X), (ψ (x+H)-ψ x-H)^2
∃ C : ℝ, 0 < C ∧ ∀ (N H : ℝ) (v : ℝ → ℝ), 4 ≤ N → 1 ≤ H → H ≤ N →
 ContDiff ℝ 1 v → (∀ x : ℝ, 0 ≤ v x ∧ v x ≤ 1 ∧ |deriv v x| ≤ 2/N) →
 (∀ x ∈ Set.Icc 0 N, v x = 1) → (∀ x : ℝ, 2*N ≤ x → v x = 0) →
 let S : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊2*N⌋₊,
  if x < (n:ℝ) ∧ (n:ℝ) ≤ x+H then ((ArithmeticFunction.vonMangoldt n:ℝ)-1)*v n else 0
 let X : ℕ → ℝ := fun r => N/(2:ℝ)^r
 MeasureTheory.Integrable (fun x => S x^2) ∧
 (∫ x : ℝ, S x^2) ≤ C*(N+H^2*Real.log (2*N)^4+
  ∑ r ∈ (Finset.range (⌊Real.logb 2 N⌋₊+1)).filter (fun r => 2*H ≤ X r), J (X r) H)) := by
  intro rh
  have Z : aaRh := Conjectures.Goldbach.RhSchoenfeldPsi
  refine ⟨20000000000,by norm_num,?_⟩
  intro N H v hn hh hh' hv hd _ hz
  have hsum : Integrable (fun x => ∑ r ∈ jI N H, jM N H r x) :=
    integrable_finsetSum _ (fun r _ => jMint N H r)
  have hg : Integrable (jG N H) :=
    ((jRectInt (-H) (2*N) (jB N H)).add (jRectInt (-H) (4*H) (jC N H))).add
      (hsum.const_mul 4)
  have he := jDom Z rh hn hh hh' hv hd hz
  have hs : Integrable (fun x => jS N H v x^2) :=
    hg.mono_nonneg ((jMS N H v).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall he)
  refine ⟨hs,(integral_mono hs hg he).trans ?_⟩
  have hj (r : ℕ) : (∫ x : ℝ, jM N H r x) = ∫ x in jA N r, jD H x^2 :=
    integral_indicator measurableSet_Icc
  have h0 : 0 ≤ ∑ r ∈ jI N H, ∫ x in jA N r, jD H x^2 :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  unfold jG
  have hi : Integrable (fun x => jRect (-H) (2*N) (jB N H) x + jRect (-H) (4*H) (jC N H) x) :=
    (jRectInt _ _ _).add (jRectInt _ _ _)
  rw [integral_add hi (hsum.const_mul 4),
    integral_add (jRectInt _ _ _) (jRectInt _ _ _),integral_const_mul,
    integral_finsetSum _ (fun r _ => jMint N H r),jRectEq (by linarith : -H ≤ 2*N),
    jRectEq (by linarith : -H ≤ 4*H)]
  simp only [hj]
  change _ ≤ 20000000000*(N+H^2*Real.log (2*N)^4+
    ∑ r ∈ jI N H, ∫ x in jA N r, jD H x^2)
  linarith [jCost hn hh hh']
