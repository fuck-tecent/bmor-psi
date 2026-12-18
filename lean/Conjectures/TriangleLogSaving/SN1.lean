import Conjectures.Goldbach.ZetaZeroCountExplicit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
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
open Finset ArithmeticFunction
noncomputable section
open Filter MeasureTheory

private def znM (y : ℝ) := analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
private def znMain (T : ℝ) :=
  T/(2*Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1))+7/8
private def znD (y : ℝ) := Real.log (y/(2*Real.pi))/(2*Real.pi)
private def znZ : Prop := ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) - znMain T| ≤
        0.2 * Real.log T + 5
private def znJ (Γ : Finset ℝ) (a b : ℝ) := Γ.filter (fun y => a < y ∧ y ≤ b)
private def znCnt (Γ : Finset ℝ) (a b : ℝ) := ∑ y ∈ znJ Γ a b, (znM y:ℝ)


set_option maxHeartbeats 900000 in
private lemma znDisc (Z : znZ) (rh : RiemannHypothesis) {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (Γ : Finset ℝ) (hΓ : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    |znCnt Γ a b - (znMain b - znMain a)| ≤ 0.2*Real.log a+0.2*Real.log b+10 := by
  obtain ⟨S,hS,h1⟩ := Z a ha
  obtain ⟨T,hT,h2⟩ := Z b (ha.trans hab)
  let L (y : ℝ) := (1/2:ℂ)+(y:ℂ)*Complex.I
  have hi (y : ℝ) : (L y).im = y := by simp [L]
  have hr (y : ℝ) : (L y).re = 1/2 := by norm_num [L]
  have hsub : S ⊆ T := by
    intro z hz
    obtain ⟨h,h',hx,hy,he⟩ := (hS z).mp hz
    exact (hT z).mpr ⟨h,h',hx,hy.trans hab,he⟩
  have himg : (znJ Γ a b).image L ⊆ T \ S := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hg,hy1,hy2⟩ := mem_filter.mp hy
    have he : riemannZeta (L y) = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero ((hΓ y hy1 hy2).mp hg).ne'
    apply Finset.mem_sdiff.mpr
    rw [hT,hS,hr,hi]
    exact ⟨⟨by norm_num,by norm_num,by linarith,hy2,he⟩,fun h => hy1.not_ge h.2.2.2.1⟩
  let f (z : ℂ) := analyticOrderNatAt riemannZeta z
  have he : (∑ z ∈ (znJ Γ a b).image L, f z) = ∑ z ∈ T \ S, f z := by
    apply sum_subset himg
    intro z hz hn
    by_contra h0
    obtain ⟨hzt,hzs⟩ := mem_sdiff.mp hz
    obtain ⟨hu,hv,hw,hx,hz0⟩ := (hT z).mp hzt
    have hl : a < z.im := lt_of_not_ge fun h =>
      hzs ((hS z).mpr ⟨hu,hv,hw,h,hz0⟩)
    have htr : ¬ ∃ n : ℕ, z = -2*(n+1) := by
      rintro ⟨n,rfl⟩
      simp at hw
    have hn1 : z ≠ 1 := by intro h;subst z;simp at hw
    have hline : L z.im = z := Complex.ext ((hr _).trans (rh z hz0 htr hn1).symm) (hi _)
    have hm : 0 < znM z.im := by
      change 0 < f (L z.im)
      rw [hline];exact Nat.pos_of_ne_zero h0
    exact hn (mem_image.mpr ⟨z.im,mem_filter.mpr ⟨(hΓ _ hl hx).mpr hm,hl,hx⟩,hline⟩)
  rw [sum_image (show Set.InjOn L (znJ Γ a b) from fun x _ y _ h =>
    (hi x).symm.trans ((congrArg Complex.im h).trans (hi y)))] at he
  have hh := sum_sdiff (f:=f) hsub
  rw [← he] at hh
  have heq : (∑ z ∈ T, (f z:ℝ)) = znCnt Γ a b + ∑ z ∈ S, (f z:ℝ) := by
    unfold znCnt znM
    have ht := congrArg (fun n : ℕ => (n:ℝ)) hh.symm
    push_cast at ht
    exact ht
  push_cast at h1 h2
  unfold f at heq
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private lemma znDer {x : ℝ} (hx : 0 < x) : HasDerivAt znMain (znD x) x := by
  have h1 := (hasDerivAt_id' x).div_const (2*Real.pi)
  have h2 := ((hasDerivAt_id' x).div_const (2*Real.pi*Real.exp 1)).log (by positivity)
  have h := (h1.mul h2).add_const (7/8:ℝ)
  convert h using 1
  · rfl
  unfold znD
  rw [← div_div x (2*Real.pi) (Real.exp 1),Real.log_div (by positivity) (Real.exp_ne_zero _),
    Real.log_exp]
  field_simp;ring
private lemma znDC {a b : ℝ} (ha : 0 < a) : ContinuousOn znD (Set.Icc a b) := by
  unfold znD
  exact (continuousOn_id.div_const _ |>.log (fun x hx => by
    have := ha.trans_le hx.1
    change x/(2*Real.pi) ≠ 0
    positivity)).div_const _


private def onX {W : ℕ} (b : Fin W → ℝ) (x : Fin W → Bool) :=
  ∑ i, if x i then b i else -b i
private lemma onMGF {W : ℕ} (b : Fin W → ℝ) (t : ℝ) :
    (∑ x : Fin W → Bool, Real.exp (t*onX b x)) ≤
      ((univ : Finset (Fin W → Bool)).card:ℝ) * Real.exp (t^2*(∑ i, b i^2)/2) := by
  let f (i : Fin W) (u : Bool) := Real.exp (t*(if u then b i else -b i))
  have he (x : Fin W → Bool) : Real.exp (t*onX b x) = ∏ i, f i (x i) := by
    rw [onX,mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  have hi (i : Fin W) : (∑ u, f i u) ≤ 2*Real.exp ((t*b i)^2/2) := by
    simp [f,Fintype.sum_bool,mul_neg]
    have h := Real.cosh_le_exp_half_sq (t*b i)
    rw [Real.cosh_eq] at h
    linarith
  refine (Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun u _ => (Real.exp_pos _).le)
    (fun i _ => hi i)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,← Real.exp_sum]
  simp only [mul_pow,← sum_div,← mul_sum,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

private lemma onChernoff {W : ℕ} (b : Fin W → ℝ) {u t : ℝ} (ht : 0 ≤ t) :
    (((univ : Finset (Fin W → Bool)).filter (fun x => u < |onX b x|)).card:ℝ) ≤
      2*((univ : Finset (Fin W → Bool)).card:ℝ) * Real.exp (t^2*(∑ i, b i^2)/2-t*u) := by
  let S := (univ : Finset (Fin W → Bool)).filter (fun x => u < |onX b x|)
  let g (x : Fin W → Bool) := Real.exp (t*onX b x)+Real.exp ((-t)*onX b x)
  have hp (x : Fin W → Bool) (hx : x ∈ S) : Real.exp (t*u) ≤ g x := by
    have hu := (mem_filter.mp hx).2
    unfold g
    rcases le_total 0 (onX b x) with h|h
    · rw [abs_of_nonneg h] at hu
      exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.le ht))
        (Real.exp_pos _).le
    · rw [abs_of_nonpos h] at hu
      rw [neg_mul,← mul_neg]
      exact le_add_of_nonneg_of_le (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.le ht))
  have h1 := (sum_le_sum hp).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ S) (fun i _ _ => show 0 ≤ g i by unfold g;positivity))
  unfold g at h1
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at h1
  have h2 := h1.trans (add_le_add (onMGF b t) (onMGF b (-t)))
  rw [neg_sq] at h2
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  exact h2.trans_eq (by ring)

private lemma onTail {W : ℕ} (b : Fin W → ℝ) {u E : ℝ} (hu : 0 < u) (he : 0 < E)
    (hv : 8*E*(∑ i, b i^2) ≤ u^2) :
    (((univ : Finset (Fin W → Bool)).filter (fun x => u < |onX b x|)).card:ℝ) ≤
      2*((univ : Finset (Fin W → Bool)).card:ℝ) * Real.exp (-3*E) := by
  refine (onChernoff b (u:=u) (show 0 ≤ 4*E/u by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [div_mul_cancel₀ _ hu.ne']
  have h : (4*E/u)^2*(∑ i, b i^2)/2 ≤ E := by
    field_simp
    <;> nlinarith [mul_le_mul_of_nonneg_left hv he.le]
  linarith
private lemma onUnion {W N : ℕ} (D : Finset ℕ) (hd : D ⊆ range N) (b : ℕ → Fin W → ℝ)
    (u : ℕ → ℝ) (E : ℝ) (he : 0 < E) (hn : 2*(N:ℝ) ≤ Real.exp (2*E))
    (h : ∀ r ∈ D, 0 < u r ∧ 8*E*(∑ i, b r i^2) ≤ u r^2) :
    let Ω := (univ : Finset (Fin W → Bool))
    (((Ω.filter (fun x => 0 < (D.filter (fun r => u r < |onX (b r) x|)).card)).card):ℝ) ≤
      (Ω.card:ℝ)*Real.exp (-E) := by
  intro Ω
  let S (r : ℕ) := Ω.filter (fun x => u r < |onX (b r) x|)
  have hsub : Ω.filter (fun x => 0 < (D.filter (fun r => u r < |onX (b r) x|)).card)
      ⊆ D.biUnion S := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨r,hr⟩ := card_pos.mp hx'
    obtain ⟨hr,hh⟩ := mem_filter.mp hr
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hx,hh⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun r hr => onTail (b r) (h r hr).1 he (h r hr).2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hcard : (D.card:ℝ) ≤ N := by exact_mod_cast (card_le_card hd).trans_eq (card_range N)
  have hs := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hcard
    (by norm_num : (0:ℝ) ≤ 2)).trans hn) (by positivity : 0 ≤ (Ω.card:ℝ)*Real.exp (-3*E))
  rw [mul_left_comm (Real.exp (2*E)),← Real.exp_add,show 2*E+-3*E = -E by ring] at hs
  exact le_trans (by unfold Ω;apply le_of_eq;ring) hs


private def onD (T : ℝ) := Real.log T/(2*Real.pi)
private lemma onDnear {T x : ℝ} (ht : 10 ≤ T) (hx : x ∈ Set.Icc T (2*T)) :
    |znD x-onD T| ≤ 4 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have ht0 : 0 < T := by linarith
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have h1 := Real.log_le_log ht0 hx.1
  have h2 := Real.log_le_log hx0 hx.2
  rw [Real.log_mul (by norm_num) ht0.ne'] at h2
  have h3 := Real.log_nonneg hp
  have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have h5 : Real.log (2*Real.pi) ≤ 3 := by
    have h := Real.log_le_log (by positivity : 0 < 2*Real.pi)
      (show 2*Real.pi ≤ 2^3 by linarith [Real.pi_le_four])
    rw [Real.log_pow] at h
    norm_num at h;linarith
  rw [znD,onD,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),
    Real.log_div hx0.ne' (by positivity)]
  exact (div_le_self (abs_nonneg _) hp).trans (abs_le.mpr ⟨by linarith,by linarith⟩)

private lemma onMain {T a b : ℝ} (ht : 10 ≤ T) (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ 2*T) :
    |znMain b-znMain a - onD T*(b-a)| ≤ 4*(b-a) := by
  have h1 : ContinuousOn znD (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab];exact znDC (by linarith)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (f:=znMain)
    (fun x hx => znDer (by rw [Set.uIcc_of_le hab] at hx;linarith [hx.1]))
    h1.intervalIntegrable
  have hc : (∫ _x in a..b, onD T) = onD T*(b-a) := by
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  rw [← he,← hc,← intervalIntegral.integral_sub h1.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (C:=4)
    (fun x hx => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact onDnear ht ⟨ha.trans hx.1,hx.2.trans hb⟩
  · rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab)]
private lemma onDisc (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {T a b : ℝ} (ht : 10 ≤ T) (hlog : 1 ≤ Real.log T) (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ 2*T)
    (hg : ∀ y : ℝ, T < y → y ≤ 2*T → (y ∈ Γ ↔ 0 < znM y)) :
    |znCnt Γ a b-onD T*(b-a)| ≤ 12*Real.log T+4*(b-a) := by
  have h := znDisc Z rh (by linarith : 3 ≤ a) hab Γ
    (fun y h1 h2 => hg y (ha.trans_lt h1) (h2.trans hb))
  have hh := Real.log_le_log (by linarith : 0 < b) hb
  rw [Real.log_mul (by norm_num) (by linarith : T ≠ 0)] at hh
  refine (abs_sub_le _ (znMain b-znMain a) _).trans
    (add_le_add (h.trans ?_) (onMain ht ha hab hb))
  linarith [Real.log_le_log (by linarith : 0 < a) hab,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]


private def onC (T x : ℝ) := min (2*T) (max T x)
private def onR (T x : ℝ) := Real.sqrt (onC T x/T)
private def onP (T x y : ℝ) := (onC T y-onC T x)/T
private def onF (T x : ℝ) := 2*(onR T x)^3/3
private def onB (T x : ℝ) := (if x < T then (0:ℝ) else 1) + (if x < 2*T then (0:ℝ) else 1)
private lemma onCM (T : ℝ) {x y : ℝ} (h : x ≤ y) : onC T x ≤ onC T y :=
  min_le_min le_rfl (max_le_max le_rfl h)
private lemma onCB {T : ℝ} (ht : 0 < T) (x : ℝ) : T ≤ onC T x ∧ onC T x ≤ 2*T :=
  ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
private lemma onRB {T : ℝ} (ht : 0 < T) (x : ℝ) :
    1 ≤ onR T x ∧ onR T x ≤ 2 ∧ (onR T x)^2 = onC T x/T := by
  have h1 : 1 ≤ onC T x/T := (le_div_iff₀ ht).mpr (by simpa using (onCB ht x).1)
  have h2 : onC T x/T ≤ 2 := (div_le_iff₀ ht).mpr (onCB ht x).2
  unfold onR
  exact ⟨Real.one_le_sqrt.mpr h1,Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩,
    Real.sq_sqrt (by linarith)⟩
private lemma onBB {T x y : ℝ} (hxy : x ≤ y) :
    0 ≤ onB T y-onB T x ∧
    (x < T → T ≤ y → 1 ≤ onB T y-onB T x) ∧
    (x < 2*T → 2*T ≤ y → 1 ≤ onB T y-onB T x) := by
  unfold onB
  refine ⟨?_,?_,?_⟩ <;> intros <;> split_ifs <;> linarith
private lemma onStep {T L x y B : ℝ} (ht : 0 < T) (hl : 0 < L) (hx : 0 < x) (hxy : x ≤ y)
    (hb : 2*T ≤ B) (hy : y = min B (x+L*Real.sqrt x)) :
    let h := L/Real.sqrt T
    0 ≤ onP T x y ∧ onP T x y ≤ 2*h ∧
    (onP T x y = 0 ∨ onP T x y = h*onR T x ∨ 1 ≤ onB T y-onB T x) := by
  intro h
  have hh : 0 < h := by unfold h;positivity
  have hp : 0 ≤ onP T x y := div_nonneg (sub_nonneg.mpr (onCM _ hxy)) ht.le
  refine ⟨hp,?_⟩
  by_cases he : onP T x y = 0
  · exact ⟨he.le.trans (by positivity),Or.inl he⟩
  have hxt : x < 2*T := by
    by_contra! hh'
    exact he (by simp [onP,onC,min_eq_left (hh'.trans (le_max_right T x)),
      min_eq_left ((hh'.trans hxy).trans (le_max_right T y))])
  have hyt : T ≤ y := by
    by_contra! hh'
    exact he (by simp [onP,onC,max_eq_left (hxy.trans hh'.le),max_eq_left hh'.le])
  have hs : onC T y-onC T x ≤ L*Real.sqrt x := by
    have h1 : onC T y ≤ y := by unfold onC;rw [max_eq_right hyt];exact min_le_right _ _
    have h2 : x ≤ onC T x := le_min hxt.le (le_max_right _ _)
    have h3 := hy.le.trans (min_le_right _ _)
    linarith
  have hs' : Real.sqrt x ≤ 2*Real.sqrt T := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt ht.le]
    exact ⟨by positivity,by linarith⟩
  have hq : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have heq : h*Real.sqrt T = L := div_mul_cancel₀ _ hq
  constructor
  · rw [onP,div_le_iff₀ ht]
    refine (hs.trans (mul_le_mul_of_nonneg_left hs' hl.le)).trans_eq ?_
    calc
      _ = 2*h*(Real.sqrt T)^2 := by nth_rw 1 [← heq];ring
      _ = _ := by rw [Real.sq_sqrt ht.le]
  right
  by_cases hx' : x < T
  · exact Or.inr ((onBB hxy).2.1 hx' hyt)
  by_cases hy' : 2*T ≤ y
  · exact Or.inr ((onBB hxy).2.2 hxt hy')
  left
  have hfull : y = x+L*Real.sqrt x := by
    have hm : x+L*Real.sqrt x ≤ B := by
      by_contra! h1
      rw [min_eq_left h1.le] at hy
      exact hy' (hb.trans hy.ge)
    exact hy.trans (min_eq_right hm)
  rw [onP,onR,onC,onC,max_eq_right hyt,max_eq_right (le_of_not_gt hx'),
    min_eq_right (lt_of_not_ge hy').le,min_eq_right hxt.le,hfull,add_sub_cancel_left,
    Real.sqrt_div hx.le]
  unfold h
  rw [div_mul_div_comm,← sq,Real.sq_sqrt ht.le]

private lemma onShape {u v p h c : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 2)
    (he : p = v^2-u^2) (hh : 0 < h) (hp : 0 ≤ p) (hp' : p ≤ 2*h)
    (hc : 0 ≤ c) (ho : p = 0 ∨ p = h*u ∨ 1 ≤ c) :
    |p^2/h-(2*v^3/3-2*u^3/3)| ≤ 2*h*p+4*h*c := by
  have h1 : p*u ≤ 2*v^3/3-2*u^3/3 := by
    rw [he]
    nlinarith only [mul_nonneg (sq_nonneg (v-u)) (show 0 ≤ 2*v+u by linarith)]
  have h2 : 2*v^3/3-2*u^3/3 ≤ p*v := by
    rw [he]
    nlinarith only [mul_nonneg (sq_nonneg (v-u)) (show 0 ≤ v+2*u by linarith)]
  have h3 : v-u ≤ p := by nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v+u-1 by linarith)]
  have h4 : 0 ≤ 4*h*c := by positivity
  rcases ho with ho|ho|ho
  · clear he
    subst p
    simp only [zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,zero_mul] at *
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have heq : p^2/h = p*u := by rw [sq,div_eq_iff hh.ne'];nth_rw 2 [ho];ring
    rw [heq]
    exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left (h3.trans hp') hp],by nlinarith⟩
  have h5 : p^2/h ≤ 2*p := (div_le_iff₀ hh).mpr (by nlinarith)
  have h6 : 0 ≤ p^2/h := by positivity
  exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left hv hp],
    by nlinarith [mul_nonneg hp (show 0 ≤ u by linarith)]⟩

private lemma onSqErr {p q h δ : ℝ} (hh : 0 < h) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : |q-p| ≤ δ*h) : |q^2/h-p^2/h| ≤ δ*(q+p) := by
  rw [← sub_div,show q^2-p^2 = (q-p)*(q+p) by ring,abs_div,abs_mul,abs_of_pos hh,
    abs_of_nonneg (add_nonneg hq hp),div_le_iff₀ hh]
  exact (mul_le_mul_of_nonneg_right he (add_nonneg hq hp)).trans_eq (by ring)

private def onK := 2*((2:ℝ)^(3/2:ℝ)-1)/3
private lemma onKval : onK = 2*(Real.sqrt 2)^3/3 - 2/3 := by
  rw [onK,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num
  <;> ring_nf
private lemma onKB : 0 ≤ onK ∧ onK ≤ 2 := by
  rw [onKval]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  rw [pow_succ,hs]
  constructor <;> nlinarith [Real.sqrt_nonneg 2]
private lemma onNorm {q M δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (h1 : |q-1| ≤ δ) (h2 : |M-onK| ≤ 13*δ) :
    |M/q^2-onK| ≤ 80*δ := by
  obtain ⟨hl,hu⟩ := abs_le.mp h1
  have hq : 1/2 ≤ q := by linarith
  have hq' : 0 < q := by linarith
  have he : |q^2-1| ≤ 3*δ := by
    rw [show q^2-1 = (q-1)*(q+1) by ring,abs_mul,abs_of_pos (by linarith : 0 < q+1)]
    exact (mul_le_mul h1 (by linarith : q+1 ≤ 3) (by linarith) hd.le).trans_eq (by ring)
  rw [div_sub' (by positivity : q^2 ≠ 0),abs_div,abs_of_pos (by positivity : 0 < q^2),div_le_iff₀ (by positivity)]
  refine (abs_sub_le _ onK _).trans ?_
  have hk := onKB
  have hb : |onK-q^2*onK| ≤ 3*δ*2 := by
    rw [abs_sub_comm,← sub_one_mul,abs_mul,abs_of_nonneg hk.1]
    exact mul_le_mul he hk.2 hk.1 (by positivity)
  nlinarith only [h2,hb,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) hq 2) hd.le,hd]

private lemma onRiemann {T L B δ : ℝ} (ht : 0 < T) (hl : 0 < L) (hb : 2*T ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hh : L/Real.sqrt T ≤ δ)
    (W : ℕ) (t q : ℕ → ℝ) (h0 : t 0 ≤ T) (hw : t W = B)
    (hs : ∀ i < W, 0 < t i ∧ t i ≤ t (i+1) ∧ t (i+1) = min B (t i+L*Real.sqrt (t i)))
    (hq : ∀ i < W, 0 ≤ q i ∧ |q i-onP T (t i) (t (i+1))| ≤ δ*(L/Real.sqrt T))
    (hq' : |(∑ i ∈ range W, q i)-1| ≤ δ) :
    |(∑ i ∈ range W, q i^2/(L/Real.sqrt T))/(∑ i ∈ range W, q i)^2-onK| ≤ 80*δ := by
  let h := L/Real.sqrt T
  have hh0 : 0 < h := by unfold h;positivity
  let p (i : ℕ) := onP T (t i) (t (i+1))
  let g (i : ℕ) := onF T (t i)
  let k (i : ℕ) := onB T (t i)
  have hstep (i : ℕ) (hi : i ∈ range W) :
      |q i^2/h-(g (i+1)-g i)| ≤ δ*(q i+p i)+(2*h*p i+4*h*(k (i+1)-k i)) := by
    obtain ⟨hx,hxy,hy⟩ := hs i (mem_range.mp hi)
    obtain ⟨h1,h2,h3⟩ := onStep ht hl hx hxy hb hy
    obtain ⟨h4,h5⟩ := hq i (mem_range.mp hi)
    have hu := onRB ht (t i)
    have hv := onRB ht (t (i+1))
    have huv : onR T (t i) ≤ onR T (t (i+1)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (onCM T hxy) ht.le)
    have he : p i = (onR T (t (i+1)))^2 - (onR T (t i))^2 := by
      rw [hv.2.2,hu.2.2,← sub_div];rfl
    exact (abs_sub_le _ ((p i)^2/h) _).trans (add_le_add
      (onSqErr hh0 h1 h4 h5)
      (onShape hu.1 huv hv.2.1 he hh0 h1 h2 (onBB hxy).1 h3))
  have hc0 : onC T (t 0) = T := by rw [onC,max_eq_left h0,min_eq_right (by linarith)]
  have hcw : onC T (t W) = 2*T := by
    rw [onC,hw,min_eq_left (hb.trans (le_max_right _ _))]
  have hpsum : ∑ i ∈ range W, p i = 1 := by
    unfold p onP
    rw [← sum_div,sum_range_sub (fun i => onC T (t i)),hc0,hcw]
    field_simp;ring
  have hg : g W-g 0 = onK := by
    unfold g onF onR
    rw [hc0,hcw,div_self ht.ne',mul_div_cancel_right₀ _ ht.ne',Real.sqrt_one,onKval]
    ring
  have hk : k W-k 0 ≤ 2 := by unfold k onB;split_ifs <;> norm_num
  refine onNorm hd hd' hq' ?_
  rw [← hg,← sum_range_sub g,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hstep).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,hpsum,sum_add_distrib,← mul_sum,
    ← mul_sum,hpsum,sum_range_sub]
  have hq2 : (∑ i ∈ range W, q i) ≤ 2 := by linarith [(abs_le.mp hq').2]
  change h ≤ δ at hh
  nlinarith only [mul_le_mul_of_nonneg_left hq2 hd.le,mul_le_mul_of_nonneg_left hk hh0.le,hh]


private def onCount (Γ : Finset ℝ) (T x y : ℝ) :=
  ∑ z ∈ (znJ Γ x y).filter (fun z => T < z ∧ z ≤ 2*T), (znM z:ℝ)
private lemma onCountEq (Γ : Finset ℝ) {T : ℝ} (ht : 0 < T) (x y : ℝ) :
    onCount Γ T x y = znCnt Γ (onC T x) (onC T y) := by
  have he : (znJ Γ x y).filter (fun z => T < z ∧ z ≤ 2*T) =
      znJ Γ (onC T x) (onC T y) := by
    ext z
    simp only [znJ,mem_filter,onC,min_lt_iff,max_lt_iff,le_min_iff,le_max_iff]
    constructor
    · rintro ⟨⟨hg,hx,hy⟩,hz,hz'⟩
      exact ⟨hg,Or.inr ⟨hz,hx⟩,hz',Or.inr hy⟩
    · rintro ⟨hg,hx,hz',hy⟩
      obtain ⟨hz,hx⟩ := hx.resolve_left (not_lt.mpr hz')
      exact ⟨⟨hg,hx,hy.resolve_left hz.not_ge⟩,hz,hz'⟩
  rw [onCount,he];rfl
private lemma onTotal (Γ : Finset ℝ) {T : ℝ} (ht : 0 < T) (W : ℕ) (t : ℕ → ℝ)
    (h0 : t 0 ≤ T) (hw : 2*T ≤ t W) (hs : ∀ i < W, t i ≤ t (i+1)) :
    (∑ i ∈ range W, onCount Γ T (t i) (t (i+1))) = znCnt Γ T (2*T) := by
  let f (i : ℕ) := znCnt Γ T (onC T (t i))
  have he (i : ℕ) (hi : i ∈ range W) :
      onCount Γ T (t i) (t (i+1)) = f (i+1)-f i := by
    let a := onC T (t i)
    let b := onC T (t (i+1))
    have ha : T ≤ a := (onCB ht _).1
    have hab : a ≤ b := onCM T (hs i (mem_range.mp hi))
    have hu : znJ Γ T b = znJ Γ a b ∪ znJ Γ T a := by
      ext z
      simp only [znJ,mem_filter,mem_union]
      constructor
      · rintro ⟨hz,h1,h2⟩
        rcases lt_or_ge a z with h|h
        · exact Or.inl ⟨hz,h,h2⟩
        · exact Or.inr ⟨hz,h1,h⟩
      · rintro (⟨hz,h1,h2⟩|⟨hz,h1,h2⟩)
        · exact ⟨hz,ha.trans_lt h1,h2⟩
        · exact ⟨hz,h1,h2.trans hab⟩
    have hd : Disjoint (znJ Γ a b) (znJ Γ T a) :=
      disjoint_left.mpr fun z h h' => (mem_filter.mp h).2.1.not_ge (mem_filter.mp h').2.2
    rw [onCountEq Γ ht]
    change znCnt Γ a b = znCnt Γ T b - znCnt Γ T a
    rw [znCnt,znCnt,znCnt,hu,sum_union hd,add_sub_cancel_right]
  rw [sum_congr rfl he,sum_range_sub]
  unfold f
  rw [show onC T (t 0) = T by rw [onC,max_eq_left h0,min_eq_right (by linarith)],
    show onC T (t W) = 2*T by rw [onC,min_eq_left (hw.trans (le_max_right _ _))]]
  have hz : znJ Γ T T = ∅ := by ext z;simp [znJ]
  rw [znCnt,znCnt,hz,sum_empty,sub_zero]

private lemma onApprox (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {T a b δ h : ℝ} (ht : 10 ≤ T) (hlog : 1 ≤ Real.log T) (ha : T ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2*T) (hδ : 20 ≤ δ*onD T) (hh : Real.log T ≤ h*T)
    (hlen : (b-a)/T ≤ 2*h)
    (hg : ∀ y : ℝ, T < y → y ≤ 2*T → (y ∈ Γ ↔ 0 < znM y)) :
    |znCnt Γ a b/(onD T*T)-(b-a)/T| ≤ δ*h := by
  have ht0 : 0 < T := by linarith
  have hd : 0 < onD T := div_pos (by linarith) (by positivity)
  have he := onDisc Z rh Γ ht hlog ha hab hb hg
  rw [show znCnt Γ a b/(onD T*T)-(b-a)/T = (znCnt Γ a b-onD T*(b-a))/(onD T*T) by
    field_simp,abs_div,abs_of_pos (by positivity : 0 < onD T*T),div_le_iff₀ (by positivity)]
  refine he.trans ?_
  nlinarith only [hh,(div_le_iff₀ ht0).mp hlen,
    mul_le_mul_of_nonneg_right hδ (show 0 ≤ h*T by linarith)]

set_option maxHeartbeats 1200000 in
private lemma onStat (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ) {T L δ : ℝ}
    (ht : 10 ≤ T) (hlog : 1 ≤ Real.log T) (hl : 1 ≤ L) (hsq : Real.log T ≤ Real.sqrt T)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hδ : 20 ≤ δ*onD T) (hh : L/Real.sqrt T ≤ δ)
    (W : ℕ) (t : ℕ → ℝ) (h0 : t 0 ≤ T) (hw : 2*T ≤ t W)
    (hs : ∀ i < W, 0 < t i ∧ t i ≤ t (i+1) ∧ t (i+1) = min (t W) (t i+L*Real.sqrt (t i)))
    (hg : ∀ y : ℝ, T < y → y ≤ 2*T → (y ∈ Γ ↔ 0 < znM y)) :
    let b (i : ℕ) := onCount Γ T (t i) (t (i+1))
    |Real.sqrt T*(∑ i ∈ range W, b i^2)/(L*(∑ i ∈ range W, b i)^2)-onK| ≤ 80*δ := by
  intro b
  let q (i : ℕ) := b i/(onD T*T)
  have ht0 : 0 < T := by linarith
  have hl0 : 0 < L := by linarith
  have hp : 0 < onD T := div_pos (by linarith) (by positivity)
  have hst := Real.sqrt_pos.mpr ht0
  have h1 (i : ℕ) (hi : i < W) :
      0 ≤ q i ∧ |q i-onP T (t i) (t (i+1))| ≤ δ*(L/Real.sqrt T) := by
    obtain ⟨hx,hxy,hy⟩ := hs i hi
    have hlen := (onStep ht0 hl0 hx hxy hw hy).2.1
    have hlog' : Real.log T ≤ L/Real.sqrt T*T := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hst]
      exact (mul_le_mul_of_nonneg_right hsq hst.le).trans
        ((Real.mul_self_sqrt ht0.le).le.trans (le_mul_of_one_le_left ht0.le hl))
    unfold q b
    rw [onCountEq Γ ht0]
    exact ⟨div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity),
      onApprox Z rh Γ ht hlog (onCB ht0 _).1 (onCM _ hxy) (onCB ht0 _).2 hδ hlog' hlen hg⟩
  have h2 : |(∑ i ∈ range W, q i)-1| ≤ δ := by
    unfold q b
    rw [← sum_div,onTotal Γ ht0 W t h0 hw (fun i hi => (hs i hi).2.1)]
    have he := onApprox Z rh Γ ht hlog le_rfl (by linarith : T ≤ 2*T) le_rfl hδ
      (show Real.log T ≤ 1*T by linarith [Real.log_le_sub_one_of_pos ht0])
      (by rw [div_le_iff₀ ht0];linarith) hg
    rwa [show (2*T-T)/T = 1 by field_simp;ring,mul_one] at he
  have he := onRiemann ht0 hl0 hw hd hd' hh W t q h0 rfl hs h1 h2
  unfold q at he
  simp only [div_pow,← sum_div] at he
  refine le_trans (le_of_eq ?_) he
  congr 2
  simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_pow]
  field_simp
  <;> ring

private def onRad (X : ℝ) := X^(1/16:ℝ)
private def onE (X : ℝ) := onRad X/(32*Real.log X^2)
private lemma onRadSq {X : ℝ} (hx : 0 < X) :
    onRad X ^ 2 = Real.sqrt (X^(1/4:ℝ)) := by
  rw [onRad,← Real.rpow_mul_natCast hx.le,Real.sqrt_eq_rpow,← Real.rpow_mul hx.le]
  norm_num
private lemma onV {X T V Q : ℝ} (hx : 0 < X) (hl : 1 ≤ Real.log X)
    (ht : X^(1/4:ℝ) ≤ T) (hv : 0 ≤ V) (hq : 0 < Q)
    (h : Real.sqrt T*V/(Real.log X^2*Q^2) ≤ 4) :
    8*onE X*V ≤ (Q*X^(-1/32:ℝ))^2 := by
  have hr : 0 < onRad X := by unfold onRad;positivity
  have h1 := mul_le_mul_of_nonneg_right ((onRadSq hx).le.trans (Real.sqrt_le_sqrt ht)) hv
  have h2 := (div_le_iff₀ (by positivity : 0 < Real.log X^2*Q^2)).mp h
  have h3 : (X^(-1/32:ℝ))^2 = 1/onRad X := by
    rw [← Real.rpow_mul_natCast hx.le,show (-1/32:ℝ)*↑(2:ℕ) = -(1/16:ℝ) by norm_num,
      Real.rpow_neg hx.le,onRad]
    simp only [one_div]
  rw [mul_pow,h3,onE]
  field_simp
  nlinarith only [h1,h2]
private lemma onLarge {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 100 ≤ N ∧ 1 ≤ Real.log N ∧ 2*(N:ℝ) ≤ Real.exp (2*onE N) ∧
    ∀ T : ℝ, (N:ℝ)^(1/4:ℝ) ≤ T →
      10 ≤ T ∧ 1 ≤ Real.log T ∧ Real.log T ≤ Real.sqrt T ∧
      20 ≤ δ*onD T ∧ Real.log N^2/Real.sqrt T ≤ δ := by
  have hA : Tendsto (fun N : ℕ => (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have ht : ∀ᶠ T : ℝ in atTop, 10 ≤ T ∧ 1 ≤ Real.log T ∧ Real.log T ≤ Real.sqrt T ∧
      20 ≤ δ*onD T := by
    filter_upwards [eventually_ge_atTop (10:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (20*(2*Real.pi)/δ),
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound one_pos] with T h1 h2 h3 h4
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < Real.log T),
      ← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _),one_mul] at h4
    refine ⟨h1,h2,h4,?_⟩
    rw [onD,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hd).mp h3]
  obtain ⟨R,hR⟩ := eventually_atTop.mp ht
  have hs := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/8)).bound hd
  have hu := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1/16)).bound
    (by norm_num : (0:ℝ)<1/32)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 100,hA.eventually_ge_atTop R,
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),hn.eventually hs,hn.eventually hu]
    with N hN h1 h2 h3 h4
  have h0 : (0:ℝ) < N := by positivity
  simp only [Real.norm_eq_abs,Real.rpow_two,show Real.log N ^ (3:ℝ) = Real.log N ^ (3:ℕ) by simpa using Real.rpow_natCast (Real.log N) 3,abs_of_nonneg (sq_nonneg (Real.log N)),
    abs_of_pos (by positivity : 0 < Real.log N^3),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h3 h4
  refine ⟨hN,h2,?_,?_⟩
  · rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) h0.ne',onE,onRad,
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith only [h4,mul_le_mul_of_nonneg_right (by linarith : Real.log 2 ≤ Real.log N)
      (sq_nonneg (Real.log N))]
  intro T hT
  obtain ⟨ht1,ht2,ht3,ht4⟩ := hR T (h1.trans hT)
  refine ⟨ht1,ht2,ht3,ht4,(div_le_iff₀ (by positivity)).mpr (h3.trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ hd.le
  refine le_trans ?_ (Real.sqrt_le_sqrt hT)
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul h0.le]
  norm_num


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN1 : (RiemannHypothesis →
∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let X := (N:ℝ)/2

let η := (N:ℝ)^(-1/10:ℝ)
let A := (N:ℝ)^(1/4:ℝ)
let cap := ⌊Real.sqrt (X*(1-η))/4⌋₊
∀ (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ), 0 < W → t 0 = A →
let B := t W
(∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i + Real.log N^2*Real.sqrt (t i))) →
(∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < mult y) → B ∈ Γ →
let M := ∑ y ∈ Γ, mult y
M ≤ cap → (∀ y : ℝ, B < y → 0 < mult y →
  (∀ z : ℝ, B < z → z < y → mult z = 0) → cap < M+mult y) →
let J : ℕ → Finset ℝ := fun i => Γ.filter (fun y => t i < y ∧ y ≤ t (i+1))
let b : ℕ → Fin W → ℝ := fun r i =>
 ∑ y ∈ (J i.val).filter (fun y => (2:ℝ)^r < y ∧ y ≤ (2:ℝ)^(r+1)), (mult y:ℝ)
let Q : ℕ → ℝ := fun r => ∑ i, b r i
let D := (Finset.range N).filter (fun r : ℕ => A ≤ (2:ℝ)^r ∧ (2:ℝ)^(r+1) ≤ B ∧ 0 < Q r)
let Ω := (Finset.univ : Finset (Fin W → Bool))
let bad := Ω.filter (fun x => 0 < (D.filter (fun r =>
 Q r*(N:ℝ)^(-1/32:ℝ) < |∑ i, if x i then b r i else -b r i|)).card)
(∀ r ∈ D, |Real.sqrt ((2:ℝ)^r)*(∑ i, b r i^2)/(Real.log N^2*Q r^2) -
  2*((2:ℝ)^(3/2:ℝ)-1)/3| ≤ ε) ∧
(bad.card:ℝ) ≤ (Ω.card:ℝ)*Real.exp (-c*(N:ℝ)^(1/16:ℝ)/Real.log N^2)) := by
  intro rh
  refine ⟨1/32,by norm_num,?_⟩
  intro ε he
  let δ := min (ε/80) (1/80)
  have hd : 0 < δ := by unfold δ;positivity
  have hd1 : 80*δ ≤ ε := by linarith [show δ ≤ ε/80 from min_le_left ..]
  have hd2 : δ ≤ 1/80 := min_le_right ..
  obtain ⟨n,hn⟩ := eventually_atTop.mp (onLarge hd)
  refine ⟨n,(hn n le_rfl).1,?_⟩
  intro N hN mult X η A cap W t Γ hw ht B hstep hg _ M _ _ J b Q D Ω bad
  obtain ⟨hn0,hlog,hbig,hT⟩ := hn N hN
  have hn' : (0:ℝ) < N := by positivity
  have hl : 1 ≤ Real.log N^2 := one_le_pow₀ hlog
  have hpos (i : ℕ) (hi : i ≤ W) : 0 < t i := by
    induction i with
    | zero => rw [ht];unfold A;positivity
    | succ i ih => exact (ih (by omega)).trans (hstep i hi).1
  have hstat (r : ℕ) (hr : r ∈ D) :
      |Real.sqrt ((2:ℝ)^r)*(∑ i, b r i^2)/(Real.log N^2*Q r^2) - onK| ≤ 80*δ := by
    obtain ⟨_,ha,hb,_⟩ := mem_filter.mp hr
    obtain ⟨h1,h2,h3,h4,h5⟩ := hT _ ha
    rw [pow_succ'] at hb
    have HH := onStat Conjectures.Goldbach.ZetaZeroCountExplicit rh Γ h1 h2 hl h3 hd
      (by linarith) h4 h5 W t (ht.le.trans ha) hb
      (fun i hi => ⟨hpos i hi.le,(hstep i hi).1.le,(hstep i hi).2⟩)
      (fun y hy hy' => (hg y).trans
        ⟨fun h => h.2.2,fun h => ⟨ha.trans_lt hy,hy'.trans hb,h⟩⟩)
    let f (i : ℕ) := onCount Γ ((2:ℝ)^r) (t i) (t (i+1))
    have hb' (i : Fin W) : b r i = f i.val := by
      unfold b
      rw [pow_succ']
      rfl
    unfold Q
    simp_rw [hb']
    rw [Fin.sum_univ_eq_sum_range (fun i => f i^2),Fin.sum_univ_eq_sum_range f]
    exact HH
  refine ⟨fun r hr => (hstat r hr).trans hd1,?_⟩
  have hE : 0 < onE N := by unfold onE onRad;positivity
  rw [show -(1/32:ℝ)*(N:ℝ)^(1/16:ℝ)/Real.log N^2 = -onE N by unfold onE onRad;ring]
  refine onUnion D (filter_subset _ _) b (fun r => Q r*(N:ℝ)^(-1/32:ℝ))
    (onE N) hE hbig ?_
  intro r hr
  obtain ⟨_,ha,_,hq⟩ := mem_filter.mp hr
  refine ⟨by positivity,onV hn' hlog ha (sum_nonneg fun _ _ => sq_nonneg _) hq ?_⟩
  linarith [(abs_le.mp (hstat r hr)).2,onKB.2]
