import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.EmberEdisonNumberTheory.LixiangExponentialSums.AnalyticNumberTheory.AnalyticTools.FresnelIntegrals
import Conjectures.EmberEdisonNumberTheory.LixiangVanDerCorput.AnalyticNumberTheory.ExponentialSums.VanDerCorput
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
private def ntP (t x : ℝ) := Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ))
private def ntA (t : ℝ) (n : ℕ) := (n:ℂ)^(1+(t:ℂ)*Complex.I)/(1+(t:ℂ)*Complex.I)
private lemma ntPn (t x : ℝ) : ‖ntP t x‖ = 1 := by simp [ntP,Complex.norm_exp]
private lemma ntPow (t : ℝ) {x : ℝ} (hx : 0 < x) :
    (x:ℂ)^((t:ℂ)*Complex.I) = ntP t x := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),← Complex.ofReal_log hx.le,ntP]
  push_cast;congr 1;ring

private lemma ntDist (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (hd : y ≤ x+1) :
    ‖ntP t y - ntP t x‖ ≤ |t|/x := by
  have hp : 0 < y := by linarith
  have he : ntP t y - ntP t x =
      (Complex.exp (Complex.I * ((t*(Real.log y-Real.log x):ℝ):ℂ))-1)*ntP t x := by
    unfold ntP
    rw [sub_mul,one_mul,← Complex.exp_add]
    push_cast;congr 2;ring
  rw [he,norm_mul,ntPn,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hy)),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Real.log_div hp.ne' hx.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hx)).trans ?_
  field_simp;linarith

private lemma ntStep {X : ℝ} (hx : 4 ≤ X) (t : ℝ) (n : ℕ) (hn : X/2 ≤ (n:ℝ)) :
    ‖ntP t n - (ntA t n - ntA t (n-1))‖ ≤ 4*|t|/X := by
  have hX : 0 < X := by linarith
  have h1 : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hr : -1 < ((t:ℂ)*Complex.I).re := by simp
  have he : ntA t n - ntA t (n-1) =
      ∫ x : ℝ in (n:ℝ)-1..(n:ℝ), (x:ℂ)^((t:ℂ)*Complex.I) := by
    rw [integral_cpow (Or.inl hr),add_comm _ (1:ℂ),sub_div]
    simp only [ntA,Nat.cast_sub h1,Nat.cast_one,Complex.ofReal_sub,Complex.ofReal_natCast,
      Complex.ofReal_one]
  have hc : (∫ _x : ℝ in (n:ℝ)-1..(n:ℝ), ntP t n) = ntP t n := by
    rw [intervalIntegral.integral_const,sub_sub_cancel,one_smul]
  rw [he,← hc,← intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegral.intervalIntegrable_cpow' hr)]
  have hl : (n:ℝ)-1 ≤ n := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4*|t|/X) ?_).trans_eq
    (by rw [sub_sub_cancel,abs_one,mul_one])
  intro x hx'
  rw [Set.uIoc_of_le hl] at hx'
  obtain ⟨ha,hb⟩ := hx'
  have hxp : 0 < x := by linarith
  rw [ntPow _ hxp]
  refine (ntDist t hxp hb (by linarith)).trans ?_
  rw [div_le_div_iff₀ hxp hX]
  nlinarith [mul_le_mul_of_nonneg_left (show X ≤ 4*x by linarith) (abs_nonneg t)]

private lemma ntPlain {X t : ℝ} (hx : 4 ≤ X) (ht : |t| ≤ 3*Real.sqrt X)
    {a b : ℕ} (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X) :
    ‖(∑ n ∈ Icc a b, ntP t n) - (ntA t b - ntA t (a-1))‖ ≤ 24*Real.sqrt X := by
  have hp : 0 < X := by linarith
  have ha' : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ a by linarith)
  have he : (∑ n ∈ Icc a b, (ntA t n - ntA t (n-1))) = ntA t b - ntA t (a-1) := by
    rw [show Icc a b = Ico a (b+1) by ext n;simp only [mem_Icc,mem_Ico];omega]
    simpa only [Nat.add_sub_cancel] using sum_Ico_sub (fun j => ntA t (j-1)) (show a ≤ b+1 by omega)
  rw [← he,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 4*|t|/X) ?_).trans ?_)
  · intro n hn
    exact ntStep hx t n (ha.trans (Nat.cast_le.mpr (mem_Icc.mp hn).1))
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  have hc : ((b+1-a:ℕ):ℝ) ≤ 2*X := (Nat.cast_le.mpr (show b+1-a ≤ b by omega)).trans hb
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*|t|/X)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left ht hp.le]


private def ynF (X t : ℝ) (n : ℕ) := ntP t ((n:ℝ)/X)/(Real.sqrt n:ℂ)
private def ynS (X : ℝ) (n : ℕ) := Real.sinc (Real.pi*Real.log ((n:ℝ)/X)/Real.log X)
private def ynI (N : ℕ) (X η : ℝ) :=
  (Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
private lemma ynA {X t : ℝ} (ht : 0 < t) (n : ℕ) (hn : 0 < n) (hx : (n:ℝ) ≤ 2*X) :
    ‖ntA t n‖ ≤ 2*X/t := by
  have h1 : 0 < (n:ℝ) := by positivity
  have he : (n:ℂ) ^ ((t:ℂ)*Complex.I) = ntP t n := by simpa using ntPow t h1
  rw [ntA,Complex.cpow_add _ _ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0),Complex.cpow_one,
    he,norm_div,norm_mul,ntPn,mul_one,Complex.norm_natCast]
  have ht' := Complex.abs_im_le_norm (1+(t:ℂ)*Complex.I)
  simp only [Complex.add_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add,abs_of_pos ht] at ht'
  exact div_le_div₀ (h1.le.trans hx) hx ht ht'
private lemma ynPlain {X t : ℝ} (hx : 4 ≤ X) (ht0 : 0 < t) (ht : t ≤ 3*Real.sqrt X)
    {a b : ℕ} (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X) :
    ‖∑ n ∈ Icc a b, ntP t ((n:ℝ)/X)‖ ≤ 76*X/t := by
  have ha' : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  have hp : 0 < X := by linarith
  have he (n : ℕ) (hn : n ∈ Icc a b) : ntP t ((n:ℝ)/X) = ntP t n*ntP (-t) X := by
    have hn' : 0 < n := by have := mem_Icc.mp hn;omega
    rw [ntP,ntP,ntP,← Complex.exp_add,Real.log_div (by positivity) hp.ne']
    congr 1;push_cast;ring
  rw [sum_congr rfl he,← sum_mul,norm_mul,ntPn,mul_one]
  have h1 := ntPlain hx (show |t| ≤ 3*Real.sqrt X by rwa [abs_of_pos ht0]) ha hab hb
  have h2 := ynA ht0 b (by omega) hb
  have h3 := ynA ht0 (a-1) (by omega) ((Nat.cast_le.mpr (show a-1 ≤ b by omega)).trans hb)
  refine (norm_le_norm_sub_add _ (ntA t b-ntA t (a-1))).trans
    ((add_le_add h1 ((norm_sub_le _ _).trans (add_le_add h2 h3))).trans ?_)
  have hu : 24*Real.sqrt X ≤ 72*X/t := by
    rw [le_div_iff₀ ht0]
    nlinarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg X),Real.sq_sqrt hp.le]
  exact (add_le_add hu le_rfl).trans_eq (by ring)

private lemma ynWeighted {a b : ℕ} (hab : a ≤ b) (w : ℕ → ℝ) (f : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, a ≤ i → w (i+1) ≤ w i)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ j, a ≤ j → j ≤ b → ‖∑ i ∈ Icc a j, f i‖ ≤ C) :
    ‖∑ i ∈ Icc a b, f i*(w i:ℂ)‖ ≤ C*w a := by
  let S (j : ℕ) := ∑ i ∈ Icc a j, f i
  let T (j : ℕ) := ∑ i ∈ Icc a j, f i*(w i:ℂ)
  have hr (j : ℕ) (ha : a ≤ j) (hj : j ≤ b) :
      ‖T j-S j*(w j:ℂ)‖ ≤ C*(w a-w j) := by
    induction j, ha using Nat.le_induction with
    | base => simp [T,S]
    | succ j h1 ih =>
      have he : Icc a (j+1) = insert (j+1) (Icc a j) := by
        ext;simp only [mem_insert,mem_Icc];omega
      have hh : T (j+1)-S (j+1)*(w (j+1):ℂ) =
          (T j-S j*(w j:ℂ))+S j*((w j-w (j+1):ℝ):ℂ) := by
        unfold T S
        rw [he,sum_insert (by simp),sum_insert (by simp),Complex.ofReal_sub];ring
      rw [hh]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hm j h1))]
      exact (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_right (h j h1 (by omega))
        (sub_nonneg.mpr (hm j h1)))).trans_eq (by ring)
  refine (norm_le_norm_sub_add (T b) (S b*(w b:ℂ))).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw b)]
  exact (add_le_add (hr b hab le_rfl)
    (mul_le_mul_of_nonneg_right (h b hab le_rfl) (hw b))).trans_eq (by ring)

private lemma ynRoot {X : ℝ} (hx : 4 ≤ X) {n : ℕ} (hn : X/2 ≤ (n:ℝ)) :
    (Real.sqrt n)⁻¹ ≤ 2/Real.sqrt X := by
  have hp : 0 < X := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,Real.sqrt_le_iff]
  rw [mul_pow,Real.sq_sqrt hn'.le]
  exact ⟨by positivity,by linarith⟩
private lemma ynWt {X t : ℝ} (hx : 4 ≤ X) (ht0 : 0 < t) (ht : t ≤ 3*Real.sqrt X)
    {a b : ℕ} (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X) :
    ‖∑ n ∈ Icc a b, ynF X t n‖ ≤ 152*Real.sqrt X/t := by
  have hp : 0 < X := by linarith
  let w (i : ℕ) := (Real.sqrt i)⁻¹
  have hm (i : ℕ) (hi : a ≤ i) : w (i+1) ≤ w i := by
    have hi' : (0:ℝ) < i := (show (0:ℝ)<X/2 by positivity).trans_le (ha.trans (Nat.cast_le.mpr hi))
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ i)))
  have h := ynWeighted hab w (fun n => ntP t ((n:ℝ)/X)) (by intro i;unfold w;positivity) hm
    (by positivity : 0 ≤ 76*X/t) (fun j hj hj' =>
      ynPlain hx ht0 ht ha hj ((Nat.cast_le.mpr hj').trans hb))
  simp only [w,Complex.ofReal_inv] at h
  unfold ynF
  simp only [div_eq_mul_inv] at h ⊢
  refine (h.trans (mul_le_mul_of_nonneg_left (ynRoot hx ha) (by positivity))).trans_eq ?_
  field_simp
  <;> rw [Real.sq_sqrt hp.le]
  <;> ring

private lemma ynBand {N : ℕ} {X η : ℝ} (hx : 4 ≤ X) (he : η ≤ 1/2)
    {n : ℕ} (hn : n ∈ ynI N X η) : X/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*X := by
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hn
  constructor <;> nlinarith

private lemma ynRange {N n : ℕ} {X η : ℝ}
    (hs : ((ynI N X η).filter (fun m => n+m ≤ N)).Nonempty) :
    ∃ a b : ℕ, a ∈ ynI N X η ∧ b ∈ ynI N X η ∧ a ≤ b ∧
      (ynI N X η).filter (fun m => n+m ≤ N) = Icc a b := by
  let S := (ynI N X η).filter (fun m => n+m ≤ N)
  let a := S.min' hs
  let b := S.max' hs
  have ha := S.min'_mem hs
  have hb := S.max'_mem hs
  refine ⟨a,b,(mem_filter.mp ha).1,(mem_filter.mp hb).1,S.min'_le _ hb,?_⟩
  ext j
  constructor
  · exact fun hj => mem_Icc.mpr ⟨S.min'_le _ hj,S.le_max' _ hj⟩
  intro hj
  obtain ⟨h1,h2⟩ := mem_Icc.mp hj
  change a ∈ S at ha
  change b ∈ S at hb
  simp only [S,ynI,mem_filter,mem_Icc] at ha hb ⊢
  exact ⟨⟨⟨ha.1.1.1.trans h1,h2.trans hb.1.1.2⟩,ha.1.2.1.trans (Nat.cast_le.mpr h1),
    (Nat.cast_le.mpr h2).trans hb.1.2.2⟩,by omega⟩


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


private lemma ynMain {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hla : 12 ≤ Real.log a) :
    b-a ≤ znMain b-znMain a ∧ znMain b-znMain a ≤ (b-a)*Real.log b := by
  have ha0 : 0 < a := by linarith
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have h1 := Real.log_le_log ha0 hab
  have h2 := Real.log_nonneg hp
  have h3 : Real.log (2*Real.pi) ≤ 3 := by
    have h := Real.log_le_log (by positivity : 0 < 2*Real.pi)
      (show 2*Real.pi ≤ 2^3 by linarith [Real.pi_le_four])
    rw [Real.log_pow] at h
    norm_num at h;linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h4 : a*(Real.log b-Real.log a) ≤ b-a := by
    rw [← Real.log_div (ha0.trans_le hab).ne' ha0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (ha0.trans_le hab) ha0)
    rw [div_sub_one ha0.ne',le_div_iff₀ ha0] at h
    rwa [mul_comm]
  have he : znMain b-znMain a = ((b-a)*(Real.log b-Real.log (2*Real.pi)-1)+
      a*(Real.log b-Real.log a))/(2*Real.pi) := by
    rw [znMain,znMain,Real.log_div (ha0.trans_le hab).ne' (by positivity),
      Real.log_div ha0.ne' (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp]
    ring
  rw [he,le_div_iff₀ (by positivity)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left
      (show 2*Real.pi ≤ Real.log b-Real.log (2*Real.pi)-1 by linarith [Real.pi_le_four])
      (sub_nonneg.mpr hab),mul_nonneg ha0.le (sub_nonneg.mpr h1)]
  refine le_trans (b:=(b-a)*Real.log b/(2*Real.pi)) ?_
    (div_le_self (mul_nonneg (sub_nonneg.mpr hab) (by linarith)) hp)
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) h2]) (by positivity)

private lemma ynCap (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B N : ℝ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y)
    (hc : ((∑ y ∈ Γ, znM y:ℕ):ℝ) ≤ Real.sqrt N/4)
    (he : A+10 ≤ Real.sqrt N/4) : B ≤ Real.sqrt N := by
  have h := znDisc Z rh (by linarith : 3 ≤ A) hab Γ (fun y hy hy' =>
    (hg y).trans ⟨fun hh => hh.2.2,fun hh => ⟨hy,hy',hh⟩⟩)
  have heq : znJ Γ A B = Γ := filter_eq_self.mpr fun y hy =>
    ⟨((hg y).mp hy).1,((hg y).mp hy).2.1⟩
  rw [znCnt,heq] at h
  rw [Nat.cast_sum] at hc
  linarith [(abs_le.mp h).1,(ynMain ha hab hla).1,Real.log_le_log (by linarith) hab,
    Real.log_le_sub_one_of_pos (show 0 < B by linarith)]

private lemma ynMass (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {a b N : ℝ} (ha : 10 ≤ a) (hla : 12 ≤ Real.log a) (hab : a ≤ b) (hb : b ≤ N)
    (hs : b-a ≤ Real.log N^2*Real.sqrt a)
    (hg : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    znCnt Γ a b ≤ 2*Real.log N^3*Real.sqrt a := by
  have h1 := Real.log_le_log (by linarith : 0 < a) hab
  have h2 := Real.log_le_log (by linarith : 0 < b) hb
  have hl : 12 ≤ Real.log N := by linarith
  have h := znDisc Z rh (by linarith : 3 ≤ a) hab Γ hg
  have h3 := mul_le_mul hs h2 (by linarith) (by positivity)
  have h4 := one_le_pow₀ (by linarith : 1 ≤ Real.log N) (n:=2)
  have h5 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr (by linarith)
  have h6 : 2*Real.log N ≤ Real.log N^3*Real.sqrt a := by
    have hh : 2 ≤ Real.log N^2 := by nlinarith
    exact (show 2*Real.log N ≤ Real.log N^3 by nlinarith).trans
      (le_mul_of_one_le_right (by positivity) h5)
  linarith [(abs_le.mp h).2,(ynMain ha hab hla).2]

private lemma ynLength {A B L : ℝ} (hA : 10 ≤ A) (hL : 1 ≤ L)
    (W : ℕ) (t : ℕ → ℝ) (hw : 0 < W)
    (hstep : ∀ i < W, t i < t (i+1) ∧ t (i+1) = min (t W) (t i + L*Real.sqrt (t i)))
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ W → t i ≤ t j)
    (hlow : ∀ i : ℕ, i ≤ W → A ≤ t i) (hb : t W ≤ B) (hs : Real.sqrt B = A) :
    (W:ℝ) ≤ 4*A := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have hh : (∑ _i ∈ range m, (1:ℝ)) ≤
      ∑ i ∈ range m, 3*(Real.sqrt (t (i+1))-Real.sqrt (t i)) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have h0 : i < m+1 := by omega
    have h1 := hlow i h0.le
    have h2 : t (i+1) < t (m+1) :=
      (hmono (i+1) m hi' (by omega)).trans_lt (hstep m (by omega)).1
    have h5 := (hstep i h0).2
    have hu : t i + L*Real.sqrt (t i) ≤ t (m+1) := by
      by_contra! h
      rw [min_eq_left h.le] at h5
      exact h2.ne h5
    rw [min_eq_right hu] at h5
    have h6 := le_mul_of_one_le_left (Real.sqrt_nonneg (t i)) hL
    have h7 : 1 ≤ Real.sqrt (t i) := Real.one_le_sqrt.mpr (by linarith)
    by_contra! h
    have h8 := pow_le_pow_left₀ (Real.sqrt_nonneg (t (i+1)))
      (show Real.sqrt (t (i+1)) ≤ Real.sqrt (t i)+1/3 by linarith) 2
    rw [Real.sq_sqrt (by linarith : 0 ≤ t (i+1))] at h8
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ t i)]
  rw [← mul_sum,sum_range_sub (fun i => Real.sqrt (t i)),sum_const,card_range,nsmul_eq_mul] at hh
  have h9 := (Real.sqrt_le_sqrt ((hmono m (m+1) (by omega) le_rfl).trans hb)).trans_eq hs
  rw [Nat.cast_succ]
  linarith [Real.sqrt_nonneg (t 0)]

private def fnE (x : ℝ) := Complex.exp (Complex.I*(x:ℂ))
private lemma fnEn (x : ℝ) : ‖fnE x‖ = 1 := by simp [fnE,Complex.norm_exp]
private lemma fnEd (x y : ℝ) : ‖fnE x-fnE y‖ ≤ |x-y| := by
  have he : fnE x-fnE y = (fnE (x-y)-1)*fnE y := by
    rw [sub_mul,one_mul,fnE,fnE,fnE,← Complex.exp_add,Complex.ofReal_sub];congr 2;ring
  rw [he,norm_mul,fnEn,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

private def fnChar (x : ℝ) := Complex.exp (2*Real.pi*(x:ℂ)*Complex.I)
private def fnF : Prop := ∀ {a b v : ℝ}, a ≤ 0 → 0 ≤ b → 0 < v →
    ‖(∫ x in a..b, fnChar (v*x^2)) - ((Real.sqrt v)⁻¹:ℝ)*((1+Complex.I)/2)‖ ≤
      (Real.sqrt v)⁻¹ * (3/(1-Real.sqrt v*a) + 3/(1+Real.sqrt v*b))
private def pnFirst : Prop := ∀ {F F' F'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {m : ℝ} (hm : 0 < m)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc a b))
    (hmono : (∀ t ∈ Set.Icc a b, 0 ≤ F'' t) ∨ (∀ t ∈ Set.Icc a b, F'' t ≤ 0))
    (hbd : ∀ t ∈ Set.Icc a b, m ≤ |F' t|),
    ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ ≤ 4 / m
private def pnSecond : Prop := ∀ {F F' F'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {r : ℝ} (hr : 0 < r)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc a b))
    (hbd : ∀ t ∈ Set.Icc a b, r ≤ |F'' t|),
    ‖∫ t in a..b, Complex.exp ((F t : ℂ) * Complex.I)‖ ≤ 8 / Real.sqrt r

private structure pnData (y z r D η : ℝ) : Prop where
  yp : 0 < y
  zp : 0 < z
  rp : 1 ≤ r
  dp : 1 ≤ D
  sum : y+z = r^2
  near : |y-z| ≤ D*r
  low : 4*D/r ≤ η
  high : η ≤ 1/5
  small : D^2*η ≤ 1

private def pnG (y z x : ℝ) := y*Real.log x+z*Real.log (2-x)
private def pnU (y z x : ℝ) := fnE (pnG y z x)
private def pnG' (y z x : ℝ) := y/x-z/(2-x)
private def pnG'' (y z x : ℝ) := -(y/x^2+z/(2-x)^2)
private def pnCenter (y z : ℝ) := 2*y/(y+z)
private def pnBand (η : ℝ) := Set.Icc (1-η) (1+η)

private lemma pnLoc {η x : ℝ} (he : η ≤ 1/5) (hx : x ∈ pnBand η) :
    1/2 ≤ x ∧ x ≤ 3/2 ∧ 1/2 ≤ 2-x ∧ 2-x ≤ 3/2 ∧ |x-1| ≤ η := by
  rw [abs_le];obtain ⟨h1,h2⟩ := hx
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

private lemma pnDer {x : ℝ} (y z : ℝ) (h1 : 0 < x) (h2 : 0 < 2-x) :
    HasDerivAt (pnG y z) (pnG' y z x) x ∧ HasDerivAt (pnG' y z) (pnG'' y z x) x := by
  have h := hasDerivAt_id' x
  have k := h.const_sub 2
  constructor
  · convert ((h.log h1.ne').const_mul y).add ((k.log h2.ne').const_mul z) using 1
    · rfl
    unfold pnG';ring
  convert ((hasDerivAt_const x y).div h h1.ne').sub
    ((hasDerivAt_const x z).div k h2.ne') using 1
  · rfl
  unfold pnG'';ring

private lemma pnIdentity {y z x : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h1 : 0 < x) (h2 : 0 < 2-x) :
    pnG' y z x = -(y+z)*(x-pnCenter y z)/(x*(2-x)) := by
  unfold pnG' pnCenter;field_simp;ring
private lemma pnCont {η : ℝ} (y z : ℝ) (he : η ≤ 1/5) :
    ContinuousOn (pnU y z) (pnBand η) := by
  intro x hx
  obtain ⟨h1,_,h2,_⟩ := pnLoc he hx
  have h3 : 0 < x := by linarith
  have h4 : 0 < 2-x := by linarith
  apply ContinuousAt.continuousWithinAt
  unfold pnU fnE pnG
  fun_prop (disch := positivity)

private lemma pnSlope {y z r D η : ℝ} (p : pnData y z r D η) {x : ℝ} (hx : x ∈ pnBand η) :
    |pnG' y z x| ≤ 2*r^2 ∧ r^2/4 ≤ -pnG'' y z x := by
  obtain ⟨h1,h1',h2,h2',_⟩ := pnLoc p.high hx
  have hy := p.yp
  have hz := p.zp
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < 2-x := by linarith
  rw [pnG',pnG'',neg_neg,← p.sum]
  constructor
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < y/x),abs_of_pos (by positivity : 0 < z/(2-x))]
    exact (add_le_add (div_le_div_of_nonneg_left hy.le (by norm_num) h1)
      (div_le_div_of_nonneg_left hz.le (by norm_num) h2)).trans_eq (by ring)
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left hy.le (by positivity) (by nlinarith))
    (div_le_div_of_nonneg_left hz.le (by positivity) (by nlinarith))

private lemma pnCenterBd {y z r D η : ℝ} (p : pnData y z r D η) :
    |pnCenter y z-1| ≤ D/r := by
  have hr : 0 < r := by linarith [p.rp]
  have hy := p.yp
  have hz := p.zp
  rw [pnCenter,div_sub_one (by positivity),show 2*y-(y+z) = y-z by ring,p.sum,abs_div,
    abs_of_pos (by positivity : 0 < r^2)]
  exact (div_le_div_of_nonneg_right p.near (sq_nonneg _)).trans_eq (by field_simp)

private lemma pnInt {η a b : ℝ} (y z : ℝ) (he : η ≤ 1/5)
    (ha : a ∈ pnBand η) (hb : b ∈ pnBand η) :
    IntervalIntegrable (pnU y z) volume a b :=
  ((pnCont y z he).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma pnDCont {η a b : ℝ} (y z : ℝ) (he : η ≤ 1/5)
    (hi : Set.Icc a b ⊆ pnBand η) : ContinuousOn (pnG'' y z) (Set.Icc a b) := by
  intro x hx
  obtain ⟨h1,_,h2,_⟩ := pnLoc he (hi hx)
  have h3 : 0 < x := by linarith
  have h4 : 0 < 2-x := by linarith
  apply ContinuousAt.continuousWithinAt
  unfold pnG''
  fun_prop (disch := positivity)
private lemma pnSecondBd (V : pnSecond) {y z r D η : ℝ} (p : pnData y z r D η)
    {a b : ℝ} (hab : a ≤ b) (hi : Set.Icc a b ⊆ pnBand η) :
    ‖∫ x in a..b, pnU y z x‖ ≤ 16/r := by
  have hr : 0 < r := by linarith [p.rp]
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) :=
    pnDer y z (by linarith [(pnLoc p.high (hi hx)).1] : 0 < x)
      (by linarith [(pnLoc p.high (hi hx)).2.2.1])
  have h := V hab (by positivity : 0 < r^2/4)
    (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) (pnDCont y z p.high hi)
    (fun x hx => (pnSlope p (hi hx)).2.trans (neg_le_abs _))
  have he : Real.sqrt (r^2/4) = r/2 := by rw [Real.sqrt_div (by positivity),
    Real.sqrt_sq hr.le,show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  rw [he] at h
  simp only [pnU,fnE,mul_comm Complex.I]
  exact h.trans_eq (by ring)
private lemma pnFirstBd (V : pnFirst) {y z r D η : ℝ} (p : pnData y z r D η)
    {a b : ℝ} (hab : a ≤ b) (hi : Set.Icc a b ⊆ pnBand η)
    (hfar : ∀ x ∈ Set.Icc a b, D/r ≤ |x-pnCenter y z|) :
    ‖∫ x in a..b, pnU y z x‖ ≤ 4/(D*r) := by
  have hr : 0 < r := by linarith [p.rp]
  have hD : 0 < D := by linarith [p.dp]
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) :=
    pnDer y z (by linarith [(pnLoc p.high (hi hx)).1] : 0 < x)
      (by linarith [(pnLoc p.high (hi hx)).2.2.1])
  simp only [pnU,fnE,mul_comm Complex.I]
  refine V hab (by positivity : 0 < D*r) (fun x hx => (hd x hx).1)
    (fun x hx => (hd x hx).2) (pnDCont y z p.high hi) (Or.inr ?_) ?_
  · intro x hx
    linarith [(pnSlope p (hi hx)).2,sq_nonneg r]
  intro x hx
  obtain ⟨h1,_,h2,_⟩ := pnLoc p.high (hi hx)
  have h3 : 0 < x := by linarith
  have h4 : 0 < 2-x := by linarith
  rw [pnIdentity p.yp p.zp h3 h4,p.sum,abs_div,abs_mul,abs_neg,abs_of_pos
    (by positivity : 0 < r^2),abs_of_pos (by positivity : 0 < x*(2-x))]
  refine le_trans ?_ (le_div_iff₀ (by positivity : 0 < x*(2-x)) |>.mpr
    (le_trans (mul_le_of_le_one_right (by positivity : 0 ≤ D*r) (by nlinarith [sq_nonneg (x-1)]))
      (le_trans ?_ (mul_le_mul_of_nonneg_left (hfar x hx) (sq_nonneg r)))))
  · exact le_rfl
  exact le_of_eq (by field_simp)

private def pnQuad (y z r x : ℝ) :=
    pnG y z (pnCenter y z)-r^2/2*(x-pnCenter y z)^2
private lemma pnCore {y z r D η : ℝ} (p : pnData y z r D η) :
    Set.Icc (pnCenter y z-D/r) (pnCenter y z+D/r) ⊆ pnBand η := by
  have hh := abs_le.mp (pnCenterBd p)
  have hp : 0 < r := by linarith [p.rp]
  have h1 : 4*(D/r) ≤ η := by rw [← mul_div_assoc];exact p.low
  have hd : 0 ≤ D/r := div_nonneg (by linarith [p.dp]) hp.le
  intro x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
set_option maxHeartbeats 900000 in
private lemma pnCoreBd {y z r D η : ℝ} (p : pnData y z r D η) {x : ℝ}
    (hx : x ∈ Set.Icc (pnCenter y z-D/r) (pnCenter y z+D/r)) :
    |pnG y z x-pnQuad y z r x| ≤ 4*D^2*η^2 := by
  let c := pnCenter y z
  let s := Set.Icc (c-D/r) (c+D/r)
  let f (t : ℝ) := pnG y z t-pnQuad y z r t
  let g (t : ℝ) := pnG' y z t+r^2*(t-c)
  have hr : 0 < r := by linarith [p.rp]
  have hD : 0 < D := by linarith [p.dp]
  have hc : c ∈ s := ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right (by positivity)⟩
  have hd (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt f (g t) s t := by
    obtain ⟨h1,_,h2,_⟩ := pnLoc p.high (pnCore p ht)
    have h := (pnDer y z (by linarith : 0 < t) (by linarith)).1
    have hh := ((((hasDerivAt_id' t).sub_const c).pow 2).const_mul (r^2/2)).const_sub (pnG y z c)
    apply HasDerivAt.hasDerivWithinAt
    convert h.sub hh using 1
    · rfl
    unfold g;norm_num;ring
  have hg (t : ℝ) (ht : t ∈ s) : ‖g t‖ ≤ 4*r*D*η^2 := by
    obtain ⟨h1,_,h2,_,h3⟩ := pnLoc p.high (pnCore p ht)
    have h4 : 0 < t := by linarith
    have h5 : 0 < 2-t := by linarith
    have he : g t = -(r^2)*(t-c)*(t-1)^2/(t*(2-t)) := by
      rw [show g t = pnG' y z t+r^2*(t-c) from rfl,pnIdentity p.yp p.zp h4 h5,p.sum]
      unfold c;field_simp;ring
    rw [he,Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg r),
      abs_of_nonneg (sq_nonneg (t-1)),abs_of_pos (by positivity : 0 < t*(2-t))]
    have h6 : |t-c| ≤ D/r := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h7 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h7
    have h8 : 1/4 ≤ t*(2-t) := by nlinarith
    exact (div_le_div₀ (by positivity) (mul_le_mul
      (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)) h7 (sq_nonneg _) (by positivity))
      (by norm_num) h8).trans_eq (by field_simp <;> ring)
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hg hc hx
  have h0 : f c = 0 := by unfold f pnQuad c;ring
  rw [h0,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have h1 : |x-c| ≤ D/r := by unfold c;rw [abs_le];constructor <;> linarith [hx.1,hx.2]
  exact (h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq (by field_simp <;> ring)

private def pnMain (y z r : ℝ) :=
    fnE (pnG y z (pnCenter y z))*((Real.sqrt Real.pi/r:ℝ):ℂ)*(1-Complex.I)
private lemma pnFresnel (F : fnF) {r D : ℝ} (hr : 0 < r) (hd : 0 < D) :
    ‖(∫ t in -(D/r)..D/r, fnChar (r^2/(4*Real.pi)*t^2))-
      ((Real.sqrt Real.pi/r:ℝ):ℂ)*(1+Complex.I)‖ ≤ 96/(D*r) := by
  have hp : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,by linarith [Real.pi_le_four]⟩
  have hroot : Real.sqrt (r^2/(4*Real.pi)) = r/(2*Real.sqrt Real.pi) := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq hr.le,Real.sqrt_mul (by norm_num),
      show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have h := F (neg_nonpos.mpr (by positivity : 0 ≤ D/r)) (by positivity : 0 ≤ D/r)
    (by positivity : 0 < r^2/(4*Real.pi))
  rw [hroot,inv_div,show (((2*Real.sqrt Real.pi/r:ℝ):ℂ)*((1+Complex.I)/2)) =
      ((Real.sqrt Real.pi/r:ℝ):ℂ)*(1+Complex.I) by push_cast;ring,
    mul_neg,sub_neg_eq_add,show r/(2*Real.sqrt Real.pi)*(D/r) = D/(2*Real.sqrt Real.pi)
      by field_simp] at h
  have h1 : D/4 ≤ 1+D/(2*Real.sqrt Real.pi) := by
    exact (div_le_div_of_nonneg_left hd.le (by positivity) (by linarith)).trans
      (le_add_of_nonneg_left zero_le_one)
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by positivity) h1
  refine h.trans ?_
  exact (mul_le_mul (div_le_div_of_nonneg_right (by linarith : 2*Real.sqrt Real.pi ≤ 4) hr.le)
    (add_le_add h2 h2) (by positivity) (by positivity)).trans_eq (by field_simp <;> ring)

private lemma pnCoreInt (F : fnF) (y z : ℝ) {r D : ℝ} (hr : 0 < r) (hd : 0 < D) :
    ‖(∫ x in pnCenter y z-D/r..pnCenter y z+D/r, fnE (pnQuad y z r x))-
      pnMain y z r‖ ≤ 96/(D*r) := by
  let c := pnCenter y z
  let f (t : ℝ) := fnChar (r^2/(4*Real.pi)*t^2)
  have he (x : ℝ) : fnE (pnQuad y z r x) = fnE (pnG y z c)*
      (starRingEnd ℂ) (f (x-c)) := by
    unfold fnE pnQuad f fnChar c
    rw [← Complex.exp_conj,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,
      map_mul,Complex.conj_ofReal,map_ofNat,← Complex.exp_add]
    push_cast
    congr 1
    field_simp
    <;> ring
  have hI : (∫ x in c-D/r..c+D/r, fnE (pnQuad y z r x)) =
      fnE (pnG y z c)*(starRingEnd ℂ) (∫ t in -(D/r)..D/r, f t) := by
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t => (starRingEnd ℂ) (f t)) c,
      sub_right_comm c (D/r) c,sub_self,zero_sub,add_sub_cancel_left,
      intervalIntegral.integral_of_le (by linarith [show 0 < D/r by positivity] : -(D/r) ≤ D/r),
      intervalIntegral.integral_of_le (by linarith [show 0 < D/r by positivity] : -(D/r) ≤ D/r),
      integral_conj]
  have he' : pnMain y z r = fnE (pnG y z c)*(starRingEnd ℂ)
      (((Real.sqrt Real.pi/r:ℝ):ℂ)*(1+Complex.I)) := by
    rw [pnMain,map_mul,Complex.conj_ofReal,map_add,map_one,Complex.conj_I,← sub_eq_add_neg,mul_assoc]
  rw [hI,he',← mul_sub,← map_sub,norm_mul,fnEn,one_mul,Complex.norm_conj]
  exact pnFresnel F hr hd

set_option maxHeartbeats 1100000 in
private lemma pnStationary (F : fnF) (V : pnFirst) {y z r D η : ℝ} (p : pnData y z r D η)
    {a b : ℝ} (ha : a ∈ pnBand η) (hb : b ∈ pnBand η)
    (ha' : a ≤ 1-η/2) (hb' : 1+η/2 ≤ b) :
    ‖(∫ x in a..b, pnU y z x)-pnMain y z r‖ ≤ 112/(D*r) := by
  let c := pnCenter y z
  let l := c-D/r
  let u := c+D/r
  have hr : 0 < r := by linarith [p.rp]
  have hd : 0 < D := by linarith [p.dp]
  have h0 : 0 < D/r := by positivity
  have h1 : 4*(D/r) ≤ η := by rw [← mul_div_assoc];exact p.low
  have hc : |c-1| ≤ D/r := pnCenterBd p
  have hal : a ≤ l := by unfold l;linarith [(abs_le.mp hc).1]
  have hub : u ≤ b := by unfold u;linarith [(abs_le.mp hc).2]
  have hlu : l ≤ u := by unfold l u;linarith
  have hl : l ∈ pnBand η := pnCore p ⟨le_rfl,hlu⟩
  have hu : u ∈ pnBand η := pnCore p ⟨hlu,le_rfl⟩
  have hleft := pnFirstBd V p hal (Set.Icc_subset_Icc ha.1 hl.2) (fun x hx =>
    le_trans (show D/r ≤ -(x-c) by have hh : x ≤ c-D/r := hx.2;linarith) (neg_le_abs _))
  have hright := pnFirstBd V p hub (Set.Icc_subset_Icc hu.1 hb.2) (fun x hx =>
    le_trans (show D/r ≤ x-c by have hh : c+D/r ≤ x := hx.1;linarith) (le_abs_self _))
  have hmid : ‖(∫ x in l..u, pnU y z x)-pnMain y z r‖ ≤ 104/(D*r) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add ?_ (pnCoreInt F y z hr hd)).trans_eq
        (show 8/(D*r)+96/(D*r) = 104/(D*r) by ring))
    have hi : IntervalIntegrable (fun x => fnE (pnQuad y z r x)) volume l u := by
      apply Continuous.intervalIntegrable
      unfold fnE pnQuad
      fun_prop
    rw [← intervalIntegral.integral_sub (pnInt y z p.high hl hu) hi]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=4*D^2*η^2) ?_).trans ?_
    · intro x hx
      rw [Set.uIoc_of_le hlu] at hx
      exact (fnEd _ _).trans (pnCoreBd p ⟨hx.1.le,hx.2⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hlu),show u-l = 2*D/r by unfold u l;ring]
    have hη : 0 ≤ η := by linarith
    have hs := pow_le_pow_left₀ (by positivity) p.small 2
    field_simp
    <;> nlinarith
  have hi {s t : ℝ} (hs : s ∈ pnBand η) (ht : t ∈ pnBand η) := pnInt y z p.high hs ht
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi ha hu) (hi hu hb),
    ← intervalIntegral.integral_add_adjacent_intervals (hi ha hl) (hi hl hu),
    show ∀ a b c d : ℂ, a+b+c-d = a+(b-d)+c by intros;ring]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hleft hmid)) hright).trans_eq (by ring))

private lemma pnLipschitz {y z r D η : ℝ} (p : pnData y z r D η) {a b : ℝ}
    (ha : a ∈ pnBand η) (hb : b ∈ pnBand η) :
    ‖pnU y z b-pnU y z a‖ ≤ 2*r^2*|b-a| := by
  have hd (t : ℝ) (ht : t ∈ pnBand η) :=
    (pnDer y z (by linarith [(pnLoc p.high ht).1] : 0 < t)
      (by linarith [(pnLoc p.high ht).2.2.1])).1.hasDerivWithinAt (s:=pnBand η)
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun x hx => (Real.norm_eq_abs _).trans_le (pnSlope p hx).1) ha hb
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact (fnEd _ _).trans h
private lemma pnInside {a b X η : ℝ} (hx : 0 < X) (ha : a/X ∈ pnBand η)
    (hb : b/X ∈ pnBand η) {x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    x/X ∈ pnBand η :=
  ⟨ha.1.trans (div_le_div_of_nonneg_right h1 hx.le),
    (div_le_div_of_nonneg_right h2 hx.le).trans hb.2⟩

set_option maxHeartbeats 1300000 in
private lemma pnEuler {y z r D η X : ℝ} (p : pnData y z r D η) (hx : 0 < X)
    {a b : ℕ} (hab : a ≤ b) (ha : (a:ℝ)/X ∈ pnBand η) (hb : (b:ℝ)/X ∈ pnBand η) :
    ‖(∑ n ∈ Icc a b, pnU y z ((n:ℝ)/X))-
      (X:ℂ)*(∫ x in (a:ℝ)/X..(b:ℝ)/X, pnU y z x)‖ ≤ 5*r^2 := by
  let f (x : ℝ) := pnU y z (x/X)
  have hi (i j : ℕ) (h1 : a ≤ i) (h2 : i ≤ j) (h3 : j ≤ b) :
      IntervalIntegrable f volume i j := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (Nat.cast_le.mpr h2)]
    exact (pnCont y z p.high).comp (continuous_id.div_const X).continuousOn
      (fun x hx' => pnInside hx ha hb ((Nat.cast_le.mpr h1).trans hx'.1)
        (hx'.2.trans (Nat.cast_le.mpr h3)))
  have hstep (j : ℕ) (hj : a ≤ j) (hj' : j < b) :
      ‖f (j+1)-∫ x in (j:ℝ)..((j+1:ℕ):ℝ), f x‖ ≤ 2*r^2/X := by
    have h0 : (j:ℝ) ≤ (j+1:ℕ) := by simp
    have he : (∫ _x in (j:ℝ)..((j+1:ℕ):ℝ), f (j+1)) = f (j+1) := by
      rw [intervalIntegral.integral_const,Nat.cast_succ,add_sub_cancel_left,one_smul]
    rw [← he,← intervalIntegral.integral_sub intervalIntegrable_const (hi j (j+1) hj (by omega) hj')]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=2*r^2/X) ?_).trans_eq
      (by rw [Nat.cast_succ,add_sub_cancel_left,abs_one,mul_one])
    intro x hx'
    rw [Set.uIoc_of_le h0] at hx'
    have h1 : (a:ℝ) ≤ x := (Nat.cast_le.mpr hj).trans hx'.1.le
    have h2 : x ≤ (j:ℝ)+1 := by simpa using hx'.2
    have h3 : (j:ℝ)+1 ≤ b := by exact_mod_cast hj'
    refine (pnLipschitz p (pnInside hx ha hb h1 (h2.trans h3))
      (pnInside hx ha hb (h1.trans h2) h3)).trans ?_
    rw [← sub_div,abs_div,abs_of_pos hx,abs_of_nonneg (sub_nonneg.mpr h2),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (by linarith [hx'.1])) hx.le
  have h (j : ℕ) (hj : a ≤ j) (hj' : j ≤ b) :
      ‖(∑ n ∈ Icc a j, f n)-(∫ x in (a:ℝ)..j, f x)‖ ≤ 1+((j:ℝ)-a)*(2*r^2/X) := by
    induction j, hj using Nat.le_induction with
    | base => simp [f,pnU,fnEn]
    | succ j hj ih =>
      have hI : Icc a (j+1) = insert (j+1) (Icc a j) := by
        ext;simp only [mem_insert,mem_Icc];omega
      rw [hI,sum_insert (by simp),← intervalIntegral.integral_add_adjacent_intervals
        (hi a j le_rfl hj (by omega)) (hi j (j+1) hj (by omega) hj'),
        show ∀ a b c d : ℂ, a+b-(c+d) = (b-c)+(a-d) by intros;ring]
      refine (norm_add_le _ _).trans ((add_le_add (ih (by omega)) (d:=2*r^2/X) ?_).trans_eq ?_)
      · simpa only [Nat.cast_succ] using hstep j hj hj'
      · push_cast;ring
  have he := h b hab le_rfl
  unfold f at he
  rw [intervalIntegral.integral_comp_div _ hx.ne',Complex.real_smul] at he
  have hb' : (b:ℝ) ≤ 2*X := (div_le_iff₀ hx).mp (by linarith [hb.2,p.high])
  refine he.trans ?_
  have h1 := mul_le_mul_of_nonneg_right (by linarith : (b:ℝ)-a ≤ 2*X)
    (by positivity : 0 ≤ 2*r^2/X)
  rw [show 2*X*(2*r^2/X) = 4*r^2 by field_simp <;> ring] at h1
  nlinarith [p.rp]

private lemma pnComp {y z r D η X : ℝ} (p : pnData y z r D η) (hx : 0 < X)
    (hs : r^4 ≤ 16*X) : 5*r^2 ≤ 80*X/(D*r) := by
  have hr : 0 < r := by linarith [p.rp]
  have hd : 0 < D := by linarith [p.dp]
  have h1 : D ≤ r := by
    have hh := (div_le_iff₀ hr).mp (p.low.trans p.high)
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith only [hs,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r^3)]

private lemma pnPart (V : pnSecond) {y z r D η X : ℝ} (p : pnData y z r D η) (hx : 0 < X)
    (hs : r^4 ≤ 16*X) {a b : ℕ} (hab : a ≤ b) (ha : (a:ℝ)/X ∈ pnBand η)
    (hb : (b:ℝ)/X ∈ pnBand η) :
    ‖∑ n ∈ Icc a b, pnU y z ((n:ℝ)/X)‖ ≤ 96*X/r := by
  have hr : 0 < r := by linarith [p.rp]
  have h1 := pnSecondBd V p (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hx.le)
    (Set.Icc_subset_Icc ha.1 hb.2)
  have h2 := (pnComp p hx hs).trans (div_le_div_of_nonneg_left (by positivity) hr
    (le_mul_of_one_le_left hr.le p.dp))
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add ((pnEuler p hx hab ha hb).trans h2)
    ?_).trans_eq (show 80*X/r+X*(16/r)=96*X/r by ring))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left h1 hx.le
private lemma pnLattice (F : fnF) (V : pnFirst) {y z r D η X : ℝ} (p : pnData y z r D η)
    (hx : 0 < X) (hs : r^4 ≤ 16*X) {a b : ℕ} (hab : a ≤ b)
    (ha : (a:ℝ)/X ∈ pnBand η) (hb : (b:ℝ)/X ∈ pnBand η)
    (ha' : (a:ℝ)/X ≤ 1-η/2) (hb' : 1+η/2 ≤ (b:ℝ)/X) :
    ‖(∑ n ∈ Icc a b, pnU y z ((n:ℝ)/X))-(X:ℂ)*pnMain y z r‖ ≤ 192*X/(D*r) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
    ((pnEuler p hx hab ha hb).trans (pnComp p hx hs)) ?_).trans_eq
    (show 80*X/(D*r)+X*(112/(D*r)) = 192*X/(D*r) by ring))
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left (pnStationary F V p ha hb ha' hb') hx.le
private lemma vnAbel {a b : ℕ} (hab : a ≤ b) (f g : ℕ → ℂ) {C D E : ℝ}
    (hc : 0 ≤ C) (he : 0 ≤ E)
    (hf : ∀ j, a ≤ j → j ≤ b → ‖∑ i ∈ Icc a j, f i‖ ≤ C)
    (hg : ‖g b‖ ≤ D) (hv : ∀ i, a ≤ i → i < b → ‖g i-g (i+1)‖ ≤ E) :
    ‖∑ i ∈ Icc a b, f i*g i‖ ≤ C*(D+((b:ℝ)-a)*E) := by
  let S (j : ℕ) := ∑ i ∈ Icc a j, f i
  let T (j : ℕ) := ∑ i ∈ Icc a j, f i*g i
  have hr (j : ℕ) (ha : a ≤ j) (hj : j ≤ b) :
      ‖T j-S j*g j‖ ≤ C*(((j:ℝ)-a)*E) := by
    induction j, ha using Nat.le_induction with
    | base => simp [T,S]
    | succ j h1 ih =>
      have hI : Icc a (j+1) = insert (j+1) (Icc a j) := by
        ext;simp only [mem_insert,mem_Icc];omega
      have hh : T (j+1)-S (j+1)*g (j+1) =
          (T j-S j*g j)+S j*(g j-g (j+1)) := by
        unfold T S
        rw [hI,sum_insert (by simp),sum_insert (by simp)];ring
      rw [hh]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Nat.cast_succ]
      exact (add_le_add (ih (by omega)) (mul_le_mul (hf j h1 (by omega))
        (hv j h1 hj) (norm_nonneg _) hc)).trans_eq (by ring)
  refine (norm_le_norm_sub_add (T b) (S b*g b)).trans ?_
  rw [norm_mul]
  exact (add_le_add (hr b hab le_rfl)
    (mul_le_mul (hf b hab le_rfl) hg (norm_nonneg _) hc)).trans_eq (by ring)

private def vnCoef (t : ℝ) := 1+(t:ℂ)*Complex.I
private def vnE (X t : ℝ) (m : ℕ) :=
    ntA t m*ntP (-t) X*((Real.sqrt m)⁻¹:ℝ)

private lemma vnDen {t : ℝ} (ht : 0 < t) : t ≤ ‖vnCoef t‖ := by
  have h := Complex.abs_im_le_norm (vnCoef t)
  simpa [vnCoef,abs_of_pos ht] using h

private lemma vnForm {X : ℝ} (hx : 0 < X) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    vnE X t m = ntP t ((m:ℝ)/X)*(Real.sqrt m:ℂ)/vnCoef t := by
  have h0 : (0:ℝ) < m := by positivity
  have he : (m:ℂ) ^ ((t:ℂ)*Complex.I) = ntP t m := by simpa using ntPow t h0
  have hh : ntP t ((m:ℝ)/X) = ntP t m*ntP (-t) X := by
    rw [ntP,ntP,ntP,← Complex.exp_add,Real.log_div h0.ne' hx.ne']
    congr 1;push_cast;ring
  have hm' : (m:ℂ)*(((Real.sqrt m)⁻¹:ℝ):ℂ) = (Real.sqrt m:ℂ) := by
    have hs : (m:ℝ)*(Real.sqrt m)⁻¹ = Real.sqrt m := by
      rw [← div_eq_mul_inv,div_eq_iff (by positivity),← sq,Real.sq_sqrt h0.le]
    exact_mod_cast hs
  rw [vnE,ntA,Complex.cpow_add _ _ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0),
    Complex.cpow_one,he,hh,vnCoef,div_mul_eq_mul_div,div_mul_eq_mul_div]
  congr 1
  linear_combination ntP t m*ntP (-t) X*hm'

private lemma vnInv {X : ℝ} (hx : 4 ≤ X) {m : ℕ} (hm : X/2 ≤ (m:ℝ)) :
    |(Real.sqrt m)⁻¹-(Real.sqrt (m+1:ℕ))⁻¹| ≤ 4/(X*Real.sqrt X) := by
  have h0 : 0 < X := by linarith
  have h1 : (0:ℝ) < m := by linarith
  have h2 : Real.sqrt m ≤ Real.sqrt (m+1:ℕ) := Real.sqrt_le_sqrt (by simp)
  have h3 := Real.sq_sqrt h1.le
  have h4 := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (m+1))
  rw [Nat.cast_succ] at h2 h4 ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (by positivity) h2)),
    inv_sub_inv (by positivity) (by positivity)]
  have hs : Real.sqrt ((m:ℝ)+1)-Real.sqrt m ≤ 2/Real.sqrt X := by
    refine le_trans ?_ (ynRoot hx hm)
    rw [← one_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt ((m:ℝ)+1)-Real.sqrt m)]
  have hh : X/2 ≤ Real.sqrt m*Real.sqrt ((m:ℝ)+1) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (m:ℝ))]
  exact (div_le_div₀ (by positivity) hs (by positivity) hh).trans_eq (by field_simp <;> ring)

set_option maxHeartbeats 1000000 in
private lemma vnErr {X t : ℝ} (hx : 4 ≤ X) (ht : 0 < t) (ht' : t ≤ 2*Real.sqrt X)
    {m : ℕ} (hm : X/2 ≤ (m:ℝ)) (hm' : (m:ℝ)+1 ≤ 2*X) :
    ‖ynF X t (m+1) - (vnE X t (m+1)-vnE X t m)‖ ≤ 40/(t*Real.sqrt X) := by
  have h0 : 0 < X := by linarith
  have h1 : (0:ℝ) < m := by linarith
  have h2 : X/2 ≤ ((m+1:ℕ):ℝ) := by push_cast;linarith
  have hh : ntP t (((m+1:ℕ):ℝ)/X) = ntP t (m+1:ℕ)*ntP (-t) X := by
    rw [ntP,ntP,ntP,← Complex.exp_add,Real.log_div (by positivity) h0.ne']
    congr 1;push_cast;ring
  have hs := ntStep hx t (m+1) h2
  rw [Nat.add_sub_cancel,abs_of_pos ht] at hs
  have he : ynF X t (m+1) - (vnE X t (m+1)-vnE X t m) =
      (ntP t (m+1:ℕ)-(ntA t (m+1)-ntA t m))*ntP (-t) X*((Real.sqrt (m+1:ℕ))⁻¹:ℝ) +
      ntA t m*ntP (-t) X*(((Real.sqrt m)⁻¹-(Real.sqrt (m+1:ℕ))⁻¹:ℝ):ℂ) := by
    rw [ynF,hh,vnE,vnE,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,ntPn,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (m+1:ℕ))⁻¹)]
  refine (add_le_add (mul_le_mul hs (ynRoot hx h2) (by positivity) (by positivity))
    (mul_le_mul (ynA (X:=X) ht m (by exact_mod_cast h1) (by linarith)) (vnInv hx hm)
      (abs_nonneg _) (by positivity))).trans ?_
  have h3 := pow_le_pow_left₀ ht.le ht' 2
  rw [mul_pow,Real.sq_sqrt h0.le] at h3
  field_simp
  <;> linarith

private def vnH (N : ℕ) (X η t : ℝ) (n : ℕ) :=
    ∑ m ∈ (ynI N X η).filter (fun m => n+m ≤ N), ynF X t m
private def vnR (N : ℕ) (X η t : ℝ) (n : ℕ) :=
    vnH N X η t n - vnE X t (N-n)
private lemma vnRef {N : ℕ} {X η : ℝ} (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X)
    (he : η ≤ 1/5) {n : ℕ} (hn : n ∈ ynI N X η) :
    N-n ∈ ynI N X η := by
  obtain ⟨hn',ha,hb⟩ := mem_filter.mp hn
  have hle := (mem_Icc.mp hn').2
  have h1 : n < N := by exact_mod_cast (show (n:ℝ) < N by nlinarith)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [Nat.cast_sub hle]
  constructor <;> linarith

private lemma vnDelta {N : ℕ} {X η t : ℝ} (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X)
    (he : η ≤ 1/5) (ht : 0 < t) (ht' : t ≤ 2*Real.sqrt X)
    {n : ℕ} (hn : n ∈ ynI N X η) (hn' : n+1 ∈ ynI N X η) :
    ‖vnR N X η t n-vnR N X η t (n+1)‖ ≤ 40/(t*Real.sqrt X) := by
  have h1 := vnRef hx hN he hn
  have h2 := vnRef hx hN he hn'
  have h3 := (mem_Icc.mp (mem_filter.mp hn').1).2
  have h4 : N-n = N-(n+1)+1 := by omega
  have hh : vnH N X η t n = ynF X t (N-n)+vnH N X η t (n+1) := by
    have hh' : (ynI N X η).filter (fun m => n+m ≤ N) =
        insert (N-n) ((ynI N X η).filter (fun m => n+1+m ≤ N)) := by
      ext m
      simp only [mem_filter,mem_insert]
      constructor
      · intro h
        exact or_iff_not_imp_left.mpr fun h' => ⟨h.1,by omega⟩
      rintro (rfl|h)
      · exact ⟨h1,by omega⟩
      exact ⟨h.1,by omega⟩
    rw [vnH,vnH,hh',sum_insert (by simp only [mem_filter];intro h;omega)]
  have h5 := (ynBand hx (by linarith) h1).2
  rw [h4,Nat.cast_succ] at h5
  rw [vnR,vnR,hh,h4,show ∀ a b c d : ℂ, a+b-c-(b-d) = a-(c-d) by intros;ring]
  exact vnErr hx ht ht' (ynBand hx (by linarith) h2).1 h5

private lemma vnRbd {N : ℕ} {X η t : ℝ} (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X)
    (he : η ≤ 1/5) (ht : 0 < t) (ht' : t ≤ 2*Real.sqrt X)
    {n : ℕ} (hn : n ∈ ynI N X η) :
    ‖vnR N X η t n‖ ≤ 154*Real.sqrt X/t := by
  have h0 : 0 < X := by linarith
  have hm := vnRef hx hN he hn
  have hh : ‖vnH N X η t n‖ ≤ 152*Real.sqrt X/t := by
    obtain ⟨a,b,ha,hb,hab,h⟩ := ynRange (N:=N) (n:=n) (X:=X) (η:=η)
      ⟨N-n,mem_filter.mpr ⟨hm,by have := (mem_Icc.mp (mem_filter.mp hn).1).2;omega⟩⟩
    rw [vnH,h]
    exact ynWt hx ht (by linarith [Real.sqrt_nonneg X]) (ynBand hx (by linarith) ha).1 hab
      (ynBand hx (by linarith) hb).2
  refine (norm_sub_le _ _).trans ((add_le_add hh ?_).trans_eq
    (show 152*Real.sqrt X/t+2*Real.sqrt X/t = 154*Real.sqrt X/t by ring))
  rw [vnForm h0 t (mem_Icc.mp (mem_filter.mp hm).1).1,norm_div,norm_mul,ntPn,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_div₀ (by positivity) ?_ ht (vnDen ht)
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt h0.le]
  exact ⟨by positivity,by linarith [(ynBand hx (by linarith) hm).2]⟩
private lemma vnIcc {N a b n : ℕ} {X η : ℝ}
    (ha : a ∈ ynI N X η) (hb : b ∈ ynI N X η) (h1 : a ≤ n) (h2 : n ≤ b) :
    n ∈ ynI N X η := by
  simp only [ynI,mem_filter,mem_Icc] at ha hb ⊢
  exact ⟨⟨ha.1.1.trans h1,h2.trans hb.1.2⟩,ha.2.1.trans (Nat.cast_le.mpr h1),
    (Nat.cast_le.mpr h2).trans hb.2.2⟩

private def znPhase (y z : ℝ) := y*Real.log (2*y/(y+z))+z*Real.log (2*z/(y+z))-3*Real.pi/4
private def znH (y z : ℝ) :=
  ((2*Real.sqrt (2*Real.pi)*(y+z)^(-3/2:ℝ):ℝ):ℂ) *
  Complex.exp (Complex.I * (znPhase y z : ℂ))

private lemma pnRange {N : ℕ} {X η : ℝ} (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X)
    (he : η ≤ 1/5) (hp : 2 ≤ X*η) :
    ∃ a b : ℕ, a ∈ ynI N X η ∧ b ∈ ynI N X η ∧ a ≤ b ∧ ynI N X η = Icc a b ∧
      (a:ℝ)/X ≤ 1-η/2 ∧ 1+η/2 ≤ (b:ℝ)/X := by
  let a := ⌈X*(1-η)⌉₊
  let b := ⌊X*(1+η)⌋₊
  have h0 : 0 < X := by linarith
  have hh : 0 < η := by by_contra! ht;nlinarith
  have ha : X*(1-η) ≤ (a:ℝ) := Nat.le_ceil _
  have ha' : (a:ℝ) < X*(1-η)+1 := Nat.ceil_lt_add_one (by nlinarith)
  have hb : (b:ℝ) ≤ X*(1+η) := Nat.floor_le (by positivity)
  have hb' : X*(1+η) < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hab : a ≤ b := by exact_mod_cast (show (a:ℝ) ≤ b by linarith)
  have h1 : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ a by nlinarith)
  have h2 : b ≤ N := by exact_mod_cast (show (b:ℝ) ≤ N by nlinarith)
  have heq : ynI N X η = Icc a b := by
    ext i
    simp only [ynI,mem_filter,mem_Icc]
    constructor
    · intro hi
      exact ⟨Nat.ceil_le.mpr hi.2.1,Nat.le_floor hi.2.2⟩
    intro hi
    exact ⟨⟨by omega,by omega⟩,ha.trans (Nat.cast_le.mpr hi.1),(Nat.cast_le.mpr hi.2).trans hb⟩
  refine ⟨a,b,by rw [heq];exact left_mem_Icc.mpr hab,by rw [heq];exact right_mem_Icc.mpr hab,
    hab,heq,(div_le_iff₀ h0).mpr (by linarith),(le_div_iff₀ h0).mpr (by linarith)⟩
private lemma pnMem {N n : ℕ} {X η : ℝ} (hx : 0 < X) (hn : n ∈ ynI N X η) :
    (n:ℝ)/X ∈ pnBand η := by
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hn
  exact ⟨(le_div_iff₀ hx).mpr (by linarith),(div_le_iff₀ hx).mpr (by linarith)⟩
private def pnW (N n : ℕ) := Real.sqrt (N-n:ℕ)/Real.sqrt n
private lemma pnWmono {N a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : pnW N b ≤ pnW N a := by
  exact div_le_div₀ (by positivity) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
    (by positivity) (Real.sqrt_le_sqrt (Nat.cast_le.mpr hab))
private lemma pnWbd {N n : ℕ} {X η : ℝ} (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X)
    (he : η ≤ 1/5) (hn : n ∈ ynI N X η) : |pnW N n-1| ≤ 4*η := by
  obtain ⟨hn',h1,h2⟩ := mem_filter.mp hn
  have h0 : 0 < X := by linarith
  have h3 : X/2 ≤ (n:ℝ) := by nlinarith
  have h4 : (0:ℝ) < n := by linarith
  have h5 : 0 ≤ η := by by_contra! h;nlinarith
  have h6 : |pnW N n^2-1| ≤ 4*η := by
    rw [pnW,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt h4.le,
      Nat.cast_sub (mem_Icc.mp hn').2,div_sub_one h4.ne',abs_div,abs_of_pos h4,
      div_le_iff₀ h4,abs_le]
    constructor <;> nlinarith
  have hw : 0 ≤ pnW N n := by unfold pnW;positivity
  rw [show (pnW N n)^2-1 = (pnW N n-1)*(pnW N n+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ pnW N n+1)] at h6
  nlinarith [abs_nonneg (pnW N n-1)]

private lemma pnEta {y z r D η : ℝ} (p : pnData y z r D η) :
    0 < η ∧ η ≤ 1/D ∧ D ≤ r := by
  have hr : 0 < r := by linarith [p.rp]
  have hd : 0 < D := by linarith [p.dp]
  have he := lt_of_lt_of_le (by positivity : 0 < 4*D/r) p.low
  have h1 := (div_le_iff₀ hr).mp (p.low.trans p.high)
  have h2 := mul_le_mul_of_nonneg_right (by nlinarith [p.dp] : D ≤ D^2) he.le
  exact ⟨he,(le_div_iff₀ hd).mpr (by linarith [p.small]),by linarith⟩
private lemma pnWeight (V : pnSecond) {y z r D η X : ℝ} (p : pnData y z r D η)
    {N a b : ℕ} (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X) (hs : r^4 ≤ 16*X)
    (ha : a ∈ ynI N X η) (hb : b ∈ ynI N X η) (hab : a ≤ b) :
    ‖(∑ n ∈ Icc a b, pnU y z ((n:ℝ)/X)*(pnW N n:ℂ))-
      ∑ n ∈ Icc a b, pnU y z ((n:ℝ)/X)‖ ≤ 1152*X/(D*r) := by
  let f (n : ℕ) := pnU y z ((n:ℝ)/X)
  let w (n : ℕ) := max 0 (pnW N n-pnW N b)
  have hx0 : 0 < X := by linarith
  have hr : 0 < r := by linarith [p.rp]
  have hd : 0 < D := by linarith [p.dp]
  have ha0 : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
  have hm (i : ℕ) (hi : a ≤ i) : w (i+1) ≤ w i :=
    max_le_max le_rfl (sub_le_sub_right (pnWmono (ha0.trans_le hi) (Nat.le_succ i)) _)
  have hh (j : ℕ) (hj : a ≤ j) (hj' : j ≤ b) : ‖∑ i ∈ Icc a j, f i‖ ≤ 96*X/r :=
    pnPart V p hx0 hs hj (pnMem hx0 ha) (pnMem hx0 (vnIcc ha hb hj hj'))
  have h1 := pnWbd hx hN p.high ha
  have h2 := pnWbd hx hN p.high hb
  have h3 : w a ≤ 8/D := by
    unfold w
    apply max_le (by positivity)
    rw [div_eq_mul_one_div (8:ℝ) D]
    linarith [(abs_le.mp h1).2,(abs_le.mp h2).1,(pnEta p).2.1]
  have h4 : |pnW N b-1| ≤ 4/D := by rw [div_eq_mul_one_div (4:ℝ) D];linarith [(pnEta p).2.1]
  have he : (∑ n ∈ Icc a b, f n*(pnW N n:ℂ))-(∑ n ∈ Icc a b, f n) =
      (∑ n ∈ Icc a b, f n*(w n:ℂ))+(∑ n ∈ Icc a b, f n)*((pnW N b-1:ℝ):ℂ) := by
    rw [← sum_sub_distrib,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h5,h6⟩ := mem_Icc.mp hn
    unfold w
    rw [max_eq_right (sub_nonneg.mpr (pnWmono (ha0.trans_le h5) h6))]
    push_cast;ring
  change ‖(∑ n ∈ Icc a b, f n*(pnW N n:ℂ))-(∑ n ∈ Icc a b, f n)‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add ((ynWeighted hab w f (fun _ => le_max_left _ _) hm (by positivity) hh).trans
    (mul_le_mul_of_nonneg_left h3 (by positivity)))
    (mul_le_mul (hh b hab le_rfl) h4 (abs_nonneg _) (by positivity))).trans_eq (by ring)

private lemma pnRemSum {X y t η : ℝ} {N a b : ℕ}
    (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X) (he : η ≤ 1/5)
    (hy : 0 < y) (hy' : y ≤ 2*Real.sqrt X) (ht : 0 < t) (ht' : t ≤ 2*Real.sqrt X)
    (ha : a ∈ ynI N X η) (hb : b ∈ ynI N X η) (hab : a ≤ b) :
    ‖∑ n ∈ Icc a b, ynF X y n * vnR N X η t n‖ ≤
      35568*X/(y*t) := by
  have h0 : 0 < X := by linarith
  have ha' := (ynBand hx (by linarith) ha).1
  have hb' := (ynBand hx (by linarith) hb).2
  refine (vnAbel hab _ _ (by positivity : 0 ≤ 152*Real.sqrt X/y)
    (by positivity : 0 ≤ 40/(t*Real.sqrt X)) (fun k hk hk' =>
      ynWt hx hy (by linarith [Real.sqrt_nonneg X])
        ha' hk ((Nat.cast_le.mpr hk').trans hb'))
    (vnRbd hx hN he ht ht' hb) (fun i hi hi' => vnDelta hx hN he ht ht'
      (vnIcc ha hb hi hi'.le) (vnIcc ha hb (by omega) hi'))).trans ?_
  have hs : ((b:ℝ)-a)*(40/(t*Real.sqrt X)) ≤ 80*Real.sqrt X/t := by
    refine (mul_le_mul_of_nonneg_right (by linarith : (b:ℝ)-a ≤ 2*X) (by positivity)).trans_eq ?_
    field_simp
    <;> rw [Real.sq_sqrt h0.le]
    <;> ring
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (by positivity : 0 ≤ 152*Real.sqrt X/y)).trans_eq ?_
  field_simp
  <;> ring_nf
  <;> rw [Real.sq_sqrt h0.le]

private def pnK (N : ℕ) (X η y z : ℝ) :=
    ∑ n ∈ ynI N X η, ∑ m ∈ ynI N X η, if n+m ≤ N then ynF X y n*ynF X z m else 0
private lemma pnTerm {N n : ℕ} {X η : ℝ} (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X)
    (he : η ≤ 1/5) (hn : n ∈ ynI N X η) (y z : ℝ) :
    ynF X y n * vnE X z (N-n) =
      pnU y z ((n:ℝ)/X)*(pnW N n:ℂ)/vnCoef z := by
  have h0 : 0 < X := by linarith
  have hm := vnRef hx hN he hn
  have hs : ((N-n:ℕ):ℝ)/X = 2-(n:ℝ)/X := by
    rw [Nat.cast_sub (mem_Icc.mp (mem_filter.mp hn).1).2,hN];field_simp
  have h1 : pnU y z ((n:ℝ)/X) = ntP y ((n:ℝ)/X)*ntP z (((N-n:ℕ):ℝ)/X) := by
    rw [hs,pnU,pnG,fnE,ntP,ntP,← Complex.exp_add];push_cast;congr 1;ring
  rw [vnForm h0 z (mem_Icc.mp (mem_filter.mp hm).1).1,ynF,h1,pnW,Complex.ofReal_div]
  ring
private lemma pnSplit {N a b : ℕ} {X η : ℝ} (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X)
    (he : η ≤ 1/5) (hi : ynI N X η = Icc a b) (y z : ℝ) :
    pnK N X η y z =
      (∑ n ∈ Icc a b, ynF X y n*vnR N X η z n) +
      (∑ n ∈ Icc a b, pnU y z ((n:ℝ)/X)*(pnW N n:ℂ))/vnCoef z := by
  rw [pnK,← hi,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter,← mul_sum,← pnTerm hx hN he hn,vnR,← mul_add,sub_add_cancel]
  rfl

private lemma fnRot :
    fnE (-3*Real.pi/4) = -((Real.sqrt 2:ℝ):ℂ)/2*(1+Complex.I) := by
  rw [fnE,mul_comm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    show -3*Real.pi/4 = -(Real.pi-Real.pi/4) by ring,
    Real.cos_neg,Real.sin_neg,Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_four,Real.sin_pi_div_four]
  push_cast;ring

private lemma pnIdent {y z r : ℝ} (hy : 0 < y) (hz : 0 < z) (hr : 0 < r)
    (hs : y+z = r^2) :
    znH y z = pnMain y z r*(-2*Complex.I/(r:ℂ)^2) := by
  have he : 2-pnCenter y z = 2*z/(y+z) := by unfold pnCenter;field_simp;ring
  have h1 : znPhase y z = pnG y z (pnCenter y z)+ -3*Real.pi/4 := by
    rw [pnG,he,pnCenter,znPhase];ring
  have h2 : (y+z)^(-3/2:ℝ) = (r^3)⁻¹ := by
    rw [hs,neg_div,Real.rpow_neg (by positivity),← Real.rpow_natCast_mul hr.le]
    norm_num
  have h3 : fnE (znPhase y z) = fnE (pnG y z (pnCenter y z))*fnE (-3*Real.pi/4) := by
    rw [h1,fnE,fnE,fnE,← Complex.exp_add,Complex.ofReal_add,mul_add]
  have h4 : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  change ((2*Real.sqrt (2*Real.pi)*(y+z)^(-3/2:ℝ):ℝ):ℂ)*fnE (znPhase y z) = _
  rw [h3,fnRot,h2,Real.sqrt_mul (by norm_num),pnMain]
  push_cast
  field_simp
  <;> ring_nf
  <;> simp only [h4,Complex.I_sq]
  <;> ring

private lemma pnBounds {y z r D η : ℝ} (p : pnData y z r D η) :
    r^2/4 ≤ y ∧ r^2/4 ≤ z ∧ 2+|y-z| ≤ 3*r^2/D := by
  have hr : 0 < r := by linarith [p.rp]
  have hd : 0 < D := by linarith [p.dp]
  have hh := (div_le_iff₀ hr).mp (p.low.trans p.high)
  have hs := p.sum
  have h1 := abs_le.mp p.near
  have h2 := mul_le_mul_of_nonneg_right hh hr.le
  refine ⟨by linarith,by linarith,?_⟩
  have h3 := (div_le_iff₀ hr).mp (p.low.trans (pnEta p).2.1)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd] at h3
  rw [le_div_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_right p.near hd.le,
    mul_le_mul_of_nonneg_right h3 hr.le,(pnEta p).2.2,p.rp,sq_nonneg (r-1)]

private lemma pnCorrection {y z r D η : ℝ} (p : pnData y z r D η) :
    ‖pnMain y z r/vnCoef z-znH y z‖ ≤ 48/(D*r^3) := by
  have hr : 0 < r := by linarith [p.rp]
  have hd : 0 < D := by linarith [p.dp]
  have hz := p.zp
  have h1 : ‖pnMain y z r‖ ≤ 4/r := by
    rw [pnMain,norm_mul,norm_mul,fnEn,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < Real.sqrt Real.pi/r)]
    have h2 : ‖1-Complex.I‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_;norm_num
    exact (mul_le_mul (div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr
      ⟨by norm_num,by linarith [Real.pi_le_four]⟩ : Real.sqrt Real.pi ≤ 2) hr.le)
      h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz' := norm_pos_iff.mp (hz.trans_le (vnDen hz))
  have h2 : (r:ℂ)^2 = y+ (z:ℂ) := by exact_mod_cast p.sum.symm
  have he : pnMain y z r/vnCoef z-znH y z =
      pnMain y z r*((((y-z:ℝ):ℂ)+2*Complex.I)/((r:ℂ)^2*vnCoef z)) := by
    rw [pnIdent p.yp hz hr p.sum]
    field_simp
    rw [vnCoef,h2,Complex.ofReal_sub]
    ring_nf
    <;> simp only [Complex.I_sq]
    <;> ring
  rw [he,norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hh : ‖((y-z:ℝ):ℂ)+2*Complex.I‖ ≤ 3*r^2/D := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,add_comm]
    exact (pnBounds p).2.2
  exact (mul_le_mul h1 (div_le_div₀ (by positivity) hh (by positivity : 0 < r^2*(r^2/4))
    (mul_le_mul_of_nonneg_left ((pnBounds p).2.1.trans (vnDen hz)) (sq_nonneg _)))
    (by positivity) (by positivity)).trans_eq (by field_simp <;> ring)

set_option maxHeartbeats 1500000 in
private lemma pnPair (F : fnF) (V : pnFirst) (U : pnSecond) {y z r D η X : ℝ}
    (p : pnData y z r D η) {N : ℕ} (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X)
    (hp : 2 ≤ X*η) (hy : y ≤ 2*Real.sqrt X) (hz : z ≤ 2*Real.sqrt X) :
    ‖pnK N X η y z-(X:ℂ)*znH y z‖ ≤ 574512*X/(D*r^3) := by
  have hr : 0 < r := by linarith [p.rp]
  have hd : 0 < D := by linarith [p.dp]
  have hx0 : 0 < X := by linarith
  have hy0 := p.yp
  have hz0 := p.zp
  have hs : r^4 ≤ 16*X := by
    have h := pow_le_pow_left₀ (sq_nonneg _) (by linarith [p.sum] : r^2 ≤ 4*Real.sqrt X) 2
    rw [mul_pow,Real.sq_sqrt hx0.le] at h
    linarith
  obtain ⟨a,b,ha,hb,hab,hi,ha',hb'⟩ := pnRange hx hN p.high hp
  let W := ∑ n ∈ Icc a b, pnU y z ((n:ℝ)/X)*(pnW N n:ℂ)
  have hW : ‖W-(X:ℂ)*pnMain y z r‖ ≤ 1344*X/(D*r) := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
      (pnWeight U p hx hN hs ha hb hab)
      (pnLattice F V p hx0 hs hab (pnMem hx0 ha) (pnMem hx0 hb) ha' hb')).trans_eq (by ring))
  have hW' : ‖W/vnCoef z-(X:ℂ)*(pnMain y z r/vnCoef z)‖ ≤ 5376*X/(D*r^3) := by
    rw [← mul_div_assoc,← sub_div,norm_div]
    exact (div_le_div₀ (by positivity) hW (by positivity : 0 < r^2/4)
      ((pnBounds p).2.1.trans (vnDen hz0))).trans_eq (by field_simp <;> ring)
  have hM : ‖(X:ℂ)*(pnMain y z r/vnCoef z)-(X:ℂ)*znH y z‖ ≤ 48*X/(D*r^3) := by
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
    exact (mul_le_mul_of_nonneg_left (pnCorrection p) hx0.le).trans_eq (by ring)
  have hR : 35568*X/(y*z) ≤ 569088*X/(D*r^3) := by
    have hh := mul_le_mul (pnBounds p).1 (pnBounds p).2.1 (by positivity) hy0.le
    have hh' : D*r^3/16 ≤ y*z := by
      linarith only [hh,mul_le_mul_of_nonneg_right (pnEta p).2.2 (by positivity : 0 ≤ r^3)]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hh').trans_eq (by ring)
  rw [pnSplit hx hN p.high hi,add_sub_assoc]
  exact (norm_add_le _ _).trans ((add_le_add ((pnRemSum hx hN p.high hy0 hy hz0 hz ha hb hab).trans hR)
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hW' hM))).trans_eq (by ring))

private def pnBlock (N : ℕ) (X η : ℝ) (Γ : Finset ℝ) (s u : ℝ → ℝ → ℝ) (a b : ℝ) :=
    ∑ y ∈ znJ Γ a b, ∑ z ∈ znJ Γ a b,
      ((znM y*znM z:ℕ):ℝ)*‖pnK N X η (y+s y z) (z+u y z)-(X:ℂ)*znH (y+s y z) (z+u y z)‖

set_option maxHeartbeats 1200000 in
private lemma pnOne (F : fnF) (V : pnFirst) (U : pnSecond) (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {N : ℕ} {X η a b : ℝ}
    (hN : (N:ℝ) = 2*X) (hLg : 2 ≤ Real.log N)
    (hlo : 4*Real.log N^6 ≤ η*Real.sqrt a) (hhi : (Real.log N^6)^2*η ≤ 1)
    (s u : ℝ → ℝ → ℝ) (hsu : ∀ y z, |s y z| ≤ Real.pi/Real.log X ∧ |u y z| ≤ Real.pi/Real.log X)
    (hx : 4 ≤ X) (hl : 4 ≤ Real.log X)
    (he0 : 0 < η) (he : η ≤ 1/5) (hp : 2 ≤ X*η)
    (ha : 10 ≤ a) (hla : 12 ≤ Real.log a) (hab : a ≤ b) (hb : b ≤ N)
    (hb' : b+1 ≤ 2*Real.sqrt X) (hs : b-a ≤ Real.log N^2*Real.sqrt a)
    (hg : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    pnBlock N X η Γ s u a b ≤ 2298048*X/Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < X := by linarith
  have hn := (Real.log_le_log ha0 (hab.trans hb))
  have hL : 0 < Real.log N := by linarith
  have hZ := ynMass Z rh Γ ha hla hab hb hs hg
  have hcnt : 0 ≤ znCnt Γ a b := by unfold znCnt; positivity
  calc
    _ ≤ ∑ y ∈ znJ Γ a b, ∑ z ∈ znJ Γ a b,
        (znM y:ℝ)*znM z*(574512*X/(Real.log N^6*(Real.sqrt a)^3)) := by
      refine sum_le_sum fun y hy => sum_le_sum fun z hz => ?_
      have h1 := (mem_filter.mp hy).2
      have h2 := (mem_filter.mp hz).2
      rw [Nat.cast_mul]
      have hpi : Real.pi/Real.log X ≤ 1 := by
        rw [div_le_iff₀ (by linarith)];linarith [Real.pi_le_four]
      have h3 := abs_le.mp ((hsu y z).1.trans hpi)
      have h4 := abs_le.mp ((hsu y z).2.trans hpi)
      let Y := y+s y z
      let Z' := z+u y z
      let r := Real.sqrt (Y+Z')
      have hy : a-1 ≤ Y := by unfold Y;linarith [h1.1]
      have hz : a-1 ≤ Z' := by unfold Z';linarith [h2.1]
      have hy' : Y ≤ b+1 := by unfold Y;linarith [h1.2]
      have hz' : Z' ≤ b+1 := by unfold Z';linarith [h2.2]
      have hr : Real.sqrt a ≤ r := Real.sqrt_le_sqrt (by linarith)
      have hr1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr (by linarith)
      have hr0 : 0 < r := by linarith
      have hnear : |Y-Z'| ≤ Real.log N^6*r := by
        have hh : Real.log N^2+2 ≤ Real.log N^6 := by
          have h4' := pow_le_pow_left₀ (by norm_num) hLg 4
          nlinarith [mul_le_mul_of_nonneg_right h4' (sq_nonneg (Real.log N))]
        refine le_trans ?_ (mul_le_mul hh hr (by positivity) (by positivity))
        rw [abs_le];constructor <;> linarith
      have pp : pnData Y Z' r (Real.log N^6) η :=
        ⟨by linarith,by linarith,by linarith,one_le_pow₀ (by linarith),
          (Real.sq_sqrt (by linarith : 0 ≤ Y+Z')).symm,hnear,
          (div_le_iff₀ hr0).mpr (hlo.trans (mul_le_mul_of_nonneg_left hr he0.le)),he,hhi⟩
      exact mul_le_mul_of_nonneg_left ((pnPair F V U pp hx hN hp (hy'.trans hb') (hz'.trans hb')).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 3) (by positivity)))) (by positivity)
    _ = (znCnt Γ a b)^2*(574512*X/(Real.log N^6*(Real.sqrt a)^3)) := by
      simp only [← sum_mul,← mul_sum,znCnt,sq]
    _ ≤ (2*Real.log N^3*Real.sqrt a)^2*(574512*X/(Real.log N^6*(Real.sqrt a)^3)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcnt hZ 2) (by positivity)
    _ = _ := by
      rw [mul_pow,show Real.sqrt a^3 = Real.sqrt a^2*Real.sqrt a by ring,Real.sq_sqrt ha0.le]
      field_simp
      <;> ring



private lemma fnSum {W : ℕ} {L A : ℝ} {t : ℕ → ℝ} (hL : 1 ≤ L)
    (hw : 0 < W) (ht : t 0 = A) (ha : 10 ≤ A) (hp : L^9 ≤ Real.sqrt A)
    (hlog : Real.log (t W) ≤ L)
    (hstep : ∀ i < W, t i < t (i+1) ∧ t (i+1) = min (t W) (t i + L^2*Real.sqrt (t i)))
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ W → t i ≤ t j) :
    (∑ i ∈ range W, 898*L^3/Real.sqrt (t i)) ≤ 2694*L^2 := by
  have hL0 : 0 < L := by linarith
  have hlow (i : ℕ) (hi : i ≤ W) : A ≤ t i := ht ▸ hmono 0 i (Nat.zero_le i) hi
  have hsmall (i : ℕ) (hi : i ≤ W) :
      L^2 ≤ Real.sqrt (t i) :=
    ((pow_le_pow_right₀ hL (by decide : 2 ≤ 9)).trans hp).trans (Real.sqrt_le_sqrt (hlow i hi))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have hh : (∑ i ∈ range m, 898*L^3/Real.sqrt (t i)) ≤
      ∑ i ∈ range m, 1796*L*(Real.log (t (i+1))-Real.log (t i)) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have h0 : i < m+1 := by omega
    have h1 := hlow i h0.le
    have h2 : t (i+1) < t (m+1) :=
      (hmono (i+1) m hi' (by omega)).trans_lt (hstep m (by omega)).1
    have h5 := (hstep i h0).2
    have hu : t i + L^2*Real.sqrt (t i) ≤ t (m+1) := by
      by_contra! h
      rw [min_eq_left h.le] at h5
      exact h2.ne h5
    rw [min_eq_right hu] at h5
    have h3 : 0 < t i := by linarith
    have h4 : 0 < t (i+1) := h3.trans (hstep i h0).1
    have h6 : t (i+1) ≤ 2*t i := by
      nlinarith only [h5,Real.sq_sqrt h3.le,
        mul_le_mul_of_nonneg_right (hsmall i h0.le) (Real.sqrt_nonneg (t i))]
    have h7 : L^2/(2*Real.sqrt (t i)) ≤ Real.log (t (i+1))-Real.log (t i) := by
      rw [← Real.log_div h4.ne' h3.ne']
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos h4 h3))
      rw [inv_div,one_sub_div h4.ne',show t (i+1)-t i = L^2*Real.sqrt (t i) by linarith]
      refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) h4 h6)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [congrArg (fun x => L^2*x) (Real.sq_sqrt h3.le)]
    exact le_trans (le_of_eq (by field_simp <;> ring))
      (mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 1796*L))
  rw [← mul_sum,sum_range_sub (fun i => Real.log (t i)),ht] at hh
  have h1 := hlow m (by omega)
  have h2 := Real.log_le_log (by linarith : 0 < t m) (hstep m (by omega)).1.le
  have h3 := mul_le_mul_of_nonneg_left (show Real.log (t m)-Real.log A ≤ L by
    linarith [Real.log_nonneg (by linarith : 1 ≤ A)]) (by positivity : 0 ≤ 1796*L)
  have h4 : 898*L^3/Real.sqrt (t m) ≤ 898*L^2 := by
    have h5 : L ≤ Real.sqrt (t m) := le_trans (by nlinarith) (hsmall m (by omega))
    exact (div_le_div_of_nonneg_left (by positivity) hL0 h5).trans_eq (by field_simp)
  rw [sum_range_succ];linarith

set_option maxHeartbeats 1800000 in
private lemma pnFinish (Z : znZ) (F : fnF) (V : pnFirst) (U : pnSecond) (rh : RiemannHypothesis) {N : ℕ} {A X η ε : ℝ}
    (hn : 100 ≤ N) (hx' : X = N/2) (ha' : A = (N:ℝ)^(1/4:ℝ))
    (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hc : A+10 ≤ Real.sqrt N/4)
    (hx : 4 ≤ X) (hl : 4 ≤ Real.log X) (hL : 2 ≤ Real.log N) (he0 : 0 < η)
    (he : η ≤ 1/5) (hp : 2 ≤ X*η) (hu : 4000000 ≤ ε*Real.log N)
    (hlo : 4*Real.log N^6 ≤ η*Real.sqrt A) (hhi : (Real.log N^6)^2*η ≤ 1)
    (hpow : Real.log N^9 ≤ Real.sqrt A)
    (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ) (hw : 0 < W) (ht : t 0 = A)
    (hstep : ∀ i < W, t i < t (i+1) ∧ t (i+1) = min (t W) (t i + Real.log N^2*Real.sqrt (t i)))
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ t W ∧ 0 < znM y)
    (hm : (∑ y ∈ Γ, znM y) ≤ ⌊Real.sqrt (X*(1-η))/4⌋₊)
    (s u : ℝ → ℝ → ℝ) (hsu : ∀ y z, |s y z| ≤ Real.pi/Real.log X ∧ |u y z| ≤ Real.pi/Real.log X) :
    (∑ i ∈ range W, pnBlock N X η Γ s u (t i) (t (i+1))) ≤ ε*(N:ℝ) := by
  have h0 : 0 < X := by linarith
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ W) : t i ≤ t j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact (ih (by omega)).trans (hstep j (by omega)).1.le
  have hlow (i : ℕ) (hi : i ≤ W) : A ≤ t i := ht ▸ hmono 0 i (Nat.zero_le i) hi
  have hb : t W ≤ Real.sqrt N := by
    refine ynCap Z rh Γ ha hla (hlow W le_rfl) hg ?_ hc
    exact (Nat.cast_le.mpr hm).trans ((Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)))
  have hn1 : (100:ℝ) ≤ N := by exact_mod_cast hn
  have hb1 : Real.sqrt N ≤ (N:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]
  have hb2 : Real.sqrt N+1 ≤ 2*Real.sqrt X := by
    have hh : 4 ≤ Real.sqrt X := by rw [Real.le_sqrt (by norm_num) h0.le];linarith
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N),Real.sq_sqrt h0.le,Real.sqrt_nonneg X]
  have hLog := Real.log_le_log (by linarith [hlow W le_rfl] : 0 < t W) (hb.trans hb1)
  have hl1 : 1 ≤ Real.log N := by linarith
  have hsum := fnSum hl1 hw ht ha hpow hLog hstep hmono
  calc
    _ ≤ ∑ i ∈ range W, 2298048*X/Real.sqrt (t i) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have h1 := hlow i hi'.le
      have h2 := hmono (i+1) W hi' le_rfl
      refine pnOne F V U Z rh Γ (by linarith : (N:ℝ) = 2*X) hL
        (hlo.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) he0.le)) hhi s u hsu hx hl he0 he hp (ha.trans h1)
        (hla.trans (Real.log_le_log (by linarith) h1)) (hstep i hi').1.le
        (h2.trans (hb.trans hb1)) (by linarith) ?_ ?_
      · rw [(hstep i hi').2,sub_le_iff_le_add,add_comm (Real.log _ ^ 2 * _)]
        exact min_le_right _ _
      intro y hy hy'
      rw [hg]
      exact ⟨fun h => h.2.2,fun h => ⟨h1.trans_lt hy,hy'.trans h2,h⟩⟩
    _ ≤ (2600*X/Real.log N^3)*(∑ i ∈ range W, 898*Real.log N^3/Real.sqrt (t i)) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hh : 0 < t i := by linarith [hlow i (mem_range.mp hi).le]
      field_simp
      <;> norm_num
    _ ≤ (2600*X/Real.log N^3)*(2694*Real.log N^2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 7004400*X/Real.log N := by field_simp <;> ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hu h0.le,
        show (N:ℝ) = 2*X by linarith,
        congrArg (fun z : ℝ => ε*z*Real.log N) (show (N:ℝ) = 2*X by linarith)]


set_option maxHeartbeats 1200000 in
private lemma pnLarge (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 100 ≤ N ∧
      let A := (N:ℝ)^(1/4:ℝ)
      let X := (N:ℝ)/2
      let η := (N:ℝ)^(-1/10:ℝ)
      10 ≤ A ∧ 12 ≤ Real.log A ∧ A+10 ≤ Real.sqrt N/4 ∧
      4 ≤ X ∧ 4 ≤ Real.log X ∧ 2 ≤ Real.log N ∧ η ≤ 1/5 ∧ 2 ≤ X*η ∧
      4000000 ≤ ε*Real.log N ∧ 4*Real.log N^6 ≤ η*Real.sqrt A ∧
      (Real.log N^6)^2*η ≤ 1 ∧ Real.log N^9 ≤ Real.sqrt A := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA : Tendsto (fun N : ℕ => (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hn
  have hx : Tendsto (fun N : ℕ => (N:ℝ)/2) atTop atTop :=
    hn.atTop_div_const (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 12 (by norm_num : (0:ℝ)<1/40)).bound
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop 100,hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 2),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (4000000/ε)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/5)),
    hn.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).eventually_ge_atTop 4),
    hn.eventually hs] with N hN ha hal hxl hnl hε het hxp h
  have h0 : (0:ℝ) < N := by positivity
  have h1 : (100:ℝ) ≤ N := by exact_mod_cast hN
  have hsq : ((N:ℝ)^(1/4:ℝ))^2 = Real.sqrt N := by
    rw [← Real.rpow_mul_natCast h0.le,Real.sqrt_eq_rpow]
    norm_num
  refine ⟨hN,by linarith,hal,by nlinarith,by linarith,hxl,hnl,?_,?_,by linarith [(div_le_iff₀ he).mp hε],?_⟩
  · rw [neg_div]
    exact le_of_lt het
  · have hh : (N:ℝ)*(N:ℝ)^(-1/10:ℝ) = (N:ℝ)^(9/10:ℝ) := by
      rw [show (9/10:ℝ) = 1+ -1/10 by norm_num,Real.rpow_add h0,Real.rpow_one]
    linarith
  simp only [Real.norm_eq_abs,show Real.log N ^ (12:ℝ) = Real.log N ^ (12:ℕ) by
      simpa using Real.rpow_natCast (Real.log N) 12,
    abs_of_pos (by positivity : 0 < Real.log N^12),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  have hh : Real.log N^12 ≤ (N:ℝ)^(1/40:ℝ) := by linarith [show 0 ≤ Real.log N^12 by positivity]
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hl1 : 1 ≤ Real.log N := by linarith
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul h0.le,show (1/4:ℝ)*(1/2) = 1/8 by norm_num,
    ← Real.rpow_add h0,show (-1/10:ℝ)+1/8 = 1/40 by norm_num]
  refine ⟨by linarith [pow_le_pow_right₀ hl1 (by decide : 6 ≤ 12)],?_,
    ((pow_le_pow_right₀ hl1 (by decide : 9 ≤ 12)).trans hh).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))⟩
  rw [neg_div,Real.rpow_neg h0.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,← pow_mul]
  exact hh.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN3 : (RiemannHypothesis →
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let X := (N:ℝ)/2
let L := Real.log X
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
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let H : ℝ → ℝ → ℂ := fun y z =>
  ((2*Real.sqrt (2*Real.pi)*(y+z)^(-3/2:ℝ):ℝ):ℂ) *
  e (y*Real.log (2*y/(y+z))+z*Real.log (2*z/(y+z))-3*Real.pi/4)
let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
let f : ℝ → ℕ → ℂ := fun y n => e (y*Real.log ((n:ℝ)/X))/(Real.sqrt n:ℂ)
let K : ℝ → ℝ → ℂ := fun y z =>
  ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then f y n * f z m else 0
∀ s u : ℝ → ℝ → ℝ,
 (∀ y z, |s y z| ≤ Real.pi/L ∧ |u y z| ≤ Real.pi/L) →
 (∑ i ∈ Finset.range W, ∑ y ∈ J i, ∑ z ∈ J i, ((mult y*mult z:ℕ):ℝ) * ‖K (y+s y z) (z+u y z) - (X:ℂ)*H (y+s y z) (z+u y z)‖) ≤ ε*(N:ℝ)) := by
  intro rh ε he
  obtain ⟨n,hn⟩ := eventually_atTop.mp (pnLarge ε he)
  refine ⟨n,(hn n le_rfl).1,?_⟩
  intro N hN mult X L η A cap W t Γ hw ht B hstep hg _ M hm _ J e H I f K s u hsu
  obtain ⟨h0,ha,hla,hc,hx,hl,hL,he',hp,hu,hlo,hhi,hpow⟩ := hn N hN
  have hn0 : (0:ℝ) < N := by positivity
  exact pnFinish Conjectures.Goldbach.ZetaZeroCountExplicit
    LixiangAnalyticNumberTheory.AnalyticTools.norm_scaled_fresnel_sub_le
    LixiangAnalyticNumberTheory.ExponentialSums.vanDerCorput_integral_first_deriv
    LixiangAnalyticNumberTheory.ExponentialSums.vanDerCorput_integral_second_deriv
    rh h0 rfl rfl ha hla hc hx hl hL
    (by unfold η;positivity : 0 < η) he' hp hu hlo hhi hpow W t Γ hw ht hstep hg hm s u hsu
