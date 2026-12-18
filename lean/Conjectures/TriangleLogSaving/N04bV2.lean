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
import Conjectures.Goldbach.ZetaZeroCountExplicit
open Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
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

private def noBin (Γ : Finset ℝ) (k : ℕ) := Γ.filter fun y => ⌈y⌉₊ = k
private lemma noBinBound (Z : znZ) (rh : RiemannHypothesis) {Γ : Finset ℝ}
    {A B : ℝ} {N : ℕ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hb : B ≤ N)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) (k : ℕ) :
    (∑ y ∈ noBin Γ k,(znM y:ℝ)) ≤ 3*Real.log N := by
  by_cases hs : (noBin Γ k).Nonempty
  · let a := max A ((k:ℝ)-1)
    let b := min B (k:ℝ)
    have bounds (y : ℝ) (hy : y ∈ noBin Γ k) : a < y ∧ y ≤ b := by
      obtain ⟨h,hk⟩ := mem_filter.mp hy
      obtain ⟨h1,h2,_⟩ := (hg y).mp h
      have h3 := Nat.ceil_lt_add_one (by linarith : 0 ≤ y)
      have h4 := Nat.le_ceil y
      rw [hk] at h3 h4
      exact ⟨max_lt h1 (by linarith),le_min h2 h4⟩
    obtain ⟨y,hy⟩ := hs
    have hab := (bounds y hy).1.le.trans (bounds y hy).2
    have ha' : A ≤ a := le_max_left _ _
    have hb' : b ≤ B := min_le_left _ _
    have h0 : 0 < a := by linarith
    have h1 := Real.log_le_log (by linarith : 0 < A) ha'
    have h2 := Real.log_le_log h0 hab
    have h3 := Real.log_le_log (by linarith : 0 < b) (hb'.trans hb)
    have hw : b-a ≤ 1 := by
      linarith [show b ≤ (k:ℝ) from min_le_right _ _,show (k:ℝ)-1 ≤ a from le_max_right _ _]
    have hu := znDisc Z rh (by linarith : 3 ≤ a) hab Γ (fun z hz hz' =>
      (hg z).trans ⟨fun u => u.2.2,fun u => ⟨ha'.trans_lt hz,hz'.trans hb',u⟩⟩)
    have ht : noBin Γ k ⊆ znJ Γ a b := fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,bounds z hz⟩
    refine (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => Nat.cast_nonneg _)).trans ?_
    change znCnt Γ a b ≤ _
    linarith [(abs_le.mp hu).2,(ynMain (by linarith : 10 ≤ a) hab (by linarith)).2,
      mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ Real.log b)]
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)


private lemma noHarm {Γ : Finset ℝ} {N : ℕ} (hl : 1 ≤ Real.log N)
    (hg : ∀ y ∈ Γ,10 ≤ y ∧ y ≤ (N:ℝ))
    (hb : ∀ k, (∑ y ∈ noBin Γ k,(znM y:ℝ)) ≤ 3*Real.log N) :
    (∑ y ∈ Γ,(znM y:ℝ)/y) ≤ 12*Real.log N^2 := by
  have h0 : 0 < Real.log N := by linarith
  have hmap (y : ℝ) (hy : y ∈ Γ) : ⌈y⌉₊ ∈ Icc 1 N := by
    refine mem_Icc.mpr ⟨?_,Nat.ceil_le.mpr (hg y hy).2⟩
    exact_mod_cast (show (1:ℝ) ≤ ⌈y⌉₊ by linarith [Nat.le_ceil y,(hg y hy).1])
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ k ∈ Icc 1 N,(6*Real.log N)*(k:ℝ)⁻¹ := by
      refine sum_le_sum fun k hk => ?_
      have hk0 : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      calc
        _ ≤ ∑ y ∈ noBin Γ k,(znM y:ℝ)*(2/k) := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨h1,h2⟩ := mem_filter.mp hy
          have h3 := (hg y h1).1
          have h4 : (k:ℝ) ≤ 2*y := by rw [← h2];linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ y)]
          rw [← mul_div_assoc,div_le_div_iff₀ (by linarith : 0 < y) hk0]
          nlinarith only [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) (znM y))]
        _ ≤ _ := by
          rw [← sum_mul]
          exact (mul_le_mul_of_nonneg_right (hb k) (by positivity : 0 ≤ 2/(k:ℝ))).trans_eq (by ring)
    _ ≤ _ := by
      have hu := harmonic_le_one_add_log N
      rw [harmonic_eq_sum_Icc] at hu
      push_cast at hu
      rw [← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hu h0.le]


private lemma noCard {N : ℕ} {X η : ℝ} (hn : (N:ℝ) = 2*X) (he : 2 ≤ X*η) :
    ((ynI N X η).card:ℝ) ≤ 2*N*η := by
  let S := ynI N X η
  by_cases hs : S.Nonempty
  · let i := S.min' hs
    let j := S.max' hs
    have hi : i ∈ S := S.min'_mem hs
    have hj : j ∈ S := S.max'_mem hs
    have hsub : S ⊆ Icc i j := fun n hn => mem_Icc.mpr ⟨S.min'_le _ hn,S.le_max' _ hn⟩
    have ht := card_le_card hsub
    rw [Nat.card_Icc] at ht
    have hij : i ≤ j := S.min'_le _ hj
    have h' : (S.card:ℝ)+i ≤ (j:ℝ)+1 := by exact_mod_cast (show S.card+i ≤ j+1 by omega)
    change (S.card:ℝ) ≤ _
    rw [hn]
    linarith [(mem_filter.mp hi).2.1,(mem_filter.mp hj).2.2]
  change (S.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,hn];linarith


set_option maxHeartbeats 1200000 in
private lemma ynSinc (t : ℝ) :
    (∫ y in (-1/2 : ℝ)..1/2, Complex.exp (Complex.I * ((t*y:ℝ):ℂ))) =
      (Real.sinc (t/2):ℂ) := by
  by_cases ht : t = 0
  · subst t;norm_num [intervalIntegral.integral_const]
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  simp only [Complex.ofReal_mul,← mul_assoc]
  rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero htc),
    Real.sinc_of_ne_zero (by exact div_ne_zero ht (by norm_num))]
  push_cast
  rw [show Complex.I*(t : ℂ)*(1/2) = (t/2 : ℂ)*Complex.I by ring,
      show Complex.I*(t : ℂ)*(-1/2) = -(t/2 : ℂ)*Complex.I by ring,
      ← Complex.cos_add_sin_I, ← Complex.cos_sub_sin_I]
  field_simp
  <;> ring
private def ynShift (X t u : ℝ) := t+2*Real.pi*u/Real.log X
private lemma ynInt (X t : ℝ) (n : ℕ) :
    ynF X t n * (ynS X n:ℂ) =
      ∫ u in (-1/2:ℝ)..1/2, ynF X (ynShift X t u) n := by
  let v := 2*(Real.pi*Real.log ((n:ℝ)/X)/Real.log X)
  have he (u : ℝ) : ynF X (ynShift X t u) n =
      ynF X t n * Complex.exp (Complex.I * ((v*u:ℝ):ℂ)) := by
    unfold ynF ntP ynShift v
    rw [div_mul_eq_mul_div,← Complex.exp_add]
    congr 2
    push_cast;ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,ynSinc,show v/2 = Real.pi*Real.log ((n:ℝ)/X)/Real.log X by
    unfold v;ring]
  rfl

section
private def vOk (A : ℝ) (c : ℕ) (B : ℝ) : Prop :=
  ∃ S : Finset ℝ, (∀ y, y ∈ S ↔ y ∈ Set.Ioc A B ∧ 0 < znM y) ∧ B ∈ S ∧
    (∑ y ∈ S, znM y) ≤ c ∧ ∃ d, B < d ∧ 0 < znM d ∧
      (∀ y, B < y → y < d → znM y = 0) ∧ c < (∑ y ∈ S, znM y)+znM d

private lemma vOrd {A B C : ℝ} {c : ℕ} (hb : vOk A c B) (hc : vOk A c C) : C ≤ B := by
  by_contra! h
  obtain ⟨S,hs,hb,_,d,hd,hm,hg,ho⟩ := hb
  obtain ⟨T,ht,hc,hl,_⟩ := hc
  have ha := ((hs B).mp hb).1.1
  have he : d ≤ C := le_of_not_gt fun hh => ((ht C).mp hc).2.ne' (hg C h hh)
  have hi : insert d S ⊆ T := by
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact (ht _).mpr ⟨⟨ha.trans hd,he⟩,hm⟩
    obtain ⟨⟨h1,h2⟩,h3⟩ := (hs y).mp hy
    exact (ht _).mpr ⟨⟨h1,h2.trans h.le⟩,h3⟩
  have hh := (sum_le_sum_of_subset (f:=znM) hi).trans hl
  rw [sum_insert (show d ∉ S from fun hh => hd.not_ge ((hs d).mp hh).1.2),add_comm] at hh
  exact ho.not_ge hh

private lemma vCut {A N x : ℝ} {c : ℕ} (G : Finset ℝ)
    (hg : ∀ y, y ∈ G ↔ A < y ∧ y ≤ N ∧ 0 < znM y)
    (ht : c < ∑ y ∈ G, znM y) (hx : x ∈ G)
    (hl : (∑ y ∈ G.filter (· ≤ x), znM y) ≤ c) :
    ∃ B, vOk A c B ∧ x ≤ B := by
  let S (z : ℝ) := G.filter (· ≤ z)
  let H := G.filter (fun z => (∑ y ∈ S z, znM y) ≤ c)
  have hn : H.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hl⟩⟩
  let B := H.max' hn
  obtain ⟨hb,hm⟩ := mem_filter.mp (H.max'_mem hn)
  change (∑ y ∈ S B, znM y) ≤ c at hm
  have hb' := (hg B).mp hb
  let D := G.filter (B < ·)
  have hd : D.Nonempty := by
    by_contra h
    have he : S B = G := filter_eq_self.mpr fun y hy =>
      le_of_not_gt fun h' => h ⟨y,mem_filter.mpr ⟨hy,h'⟩⟩
    rw [he] at hm
    exact ht.not_ge hm
  let d := D.min' hd
  obtain ⟨hm',hbd⟩ := mem_filter.mp (D.min'_mem hd)
  have hd' := (hg d).mp hm'
  have gap (y : ℝ) (hy : y ∈ G) (h : B < y) : d ≤ y :=
    D.min'_le _ (mem_filter.mpr ⟨hy,h⟩)
  refine ⟨B,⟨S B,?_,mem_filter.mpr ⟨hb,le_rfl⟩,hm,d,hbd,hd'.2.2,?_,?_⟩,
    H.le_max' _ (mem_filter.mpr ⟨hx,hl⟩)⟩
  · intro y
    simp only [S,mem_filter,hg,Set.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.2⟩,fun h => ⟨⟨h.1.1,h.1.2.trans hb'.2.1,h.2⟩,h.1.2⟩⟩
  · intro y hy hy'
    by_contra h
    exact hy'.not_ge (gap y ((hg y).mpr ⟨hb'.1.trans hy,hy'.le.trans hd'.2.1,Nat.pos_of_ne_zero h⟩) hy)
  · have he : S d = insert d (S B) := by
      ext y
      simp only [S,mem_filter,mem_insert]
      constructor
      · rintro ⟨hy,h⟩
        rcases le_or_gt y B with h'|h'
        · exact Or.inr ⟨hy,h'⟩
        exact Or.inl (le_antisymm h (gap y hy h'))
      · rintro (rfl|⟨hy,h⟩)
        · exact ⟨hm',le_rfl⟩
        exact ⟨hy,h.trans (le_of_lt hbd)⟩
    have hh : c < ∑ y ∈ S d, znM y := lt_of_not_ge fun h =>
      hbd.not_ge (H.le_max' _ (mem_filter.mpr ⟨hm',h⟩))
    rw [he,sum_insert (show d ∉ S B from fun h => hbd.not_ge (mem_filter.mp h).2),add_comm] at hh
    exact hh

end

section
private lemma vCount (Z : znZ) (rh : RiemannHypothesis) (N : ℕ) (A : ℝ) (c : ℕ)
    (ha : 100 ≤ A) (hal : 12 ≤ Real.log A) (hL : 1000*Real.log N ≤ A)
    (hN : 8*A ≤ N) (hs : A^2 = Real.sqrt N)
    (hc : (c:ℝ) ≤ Real.sqrt N/4) (hc' : A^2/8 < (c:ℝ)+1) :
    ∃ B, vOk A c B ∧ A < B ∧ ∃ r : ℕ, r < N ∧ A ≤ (2:ℝ)^r ∧ (2:ℝ)^(r+1) ≤ B ∧
      ∃ y, y ∈ Set.Ioc ((2:ℝ)^r) ((2:ℝ)^(r+1)) ∧ 0 < znM y := by
  obtain ⟨S,hS,_⟩ := Z N (by linarith)
  let G := (S.image Complex.im).filter (fun y => A < y ∧ y ≤ N ∧ 0 < znM y)
  have hg (y : ℝ) : y ∈ G ↔ A < y ∧ y ≤ N ∧ 0 < znM y := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    let z := (1/2:ℂ)+(y:ℂ)*Complex.I
    have hi : z.im = y := by simp [z]
    have hr : z.re = 1/2 := by norm_num [z]
    refine mem_image.mpr ⟨z,(hS z).mpr ?_,hi⟩
    rw [hi,hr]
    exact ⟨by norm_num,by norm_num,by linarith [h.1],h.2.1,
      apply_eq_zero_of_analyticOrderNatAt_ne_zero h.2.2.ne'⟩
  have ht : c < ∑ y ∈ G, znM y := by
    by_contra! h
    have hh := ynCap Z rh G (by linarith : 10 ≤ A) hal (by linarith : A ≤ (N:ℝ)) hg
      ((Nat.cast_le.mpr h).trans hc) (by nlinarith)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  have bounds (a b : ℝ) (h : A ≤ a) (h' : a ≤ b) (hn : b ≤ N) :
      b-a-Real.log N-10 ≤ znCnt G a b ∧ znCnt G a b ≤ (b-a)*Real.log N+Real.log N+10 := by
    have hd := znDisc Z rh (by linarith : 3 ≤ a) h' G (fun y hy hy' =>
      (hg y).trans ⟨fun u => u.2.2,fun u => ⟨h.trans_lt hy,hy'.trans hn,u⟩⟩)
    have h1 := Real.log_le_log (by linarith) h
    have h2 := Real.log_le_log (by linarith) h'
    have h3 := Real.log_le_log (by linarith) hn
    have hm := ynMain (by linarith : 10 ≤ a) h' (by linarith)
    constructor
    · linarith [hm.1,(abs_le.mp hd).1]
    · linarith [hm.2,(abs_le.mp hd).2,mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h')]
  have hit (a : ℝ) (h : A ≤ a) (h' : a ≤ 4*A) :
      ∃ y ∈ G, y ∈ Set.Ioc a (2*a) := by
    have hp : 0 < znCnt G a (2*a) := by
      linarith [(bounds a (2*a) h (by linarith) (by linarith)).1]
    obtain ⟨y,hy,_⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ y ∈ znJ G a (2*a), (znM y:ℝ)) ≠ 0 from hp.ne')
    exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by linarith : 1 ≤ A) (by norm_num : (1:ℝ)<2)
  have hk2 : (2:ℝ)^(k+1) ≤ 2*A := by rw [pow_succ];linarith
  obtain ⟨y,hy,hy'⟩ := hit _ hk'.le (by linarith)
  obtain ⟨x,hx,hx1,hx2⟩ := hit (4*A) (by linarith) le_rfl
  have hl : (∑ z ∈ G.filter (· ≤ x), znM z) ≤ c := by
    have he : znJ G A x = G.filter (· ≤ x) := by
      ext z
      simp only [znJ,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,((hg _).mp h.1).1,h.2⟩⟩
    have h := (bounds A x le_rfl (by linarith) (by linarith)).2
    rw [znCnt,he] at h
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_sum]
    have hn := Real.log_nonneg (by linarith : (1:ℝ) ≤ N)
    nlinarith only [h,hc',mul_le_mul_of_nonneg_right hx2 hn,
      mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ A),hL,ha,mul_self_le_mul_self (by norm_num) ha]
  obtain ⟨B,hb,hxb⟩ := vCut G hg ht hx hl
  refine ⟨B,hb,by linarith,k+1,?_,hk'.le,?_,y,?_,((hg _).mp hy).2.2⟩
  · have hh : ((k+1:ℕ):ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast Nat.lt_two_pow_self
    exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith)
  · rw [pow_succ];linarith
  · rw [pow_succ _ (k+1),mul_comm];exact hy'

end

section
open scoped ComplexConjugate

private def qDist (y z : ℝ) := (⌈y⌉₊ - ⌈z⌉₊) + (⌈z⌉₊ - ⌈y⌉₊) + 1
private def qGram (I : Finset ℕ) (X y z : ℝ) :=
  ∑ n ∈ I, ntP (y-z) ((n:ℝ)/X)

private lemma qDistMem {N : ℕ} {y z : ℝ} (hy : 10 ≤ y) (hz : 10 ≤ z) (hy' : y ≤ N) (hz' : z ≤ N) :
    qDist y z ∈ Icc 1 N ∧ (qDist y z : ℝ) ≤ |y-z|+2 := by
  have h1 : 1 ≤ ⌈y⌉₊ := by exact_mod_cast (show (1:ℝ) ≤ ⌈y⌉₊ by linarith [Nat.le_ceil y])
  have h2 : 1 ≤ ⌈z⌉₊ := by exact_mod_cast (show (1:ℝ) ≤ ⌈z⌉₊ by linarith [Nat.le_ceil z])
  have h3 := Nat.ceil_le.mpr hy'
  have h4 := Nat.ceil_le.mpr hz'
  unfold qDist
  refine ⟨mem_Icc.mpr (by omega),?_⟩
  have hyc := Nat.ceil_lt_add_one (by linarith : 0 ≤ y)
  have hzc := Nat.ceil_lt_add_one (by linarith : 0 ≤ z)
  rcases le_total ⌈y⌉₊ ⌈z⌉₊ with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_add,Nat.cast_sub h,Nat.cast_one]
    linarith [neg_le_abs (y-z),Nat.le_ceil y]
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_add,Nat.cast_sub h,Nat.cast_one]
  linarith [le_abs_self (y-z),Nat.le_ceil z]

private lemma qConj (t x : ℝ) : conj (ntP t x) = ntP (-t) x := by
  rw [ntP,ntP,← Complex.exp_conj]
  congr 1
  simp
private lemma qProd (t s x : ℝ) : ntP t x * conj (ntP s x) = ntP (t-s) x := by
  rw [qConj,ntP,ntP,ntP,← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma qGramEst {N : ℕ} {X η y z : ℝ} (hx : 4 ≤ X) (hn : (N:ℝ) = 2*X)
    (he : η ≤ 1/2) (hy : 10 ≤ y) (hz : 10 ≤ z) (hy' : y ≤ Real.sqrt N) (hz' : z ≤ Real.sqrt N) :
    ‖qGram (ynI N X η) X y z‖ ≤ 300*N/(qDist y z:ℝ) := by
  have hn0 : 0 < (N:ℝ) := by linarith
  have hs : Real.sqrt N ≤ (N:ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have h := qDistMem hy hz (hy'.trans hs) (hz'.trans hs)
  have hk : 0 < (qDist y z:ℝ) := by exact_mod_cast (mem_Icc.mp h.1).1
  by_cases hd : |y-z| ≤ 1
  · have hc : ((ynI N X η).card:ℝ) ≤ N := by
      have aux := card_le_card (filter_subset (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η)) (Icc 1 N))
      rw [Nat.card_Icc] at aux
      exact_mod_cast aux.trans (by omega : N+1-1 ≤ N)
    refine (norm_sum_le _ _).trans ?_
    simp only [ntPn,sum_const,nsmul_eq_mul,mul_one]
    refine hc.trans ((le_div_iff₀ hk).mpr ?_)
    nlinarith [h.2]
  have hd0 : 0 < |y-z| := by linarith
  have ht : |y-z| ≤ 3*Real.sqrt X := by
    have h' : Real.sqrt N ≤ 2*Real.sqrt X := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ X)]
      exact ⟨by positivity,by linarith⟩
    exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg X],by linarith [Real.sqrt_nonneg X]⟩
  by_cases hi : (ynI N X η).Nonempty
  · have eq : ((ynI N X η).filter (fun m => 0+m ≤ N)) = ynI N X η :=
      filter_eq_self.mpr fun m hm => by rw [zero_add]; exact (mem_Icc.mp (mem_filter.mp hm).1).2
    obtain ⟨a,b,ha,hb,hab,hI⟩ := ynRange (show ((ynI N X η).filter (fun m => 0+m ≤ N)).Nonempty by rwa [eq])
    rw [eq] at hI
    have hp := ynPlain hx hd0 ht (ynBand hx he ha).1 hab (ynBand hx he hb).2
    have same : ‖qGram (ynI N X η) X y z‖ = ‖∑ n ∈ Icc a b,ntP |y-z| ((n:ℝ)/X)‖ := by
      unfold qGram
      rw [hI]
      rcases le_total 0 (y-z) with h'|h'
      · rw [abs_of_nonneg h']
      rw [abs_of_nonpos h']
      simp_rw [← qConj,← map_sum,Complex.norm_conj]
    rw [same]
    refine hp.trans ((div_le_div_iff₀ hd0 hk).mpr ?_)
    rw [hn]
    nlinarith [mul_le_mul_of_nonneg_left h.2 (by linarith : 0 ≤ X)]
  rw [not_nonempty_iff_eq_empty.mp hi]
  simp only [qGram,sum_empty,norm_zero]
  positivity

private def qMass (J : Finset ℝ) := ∑ y ∈ J,(znM y:ℝ)
private def qM (N : ℕ) := Real.sqrt N
private def qSmall (N : ℕ) (η : ℝ) := η^3*qM N + Real.sqrt (η^3*qM N)*Real.log N
private structure QWindow (N : ℕ) (X η : ℝ) (J : Finset ℝ) : Prop where
  hx : 4 ≤ X
  hn : (N:ℝ) = 2*X
  hl : 8 ≤ Real.log X
  hlN : 1 ≤ Real.log N
  he : η ≤ 1/4
  he0 : 0 < η
  hp : 2 ≤ X*η
  range : ∀ y ∈ J,10 ≤ y ∧ y ≤ Real.sqrt N
  bin : ∀ k, qMass (noBin J k) ≤ 3*Real.log N
  mass : qMass J ≤ qM N

variable {N : ℕ} {X η : ℝ} {J : Finset ℝ}
private lemma qKernel (w : QWindow N X η J) (y : ℝ) (hy : y ∈ J) :
    ∑ z ∈ J,(znM z:ℝ)*‖qGram (ynI N X η) X y z‖ ≤ 3600*N*Real.log N^2 := by
  have hx := w.hx
  have hn := w.hn
  have hl := w.hlN
  have hs : Real.sqrt N ≤ (N:ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have hmap (z) (hz : z ∈ J) : qDist y z ∈ Icc 1 N :=
    (qDistMem (w.range y hy).1 (w.range z hz).1 ((w.range y hy).2.trans hs) ((w.range z hz).2.trans hs)).1
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ k ∈ Icc 1 N, (1800*N*Real.log N)*(k:ℝ)⁻¹ := by
      refine sum_le_sum fun k hk => ?_
      let T := J.filter (fun z => qDist y z = k)
      have sub : T ⊆ noBin J (⌈y⌉₊+k-1) ∪ noBin J (⌈y⌉₊+1-k) := by
        intro z hz
        obtain ⟨hz,e⟩ := mem_filter.mp hz
        unfold qDist at e
        simp only [mem_union,noBin,mem_filter,hz,true_and]
        omega
      have mass : qMass T ≤ 6*Real.log N := by
        have u := sum_le_sum_of_subset_of_nonneg sub (f:=fun z => (znM z:ℝ)) (by intros;positivity)
        have k' : qMass (noBin J (⌈y⌉₊+k-1) ∪ noBin J (⌈y⌉₊+1-k)) +
            qMass (noBin J (⌈y⌉₊+k-1) ∩ noBin J (⌈y⌉₊+1-k)) =
            qMass (noBin J (⌈y⌉₊+k-1)) + qMass (noBin J (⌈y⌉₊+1-k)) := sum_union_inter
        have non : 0 ≤ qMass (noBin J (⌈y⌉₊+k-1) ∩ noBin J (⌈y⌉₊+1-k)) := by unfold qMass;positivity
        have a := w.bin (⌈y⌉₊+k-1)
        have b := w.bin (⌈y⌉₊+1-k)
        unfold qMass at a b non k' ⊢
        linarith
      calc
        _ ≤ ∑ z ∈ T, (znM z:ℝ)*(300*N/(k:ℝ)) := by
          refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (by positivity)
          obtain ⟨hz,e⟩ := mem_filter.mp hz
          rw [← e]
          exact qGramEst hx hn (by linarith [w.he]) (w.range y hy).1 (w.range z hz).1
            (w.range y hy).2 (w.range z hz).2
        _ ≤ _ := by
          rw [← sum_mul]
          exact (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ 300*N/(k:ℝ))).trans_eq (by ring)
    _ ≤ _ := by
      have hu := harmonic_le_one_add_log N
      rw [harmonic_eq_sum_Icc] at hu
      push_cast at hu
      rw [← mul_sum]
      calc
        _ ≤ (1800*N*Real.log N)*(2*Real.log N) :=
          mul_le_mul_of_nonneg_left (by linarith) (by have : 0 < Real.log N := (by linarith); positivity)
        _ = _ := by ring

private def qWave (X : ℝ) (J : Finset ℝ) (a : ℝ → ℂ) (n : ℕ) :=
  ∑ y ∈ J, a y * ntP y ((n:ℝ)/X)

private lemma qEnergy (w : QWindow N X η J) (a : ℝ → ℂ) (ha : ∀ y ∈ J, ‖a y‖ ≤ znM y) :
    ∑ n ∈ ynI N X η, ‖qWave X J a n‖^2 ≤ qM N*(3600*N*Real.log N^2) := by
  let I := ynI N X η
  have eq : ((∑ n ∈ I, ‖qWave X J a n‖^2 : ℝ):ℂ) =
      ∑ y ∈ J, ∑ z ∈ J, a y * conj (a z) * qGram I X y z := by
    rw [Complex.ofReal_sum]
    have term (n : ℕ) : ((‖qWave X J a n‖^2:ℝ):ℂ) =
        ∑ y ∈ J, ∑ z ∈ J, a y * conj (a z) * ntP (y-z) ((n:ℝ)/X) := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,qWave,map_sum,sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [map_mul,← qProd];ring
    simp_rw [term]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by rw [qGram,mul_sum]
  have eq' := congrArg norm eq
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at eq'
  rw [show ynI N X η = I from rfl,eq']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y ∈ J, (znM y:ℝ)*(3600*N*Real.log N^2) := by
      refine sum_le_sum fun y hy => (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (qKernel w y hy) (by positivity : 0 ≤ (znM y:ℝ)))
      rw [mul_sum]
      refine sum_le_sum fun z hz => ?_
      rw [norm_mul,norm_mul,Complex.norm_conj,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (ha _ hy) (ha _ hz) (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ ≤ _ := by rw [← sum_mul];exact mul_le_mul_of_nonneg_right w.mass (by positivity)

private lemma qScale (w : QWindow N X η J) :
    0 < (N:ℝ) ∧ 0 < Real.log N ∧ 0 ≤ qM N ∧ 0 ≤ qSmall N η := by
  have hn : 0 < (N:ℝ) := by linarith [w.hx,w.hn]
  have hl : 0 < Real.log N := by linarith [w.hlN]
  have he := w.he0
  unfold qSmall qM
  exact ⟨hn,hl,by positivity,by positivity⟩

private lemma qLone (w : QWindow N X η J) (a : ℝ → ℂ) (ha : ∀ y ∈ J, ‖a y‖ ≤ znM y) :
    η*(∑ n ∈ ynI N X η, ‖qWave X J a n‖) ≤ 100*N*(Real.sqrt (η^3*qM N)*Real.log N) := by
  obtain ⟨hn,hl,hm,_⟩ := qScale w
  have he := w.he0
  have h := sum_mul_sq_le_sq_mul_sq (ynI N X η) (fun _ => (1:ℝ)) (fun n => ‖qWave X J a n‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have h' := h.trans (mul_le_mul (noCard w.hn w.hp) (qEnergy w a ha) (by positivity) (by positivity))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h' (sq_nonneg η)).trans ?_
  simp only [mul_pow, Real.sq_sqrt (show 0 ≤ η^3*qM N by positivity)]
  nlinarith only [show 0 ≤ (N:ℝ)^2*η^3*qM N*Real.log N^2 by positivity]

end

section
open scoped ComplexConjugate
variable {N : ℕ} {X η : ℝ} {J : Finset ℝ}
private def qSum (X : ℝ) (J : Finset ℝ) (s : ℝ → ℝ) (n : ℕ) :=
  ∑ y ∈ J,(znM y:ℂ)*ntP (s y) ((n:ℝ)/X)
private def qTone (X : ℝ) (J : Finset ℝ) (s : ℝ → ℝ) (n : ℕ) :=
  -(qSum X J s n)/(Real.sqrt n:ℂ)
private def qPhi (X : ℝ) (J : Finset ℝ) (n : ℕ) :=
  -(ynS X n:ℂ)/(Real.sqrt n:ℂ)*qSum X J id n
private lemma qLog (w : QWindow N X η J) {n : ℕ} (hn : n ∈ ynI N X η) :
    |Real.log ((n:ℝ)/X)| ≤ 2*η := by
  have he := w.he
  have he0 := w.he0
  have hp : 0 < X := by linarith [w.hx]
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hn
  have h3 : 1-η ≤ (n:ℝ)/X := (le_div_iff₀ hp).mpr (by linarith)
  have h4 : (n:ℝ)/X ≤ 1+η := (div_le_iff₀ hp).mpr (by linarith)
  have h5 : 0 < (n:ℝ)/X := by linarith
  refine abs_le.mpr ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos h5),
    (Real.log_le_sub_one_of_pos h5).trans (by linarith)⟩
  have h6 : ((n:ℝ)/X)⁻¹ ≤ 1+2*η := by
    rw [← one_div,div_le_iff₀ h5]
    nlinarith [mul_le_mul_of_nonneg_right h3 he0.le]
  linarith
private lemma qRoot (w : QWindow N X η J) {n : ℕ} (hn : n ∈ ynI N X η) :
    (Real.sqrt n)⁻¹ ≤ 2/Real.sqrt N := by
  have h := (ynBand w.hx (by linarith [w.he]) hn).1
  have hp : 0 < (N:ℝ) := (qScale w).1
  have hn' : 0 < (n:ℝ) := by linarith [w.hx]
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,Real.sqrt_le_iff]
  exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt hn'.le];linarith [w.hn]⟩
private def wRow (N : ℕ) (I : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ m ∈ I.filter (fun m => n+m ≤ N),f m
private lemma wPlaneRow {N : ℕ} {X η t y : ℝ}
    (hx : 4 ≤ X) (hn : (N:ℝ) = 2*X) (he : η ≤ 1/2)
    (hy : 10 ≤ y) (hy' : y ≤ Real.sqrt N) (ht : |t-y| ≤ 1) (n : ℕ) :
    ‖wRow N (ynI N X η) (ynF X t) n‖ ≤
      304*Real.sqrt N/y := by
  have h0 : 0 < X := by linarith
  have h1 : 0 < y := by linarith
  have h2 := abs_le.mp ht
  have ht0 : 0 < t := by linarith
  have ht' : t ≤ 3*Real.sqrt X := by
    have h3 : Real.sqrt N ≤ 2*Real.sqrt X := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt h0.le]
      exact ⟨by positivity,by linarith⟩
    linarith [Real.one_le_sqrt.mpr (show 1 ≤ X by linarith)]
  unfold wRow
  by_cases hs : ((ynI N X η).filter fun m => n+m ≤ N).Nonempty
  · obtain ⟨a,b,ha,hb,hab,hI⟩ := ynRange hs
    rw [hI]
    refine (ynWt hx ht0 ht' (ynBand hx he ha).1 hab (ynBand hx he hb).2).trans ?_
    rw [div_le_div_iff₀ ht0 h1]
    have hp := Real.sqrt_le_sqrt (show X ≤ N by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hp h1.le,
      mul_le_mul_of_nonneg_left (show y ≤ 2*t by linarith) (Real.sqrt_nonneg (N:ℝ))]
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero];positivity
private def wCost (N : ℕ) := 3648*Real.sqrt N*Real.log N^2
private lemma wToneRow (w : QWindow N X η J)
    (s : ℝ → ℝ) (hs : ∀ y, |s y-y| ≤ 1) (n : ℕ) :
    ‖wRow N (ynI N X η) (qTone X J s) n‖ ≤ wCost N := by
  have hsN : Real.sqrt N ≤ (N:ℝ) := by
    rw [Real.sqrt_le_iff];constructor <;> nlinarith [w.hx,w.hn]
  have h0 := noHarm w.hlN (Γ:=J)
    (fun y hy => ⟨(w.range y hy).1,(w.range y hy).2.trans hsN⟩) w.bin
  have eq : wRow N (ynI N X η) (qTone X J s) n =
      ∑ y ∈ J, -(znM y:ℂ)*wRow N (ynI N X η) (ynF X (s y)) n := by
    unfold wRow
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [qTone,qSum,← sum_neg_distrib,sum_div]
    exact sum_congr rfl fun y _ => by unfold ynF;ring
  rw [eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y ∈ J,304*Real.sqrt N*((znM y:ℝ)/y) := by
      refine sum_le_sum fun y hy => ?_
      rw [norm_mul,norm_neg,Complex.norm_natCast]
      have hrow := wPlaneRow (η:=η) w.hx w.hn (by linarith [w.he]) (w.range y hy).1 (w.range y hy).2 (hs y) n
      exact (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ (znM y:ℝ))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 304*Real.sqrt N)).trans_eq (by unfold wCost;ring)
private lemma wPhiRow (w : QWindow N X η J) (n : ℕ) :
    ‖wRow N (ynI N X η) (qPhi X J) n‖ ≤ wCost N := by
  let s := fun (u y : ℝ) => ynShift X y u
  have qt (s' : ℝ → ℝ) (m : ℕ) : qTone X J s' m = ∑ y ∈ J,-(znM y:ℂ)*ynF X (s' y) m := by
    rw [qTone,qSum,← sum_neg_distrib,sum_div]
    exact sum_congr rfl fun _ _ => by unfold ynF;ring
  have ct (m : ℕ) : Continuous (fun u => qTone X J (s u) m) := by
    unfold qTone qSum s ynShift ntP
    fun_prop
  have eq (m : ℕ) : qPhi X J m = ∫ u in (-1/2:ℝ)..1/2, qTone X J (s u) m := by
    simp_rw [qt]
    rw [intervalIntegral.integral_finsetSum (fun y _ => (show Continuous
      (fun u => -(znM y:ℂ)*ynF X (s u y) m) by unfold ynF s ynShift ntP;fun_prop).intervalIntegrable _ _)]
    rw [qPhi,qSum,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [intervalIntegral.integral_const_mul]
    unfold s
    rw [← ynInt]
    unfold ynF; simp only [id]; ring
  unfold wRow
  simp_rw [eq]
  rw [← intervalIntegral.integral_finsetSum (f:=fun m u => qTone X J (s u) m)
    (fun m _ => (ct m).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=wCost N) ?_).trans_eq (by norm_num)
  intro u hu
  refine wToneRow w (s u) ?_ n
  intro y
  rw [Set.uIoc_of_le (by norm_num : (-1/2:ℝ) ≤ 1/2)] at hu
  have hu' : |u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],hu.2⟩
  simp only [s,ynShift,add_sub_cancel_left]
  rw [abs_div,abs_of_pos (by linarith [w.hl] : 0 < Real.log X),div_le_iff₀ (by linarith [w.hl]),
    abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  nlinarith [Real.pi_le_four,Real.pi_pos,w.hl]

end

section
variable {N : ℕ} {X η : ℝ} {J : Finset ℝ}
private lemma wSinc (w : QWindow N X η J) {n : ℕ} (hn : n ∈ ynI N X η) :
    |ynS X n-1| ≤ 32*η^2/Real.log X^2 := by
  have hl := w.hl
  have he := w.he0
  let u := Real.pi*Real.log ((n:ℝ)/X)/Real.log X
  have hu : |u| ≤ 8*η/Real.log X := by
    unfold u
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by linarith : 0 < Real.log X)]
    exact div_le_div_of_nonneg_right ((mul_le_mul Real.pi_le_four (qLog w hn) (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)) (by linarith)
  have hu' : |u| ≤ η := hu.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
  have hc := Real.cos_le_sinc (show |u| < Real.pi/2 by linarith [w.he,Real.pi_gt_three])
  change |Real.sinc u-1| ≤ _
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sinc_le_one u))]
  calc
    _ ≤ u^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x:=u)]
    _ ≤ 32*η^2/Real.log X^2 := (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

private lemma wDelta (w : QWindow N X η J) {n : ℕ} (hn : n ∈ ynI N X η) :
    ‖qPhi X J n-qTone X J id n‖ ≤
    (32*η^2/Real.log X^2)*(2/Real.sqrt N)*‖qSum X J id n‖ := by
  rw [show qPhi X J n-qTone X J id n =
    -((ynS X n:ℂ)-1)*(Real.sqrt n:ℂ)⁻¹*qSum X J id n by unfold qPhi qTone;ring,
    norm_mul,norm_mul,norm_neg,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (wSinc w hn) (qRoot w hn)
    (by positivity) (by positivity)) (norm_nonneg _)

private lemma wErr (w : QWindow N X η J) (heq : η^5*Real.sqrt N = 1) :
    (∑ n ∈ ynI N X η, ‖qPhi X J n-qTone X J id n‖)*wCost N ≤
      23347200/Real.log X^2 * N * Real.log N^3 := by
  obtain ⟨hn,hl,hm,_⟩ := qScale w
  have he := w.he0
  have hlx : 0 < Real.log X := by linarith [w.hl]
  have h1 : η * Real.sqrt (η^3*qM N) = 1 := by
    have h2 : (η * Real.sqrt (η^3*qM N))^2 = 1 := by
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ η^3*qM N)]
      unfold qM
      convert heq using 1;ring
    nlinarith [show 0 ≤ η * Real.sqrt (η^3*qM N) by positivity]
  have h2 : η^2*(∑ n ∈ ynI N X η, ‖qSum X J id n‖) ≤ 100*N*Real.log N := by
    have h := qLone w (fun y => (znM y:ℂ)) (fun y _ => by simp)
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h he.le).trans_eq (by
      linear_combination 100*(N:ℝ)*Real.log N*h1)
  have h3 := sum_le_sum (s:=ynI N X η) fun n hn' => wDelta w hn'
  rw [← mul_sum] at h3
  refine (mul_le_mul_of_nonneg_right h3 (by unfold wCost;positivity : 0 ≤ wCost N)).trans ?_
  unfold wCost
  calc
    _ = (233472/Real.log X^2*Real.log N^2)*(η^2*∑ n ∈ ynI N X η, ‖qSum X J id n‖) := by
      field_simp
      <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 233472/Real.log X^2*Real.log N^2)).trans_eq (by ring)

end

section
variable {N : ℕ} {X η : ℝ} {J : Finset ℝ}
private def wTri (N : ℕ) (I : Finset ℕ) (h : ℕ → ℕ → ℂ) :=
  ∑ a ∈ I,∑ b ∈ I, if a+b ≤ N then h a b else 0
private def wWide (N : ℕ) (X η : ℝ) := (Icc 1 N).filter (fun a : ℕ => X*(1-η) ≤ (a:ℝ))
private lemma wNarrow (hn : (N:ℝ)=2*X) (h : ℕ → ℕ → ℂ) :
    wTri N (wWide N X η) h = wTri N (ynI N X η) h := by
  have sub : ynI N X η ⊆ wWide N X η := fun n h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have hi (a b : ℕ) (ha : a ∈ wWide N X η) (hb : b ∈ wWide N X η) (hab : a+b ≤ N) :
      a ∈ ynI N X η := by
    have h' : (a:ℝ)+b ≤ N := by exact_mod_cast hab
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,by linarith [(mem_filter.mp hb).2]⟩
  unfold wTri
  symm
  trans ∑ a ∈ ynI N X η, ∑ b ∈ wWide N X η, if a+b ≤ N then h a b else 0
  · refine sum_congr rfl fun a ha => sum_subset sub fun b hb hnb => ?_
    exact if_neg fun h => hnb (hi b a hb (sub ha) (by omega))
  exact sum_subset sub fun a ha hna => sum_eq_zero fun b hb => if_neg fun h => hna (hi a b ha hb h)

private lemma wIdent (I : Finset ℕ) (f g : ℕ → ℂ) :
    wTri N I (fun a b => f a*f b-g a*g b) =
      ∑ a ∈ I, (f a-g a)*(wRow N I f a+wRow N I g a) := by
  have h (u : ℕ → ℂ) (a : ℕ) : (f a-g a)*wRow N I u a =
      ∑ b ∈ I, if a+b ≤ N then (f a-g a)*u b else 0 := by
    rw [wRow,mul_sum,sum_filter]
  simp_rw [mul_add,h,sum_add_distrib]
  rw [sum_comm (f:=fun a b => if a+b ≤ N then (f a-g a)*g b else 0),← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [add_comm b a]
  split <;> ring

private lemma wMain (w : QWindow N X η J) (heq : η^5*Real.sqrt N = 1)
    {ε : ℝ} (he : 46694400/Real.log X^2 ≤ ε) :
    ‖wTri N (wWide N X η) (fun a b => qPhi X J a*qPhi X J b-qTone X J id a*qTone X J id b)‖ ≤
      ε*(N:ℝ)*Real.log N^3 := by
  rw [wNarrow w.hn,wIdent]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ ynI N X η, ‖qPhi X J a-qTone X J id a‖*(wCost N+wCost N) := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (wPhiRow w a) (wToneRow w id (by intro y;simp) a))) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      have hl := (qScale w).2.1
      have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ (N:ℝ)*Real.log N^3 by positivity)
      rw [mul_add]
      refine (add_le_add (wErr w heq) (wErr w heq)).trans ?_
      convert hh using 1 <;> ring

end


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.N04bV2 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let takeBlock : ℝ → ℕ → ℝ → Finset ℝ → Prop := fun A cap B Γ =>
  full (Set.Ioc A B) Γ ∧ B ∈ Γ ∧ (∑ y ∈ Γ, mult y) ≤ cap ∧
  ∃ d : ℝ, B < d ∧ 0 < mult d ∧ (∀ y : ℝ, B < y → y < d → mult y = 0) ∧
    cap < (∑ y ∈ Γ, mult y) + mult d
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let A := (N:ℝ)^(1/4:ℝ)
let x₀ := X*(1-(N:ℝ)^(-1/10:ℝ))
let cap := ⌊Real.sqrt x₀/4⌋₊
∃ (B : ℝ) (Γ : Finset ℝ), takeBlock A cap B Γ ∧
let Z : ℝ → ℂ := fun u => ∑ y ∈ Γ, (mult y:ℂ)*e (y*Real.log u)
let f : ℕ → ℂ := fun a => -Z ((a:ℝ)/X)/(Real.sqrt a:ℂ)
let sinc : ℝ → ℝ := fun u => if u = 0 then 1 else Real.sin u/u
let φ : ℕ → ℂ := fun a => (sinc (Real.pi*Real.log ((a:ℝ)/X)/L):ℂ)*f a
let I := (Finset.Icc 1 N).filter (fun a : ℕ => x₀ ≤ (a:ℝ))
let T : (ℕ → ℕ → ℂ) → ℂ := fun h =>
  ∑ a ∈ I, ∑ b ∈ I, if a+b ≤ N then h a b else 0
‖T (fun a b => φ a*φ b-f a*f b)‖ ≤ ε*(N:ℝ)*(Real.log N)^3) := by
  intro rh
  have Z : znZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  intro ρ mult full takeBlock e ε hε
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA : Tendsto (fun N : ℕ => (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hn
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/4)).bound
    (by norm_num : (0:ℝ) < 1/1000)
  have hx : Tendsto (fun N : ℕ => (N:ℝ)/2) atTop atTop := hn.atTop_div_const (by norm_num)
  have hxl := hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (8+46694400/ε))
  have hxp := hn.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).eventually_ge_atTop 4)
  obtain ⟨N₀,h⟩ := eventually_atTop.1 ((eventually_ge_atTop 100).and
    ((hA.eventually_ge_atTop 100).and ((hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12)).and
    ((hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 2)).and
    ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).and (hxl.and (hxp.and (hn.eventually hs))))))))
  refine ⟨N₀,(h N₀ le_rfl).1,?_⟩
  intro N hN
  obtain ⟨hn',ha,hal,hl,he,hxL,hXp,ho⟩ := h N hN
  let A := (N:ℝ)^(1/4:ℝ)
  let η := (N:ℝ)^(-1/10:ℝ)
  let X := (N:ℝ)/2*(1-η)
  let c := ⌊Real.sqrt X/4⌋₊
  change 100 ≤ A at ha
  change 12 ≤ Real.log A at hal
  change 2 ≤ Real.log N at hl
  have hp : (0:ℝ) < N := by positivity
  have heta : η ≤ 1/4 := by unfold η;rw [neg_div];exact le_of_lt he
  have hη : 0 < η := by unfold η;positivity
  have hx : (N:ℝ)/4 ≤ X := by unfold X;nlinarith
  have hx' : X ≤ N := by unfold X;nlinarith
  have hsq : A^2 = Real.sqrt N := by
    unfold A
    rw [← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow]
    norm_num
  have hs' := Real.sq_sqrt hp.le
  have hn8 : 8*A ≤ N := by
    have h1 : 8*A ≤ Real.sqrt N := by nlinarith
    nlinarith
  have hc : (c:ℝ) ≤ Real.sqrt N/4 :=
    (Nat.floor_le (by positivity : 0 ≤ Real.sqrt X/4)).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hx') (by norm_num))
  have hc' : A^2/8 < (c:ℝ)+1 := by
    have hh : Real.sqrt N/2 ≤ Real.sqrt X :=
      (Real.le_sqrt (by positivity) (by linarith)).mpr (by linarith)
    have hf : Real.sqrt X/4 < (c:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hL : 1000*Real.log N ≤ A := by
    change ‖Real.log (N:ℝ) ^ (1:ℝ)‖ ≤ 1/1000 * ‖A‖ at ho
    rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith),
      abs_of_pos (by linarith)] at ho
    linarith
  obtain ⟨B,hb,hab,hr⟩ := vCount Z rh N A c ha hal hL hn8 hsq hc hc'
  let Y := (N:ℝ)/2
  change 8+46694400/ε ≤ Real.log Y at hxL
  change 4 ≤ (N:ℝ)^(9/10:ℝ) at hXp
  have hy : 4 ≤ Y := by unfold Y;linarith
  have hyL : 8 ≤ Real.log Y := by linarith [show (0:ℝ) ≤ 46694400/ε by positivity]
  have hyl : 46694400/Real.log Y^2 ≤ ε := by
    have h1 : 46694400/ε ≤ Real.log Y^2 := by nlinarith
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by have : 0 < Real.log Y := by linarith
                        positivity),mul_comm]
    exact h1
  have hη' : 2 ≤ Y*η := by
    have hh : (N:ℝ)*η = (N:ℝ)^(9/10:ℝ) := by
      unfold η
      rw [show (9/10:ℝ) = 1+ -1/10 by norm_num,Real.rpow_add hp,Real.rpow_one]
    unfold Y;linarith
  have heq : η^5*Real.sqrt N = 1 := by
    unfold η
    rw [← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow,← Real.rpow_add hp]
    norm_num
  obtain ⟨J,hj,hbj,hcJ,hd⟩ := hb
  have hg (y : ℝ) : y ∈ J ↔ A < y ∧ y ≤ B ∧ 0 < znM y :=
    (hj y).trans ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
  have hm : ((∑ y ∈ J,znM y:ℕ):ℝ) ≤ Real.sqrt N/4 := (Nat.cast_le.mpr hcJ).trans hc
  have hu := ynCap Z rh J (by linarith : 10 ≤ A) hal hab.le hg hm (by nlinarith)
  have hu' : B ≤ N := hu.trans (Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩)
  have hw : QWindow N Y η J := by
    refine ⟨hy,by unfold Y;ring,hyL,by linarith,heta,hη,hη',?_,
      noBinBound Z rh (by linarith : 10 ≤ A) hal hu' hg,?_⟩
    · intro y hy
      obtain ⟨h1,h2,_⟩ := (hg y).mp hy
      exact ⟨by linarith,h2.trans hu⟩
    unfold qMass qM
    rw [Nat.cast_sum] at hm
    linarith [Real.sqrt_nonneg (N:ℝ)]
  refine ⟨B,J,⟨hj,hbj,hcJ,hd⟩,?_⟩
  have he (n : ℕ) :
      ((if Real.pi*Real.log ((n:ℝ)/Y)/Real.log Y = 0 then (1:ℝ)
        else Real.sin (Real.pi*Real.log ((n:ℝ)/Y)/Real.log Y)/(Real.pi*Real.log ((n:ℝ)/Y)/Real.log Y):ℝ):ℂ)*
        qTone Y J id n = qPhi Y J n := by
    unfold qTone qPhi ynS
    by_cases h : Real.pi*Real.log ((n:ℝ)/Y)/Real.log Y = 0
    · rw [if_pos h,h,Real.sinc_zero];push_cast;ring
    rw [if_neg h,Real.sinc_of_ne_zero h];ring
  have hmain := wMain hw heq hyl
  simp_rw [← he] at hmain
  exact hmain
