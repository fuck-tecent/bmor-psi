import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
import Conjectures.Goldbach.ZetaZeroCountExplicit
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
open Finset
open scoped ComplexConjugate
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

private def ntLam (t : ℝ) (n : ℕ) := (ArithmeticFunction.vonMangoldt n : ℂ) * ntP t n
private def ntHyp : Prop :=
    (by
  classical
  exact ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (N : ℕ) (t : ℝ), 1 ≤ N →
      ‖(∑ n ∈ Finset.range (N + 1), χ (n : ZMod q) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) -
        (if χ = 1 then (N : ℂ) ^ (1 - t * Complex.I) / (1 - t * Complex.I) else 0)‖ ≤
        K * Real.sqrt ((N : ℝ) + 1) *
          Real.log (4 * q * (2 * |t| + ((N : ℝ) + 2) ^ 3 + 4)) ^ 2)

private lemma ntInteger (H : ntHyp) : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ,
    ‖(∑ n ∈ range (N+1), ntLam t n) - ntA t N‖ ≤
    K * Real.sqrt ((N:ℝ)+1) * Real.log (4*(2*|t|+((N:ℝ)+2)^3+4))^2 := by
  classical
  obtain ⟨K,hK,h⟩ := H
  refine ⟨K,hK,?_⟩
  intro N hn t
  have hq := h 1 1 DirichletCharacter.isPrimitive_one_level_one N (-t) hn
  have hu (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right _))
  simp only [hu,one_mul,neg_neg,↓reduceIte,Complex.ofReal_neg,neg_mul,sub_neg_eq_add,
    Nat.cast_one,mul_one,abs_neg] at hq
  simpa only [ntLam,ntP,ntA,mul_comm Complex.I] using hq

private lemma ntMajor {X t : ℝ} (hx : 4 ≤ X) (ht : |t| ≤ 3*Real.sqrt X)
    (N : ℕ) (hn : (N:ℝ) ≤ 2*X) :
    Real.sqrt ((N:ℝ)+1) * Real.log (4*(2*|t|+((N:ℝ)+2)^3+4))^2 ≤
    400*Real.sqrt X*Real.log X^4 := by
  have hp : 0 < X := by linarith
  have hs := Real.sq_sqrt hp.le
  have hr : Real.sqrt X ≤ X := by nlinarith [sq_nonneg (Real.sqrt X-1)]
  have hu : Real.sqrt ((N:ℝ)+1) ≤ 2*Real.sqrt X := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (N:ℝ)+1 by positivity),Real.sqrt_nonneg X]
  have hl : 1/2 ≤ Real.log X := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ X)]
  let U := 4*(2*|t|+((N:ℝ)+2)^3+4)
  have hlu : 1 ≤ U := by unfold U; nlinarith [abs_nonneg t,show 0 ≤ ((N:ℝ)+2)^3 by positivity]
  have hUp : U ≤ X^7 := by
    have ha := pow_le_pow_left₀ (by positivity) (show (N:ℝ)+2 ≤ 3*X by linarith) 3
    have hb := pow_le_pow_left₀ (by norm_num) hx 4
    have hc : X ≤ X^3 := by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ X^2 by nlinarith) hp.le]
    unfold U
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ X^3 by positivity)]
  have hs' := Real.log_le_log (show 0 < U by linarith) hUp
  rw [Real.log_pow] at hs'
  norm_num at hs'
  have he : Real.log U ^2 ≤ 200 * Real.log X^4 := by
    have h₂ := pow_le_pow_left₀ (Real.log_nonneg hlu) hs' 2
    nlinarith [mul_le_mul_of_nonneg_right (show 1/4 ≤ Real.log X^2 by nlinarith) (sq_nonneg (Real.log X))]
  exact (mul_le_mul hu he (sq_nonneg _) (by positivity)).trans_eq (by ring)

private lemma ntCentered (H : ntHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X t : ℝ) (a b : ℕ), 4 ≤ X →
      (X/2 ≤ (a:ℝ) ∧ a ≤ b ∧ (b:ℝ) ≤ 2*X ∧ |t| ≤ 3*Real.sqrt X) →
      ‖∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) *
        ntP t ((n:ℝ)/X)‖ ≤ C*Real.sqrt X*Real.log X^4 := by
  obtain ⟨K,hK,h⟩ := ntInteger H
  refine ⟨800*K+384,by positivity,?_⟩
  intro X t a b hx hh
  obtain ⟨ha,hab,hb,ht⟩ := hh
  have hp : 0 < X := by linarith
  have ha' : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  have hl : 1/2 ≤ Real.log X := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ X)]
  let U (N : ℕ) : ℂ := (∑ n ∈ range (N+1), ntLam t n) - ntA t N
  have hu (N : ℕ) (hn : 1 ≤ N) (hn' : N ≤ b) :
      ‖U N‖ ≤ K*(400*Real.sqrt X*Real.log X^4) := by
    refine (h N hn t).trans ?_
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left (ntMajor hx ht N ((Nat.cast_le.mpr hn').trans hb)) hK.le
  have he : ∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) *
        ntP t ((n:ℝ)/X) = ((U b - U (a-1)) - ((∑ n ∈ Icc a b, ntP t n) -
        (ntA t b - ntA t (a-1)))) * ntP (-t) X := by
    have hsum := sum_range_add_sum_Ico (ntLam t) (show a ≤ b+1 by omega)
    rw [show Ico a (b+1) = Icc a b by ext n;simp only [mem_Ico,mem_Icc];omega] at hsum
    unfold U
    rw [Nat.sub_add_cancel (show 1 ≤ a by omega),← hsum]
    rw [show ∀ a b c d e : ℂ, a+b-c-(a-d)-(e-(c-d)) = b-e by intros;ring,
      ← sum_sub_distrib,sum_mul]
    refine sum_congr rfl fun n hn => ?_
    have hn' : 0 < n := by have := (mem_Icc.mp hn).1;omega
    have he : ntP t ((n:ℝ)/X) = ntP t n * ntP (-t) X := by
      unfold ntP
      rw [Real.log_div (by positivity) hp.ne',← Complex.exp_add]
      push_cast;congr 1;ring
    rw [he,ntLam,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he,norm_mul,ntPn,mul_one]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hu b (by omega) le_rfl) (hu (a-1) (by omega) (by omega))))
    (ntPlain hx ht ha hab hb)) ?_)
  have h4 := pow_le_pow_left₀ (by norm_num) hl 4
  nlinarith [mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg X)]


private def noHyp (C : ℝ) := ∀ (X t : ℝ) (a b : ℕ), 4 ≤ X →
    (X/2 ≤ (a:ℝ) ∧ a ≤ b ∧ (b:ℝ) ≤ 2*X ∧ |t| ≤ 3*Real.sqrt X) →
    ‖∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) *
      ntP t ((n:ℝ)/X)‖ ≤ C*Real.sqrt X*Real.log X^4
private def noL (n : ℕ) := (ArithmeticFunction.vonMangoldt n:ℂ)
private def noC (t : ℝ) (n : ℕ) := Real.cos (t*Real.log n)/Real.sqrt n
private lemma noPlain {X t C : ℝ} {a b : ℕ} (H : noHyp C)
    (hx : 4 ≤ X) (ht : 0 < t) (ht' : t ≤ 3*Real.sqrt X)
    (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X) :
    ‖∑ n ∈ Icc a b,noL n * ntP t n‖ ≤ C*Real.sqrt X*Real.log X^4+76*X/t := by
  have hp : 0 < X := by linarith
  have he : (∑ n ∈ Icc a b,noL n * ntP t n)*ntP (-t) X =
      (∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ)*ntP t ((n:ℝ)/X))+
      (∑ n ∈ Icc a b,ntP t ((n:ℝ)/X)) := by
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : 0 < (n:ℝ) := by linarith [show (a:ℝ) ≤ n from Nat.cast_le.mpr (mem_Icc.mp hn).1]
    have hv : ntP t ((n:ℝ)/X) = ntP t n*ntP (-t) X := by
      rw [ntP,ntP,ntP,← Complex.exp_add,Real.log_div hn0.ne' hp.ne']
      congr 1;push_cast;ring
    rw [hv,Complex.ofReal_sub,Complex.ofReal_one,noL];ring
  have h := congrArg norm he
  rw [norm_mul,ntPn,mul_one] at h
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add
    (H _ _ _ _ hx ⟨ha,hab,hb,by rwa [abs_of_pos ht]⟩) (ynPlain hx ht ht' ha hab hb))

private lemma noCos {X t C : ℝ} {a b : ℕ} (H : noHyp C) (hc : 0 < C)
    (hx : 4 ≤ X) (ht : 0 < t) (ht' : t ≤ 3*Real.sqrt X)
    (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X) :
    ‖∑ n ∈ Icc a b,noL n*(noC t n:ℂ)‖ ≤ 2*C*Real.log X^4+152*Real.sqrt X/t := by
  have hp : 0 < X := by linarith
  let w (i : ℕ) := (Real.sqrt i)⁻¹
  have hm (i : ℕ) (hi : a ≤ i) : w (i+1) ≤ w i := by
    have hi' : (0:ℝ) < i := (show (0:ℝ)<X/2 by positivity).trans_le (ha.trans (Nat.cast_le.mpr hi))
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ i)))
  have h := ynWeighted hab w (fun n => noL n*ntP t n) (by intro i;unfold w;positivity) hm
    (by positivity : 0 ≤ C*Real.sqrt X*Real.log X^4+76*X/t) (fun j hj hj' =>
      noPlain H hx ht ht' ha hj ((Nat.cast_le.mpr hj').trans hb))
  let z := ∑ n ∈ Icc a b,noL n*ntP t n*(w n:ℂ)
  have he : (∑ n ∈ Icc a b,noL n*(noC t n:ℂ)) = (z.re:ℂ) := by
    unfold z
    rw [Complex.re_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun n hn => ?_
    have hr : (ntP t n).re = Real.cos (t*Real.log n) := by
      rw [ntP,Complex.exp_re];simp only [Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,zero_mul,one_mul,zero_sub,neg_zero,
        zero_add,Real.exp_zero]
    rw [noL,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re,Complex.re_ofReal_mul,hr]
    unfold noC w
    rw [div_eq_mul_inv,← Complex.ofReal_mul,← mul_assoc]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm z).trans (h.trans
    ((mul_le_mul_of_nonneg_left (ynRoot hx ha) (by positivity)).trans_eq ?_))
  field_simp
  <;> nlinarith only [Real.sq_sqrt hp.le]

private def noRow (N : ℕ) (I : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ m ∈ I.filter (fun m => n+m ≤ N),noL m*f m
private def noS (δ y c : ℝ) := δ*((⌊y/δ-c+1/2⌋:ℤ)+c)
private def noAtom (δ y c : ℝ) (r n : ℕ) : ℂ :=
  let m := (znM y:ℝ)
  let v := Real.log n
  let u := noS δ y c
  let b := 2*m^2/(n:ℝ)*(1-Real.cos ((u-y)*v))
  ((-2*m/Real.sqrt n*(Real.cos (u*v)-Real.cos (y*v)) + (if r = 1 then b else 0):ℝ):ℂ)
private def noCost (C N y : ℝ) :=
  (znM y:ℝ)*(2000*(C*Real.log N^4+Real.sqrt N/y)+16*znM y)
private lemma noShift {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (y c : ℝ) :
    |noS δ y c-y| ≤ 1 := by
  have h1 := Int.floor_le (y/δ-c+1/2)
  have h2 := Int.lt_floor_add_one (y/δ-c+1/2)
  have he : δ*(y/δ) = y := mul_div_cancel₀ _ hd.ne'
  unfold noS
  rw [abs_le]
  constructor <;> nlinarith only [he,hd',mul_le_mul_of_nonneg_left h1 hd.le,mul_lt_mul_of_pos_left h2 hd]
private lemma noCosRow {N : ℕ} {X η C t y : ℝ} (H : noHyp C) (hc : 0 < C)
    (hx : 4 ≤ X) (hn : (N:ℝ) = 2*X) (he : η ≤ 1/2)
    (hy : 10 ≤ y) (hy' : y ≤ Real.sqrt N) (ht : |t-y| ≤ 1) (n : ℕ) :
    ‖noRow N (ynI N X η) (fun m => (noC t m:ℂ)) n‖ ≤
      2*C*Real.log N^4+304*Real.sqrt N/y := by
  have h0 : 0 < X := by linarith
  have h1 : 0 < y := by linarith
  have h2 := abs_le.mp ht
  have ht0 : 0 < t := by linarith
  have ht' : t ≤ 3*Real.sqrt X := by
    have h3 : Real.sqrt N ≤ 2*Real.sqrt X := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt h0.le]
      exact ⟨by positivity,by linarith⟩
    linarith [Real.one_le_sqrt.mpr (show 1 ≤ X by linarith)]
  unfold noRow
  by_cases hs : ((ynI N X η).filter fun m => n+m ≤ N).Nonempty
  · obtain ⟨a,b,ha,hb,hab,hI⟩ := ynRange hs
    rw [hI]
    refine (noCos H hc hx ht0 ht' (ynBand hx he ha).1 hab (ynBand hx he hb).2).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
        (Real.log_le_log h0 (by linarith)) 4) (by positivity)
    rw [div_le_div_iff₀ ht0 h1]
    have hp := Real.sqrt_le_sqrt (show X ≤ N by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hp h1.le,
      mul_le_mul_of_nonneg_left (show y ≤ 2*t by linarith) (Real.sqrt_nonneg (N:ℝ))]
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero];positivity


private def noD (N : ℕ) (I : Finset ℕ) (f g : ℕ → ℂ) :=
  ∑ n ∈ I,∑ m ∈ I, if n+m ≤ N then
    ((vonMangoldt n*vonMangoldt m:ℝ):ℂ)*f n*g m else 0
private lemma noSym (N : ℕ) (I : Finset ℕ) (f g : ℕ → ℂ) : noD N I f g = noD N I g f := by
  unfold noD
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [add_comm n m,mul_comm (vonMangoldt n)]
  split <;> ring
private lemma noDrow (N : ℕ) (I : Finset ℕ) (f g : ℕ → ℂ) :
    noD N I f g = ∑ n ∈ I,noL n*f n*noRow N I g n := by
  refine sum_congr rfl fun n _ => ?_
  rw [noRow,mul_sum,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [Complex.ofReal_mul,noL,noL]
  split <;> ring
private lemma noSplit (N : ℕ) (I : Finset ℕ) (f g : ℕ → ℂ) :
    noD N I f f-noD N I g g = noD N I (f-g) f+noD N I (f-g) g := by
  have he (a b c : ℕ → ℂ) : noD N I (a-b) c = noD N I a c-noD N I b c := by
    rw [noDrow,noDrow,noDrow,← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [Pi.sub_apply];ring
  rw [he,he,noSym N I g f];ring
private def noP (δ : ℝ) (J : Finset ℝ) (k : ℕ) (c : ℝ) (r n : ℕ) :=
  ((∑ y ∈ J,noAtom δ y c r n) + (if k = 0 then 1 else -1)*
    ∑ y ∈ J,noAtom δ y (c+1/2) r n)/2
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


private lemma noBlocks {Γ : Finset ℝ} {W : ℕ} {t : ℕ → ℝ} {f : ℝ → ℝ}
    (ht : ∀ i < W,t i < t (i+1)) (hf : ∀ y ∈ Γ,0 ≤ f y) :
    (∑ i ∈ range W,∑ y ∈ znJ Γ (t i) (t (i+1)),f y) ≤ ∑ y ∈ Γ,f y := by
  have mono (i j : ℕ) (h : i ≤ j) (hj : j ≤ W) : t i ≤ t j := by
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (ht j hj).le
  have hd : (↑(range W) : Set ℕ).PairwiseDisjoint (fun i => znJ Γ (t i) (t (i+1))) := by
    intro i hi j hj hne
    rw [mem_coe,mem_range] at hi hj
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hy
    obtain ⟨_,hc,hd⟩ := mem_filter.mp hy'
    rcases lt_or_gt_of_ne hne with h|h
    · exact hc.not_ge (hb.trans (mono _ _ h hj.le))
    exact ha.not_ge (hd.trans (mono _ _ h hi.le))
  rw [← sum_biUnion hd]
  exact sum_le_sum_of_subset_of_nonneg (fun y hy => by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hi).1) (fun y hy _ => hf y hy)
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
private lemma ynSerr {N : ℕ} {X η : ℝ} (hx : 4 ≤ X) (hl : 4 ≤ Real.log X)
    (he0 : 0 < η) (he : η ≤ 1/4) {n : ℕ} (hn : n ∈ ynI N X η) :
    |ynS X n-1| ≤ 2*η^2 := by
  have hp : 0 < X := by linarith
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hn
  have h3 : 1-η ≤ (n:ℝ)/X := (le_div_iff₀ hp).mpr (by linarith)
  have h4 : (n:ℝ)/X ≤ 1+η := (div_le_iff₀ hp).mpr (by linarith)
  have h5 : 0 < (n:ℝ)/X := by linarith
  have hlog : |Real.log ((n:ℝ)/X)| ≤ 2*η := by
    refine abs_le.mpr ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos h5),
      (Real.log_le_sub_one_of_pos h5).trans (by linarith)⟩
    have h6 : ((n:ℝ)/X)⁻¹ ≤ 1+2*η := by
      rw [← one_div,div_le_iff₀ h5]
      nlinarith [mul_le_mul_of_nonneg_right h3 he0.le]
    linarith
  let u := Real.pi*Real.log ((n:ℝ)/X)/Real.log X
  have hu : |u| ≤ 2*η := by
    unfold u
    rw [abs_div,
      abs_of_pos (by linarith : 0 < Real.log X),abs_mul,abs_of_pos Real.pi_pos,div_le_iff₀ (by linarith)]
    exact (mul_le_mul (Real.pi_le_four.trans hl) hlog (abs_nonneg _) (by linarith)).trans_eq (by ring)
  have hc := Real.cos_le_sinc (show |u| < Real.pi/2 by linarith [Real.pi_gt_three])
  change |Real.sinc u-1| ≤ _
  exact abs_le.mpr ⟨by nlinarith [Real.one_sub_sq_div_two_le_cos (x:=u),pow_le_pow_left₀ (abs_nonneg _) hu 2,sq_abs u],by nlinarith [Real.sinc_le_one u]⟩


section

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
private def qM (N : ℕ) := 2*(N:ℝ)^(1/4:ℝ)*Real.log N^3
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
variable {N : ℕ} {X η : ℝ} {J : Finset ℝ}
private def qSum (X : ℝ) (J : Finset ℝ) (s : ℝ → ℝ) (n : ℕ) :=
  ∑ y ∈ J,(znM y:ℂ)*ntP (s y) ((n:ℝ)/X)
private def qTone (X : ℝ) (J : Finset ℝ) (s : ℝ → ℝ) (n : ℕ) :=
  -(qSum X J s n)/(Real.sqrt n:ℂ)
private def qPhi (X : ℝ) (J : Finset ℝ) (n : ℕ) :=
  -(ynS X n:ℂ)/(Real.sqrt n:ℂ)*qSum X J id n
private def qErr (I : Finset ℕ) (f g : ℕ → ℂ) := ∑ n ∈ I,‖f n-g n‖
private def qBudget (N : ℕ) (η : ℝ) := 1000*Real.sqrt N*qSmall N η
private lemma qPos (w : QWindow N X η J) : 0 ≤ qBudget N η :=
  mul_nonneg (by positivity) (qScale w).2.2.2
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
private lemma qTaylor (w : QWindow N X η J) (s : ℝ → ℝ) (hs : ∀ y, |s y-y| ≤ 1)
    {n : ℕ} (hn : n ∈ ynI N X η) :
    ‖qSum X J s n-qSum X J id n‖ ≤ 4*η^2*qM N+
      2*η*‖qWave X J (fun y => (znM y:ℂ)*((s y-y:ℝ):ℂ)) n‖ := by
  let v := (n:ℝ)/X
  let a := fun y => (znM y:ℂ)*((s y-y:ℝ):ℂ)
  have hlog := qLog w hn
  let t := Complex.I*(Real.log v:ℂ)
  have ht : ‖t‖ ≤ 2*η := by simpa [t,Complex.norm_real,Real.norm_eq_abs] using hlog
  refine (norm_le_norm_sub_add _ (t*qWave X J a n)).trans (add_le_add ?_ ?_)
  · unfold qSum qWave
    rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ y ∈ J,4*η^2*(znM y:ℝ) := by
        refine sum_le_sum fun y _ => ?_
        let z := t*((s y-y:ℝ):ℂ)
        have hz : ‖z‖ ≤ 2*η := by
          rw [show z = t*((s y-y:ℝ):ℂ) from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
          exact (mul_le_mul ht (hs y) (abs_nonneg _) (by linarith [w.he0])).trans_eq (by ring)
        have eq : ntP (s y) v = ntP y v * Complex.exp z := by
          rw [ntP,ntP,← Complex.exp_add]
          unfold z t
          congr 1; push_cast; ring
        change ‖(znM y:ℂ)*ntP (s y) v-(znM y:ℂ)*ntP y v-t*(a y*ntP y v)‖ ≤ _
        rw [eq,show (znM y:ℂ)*(ntP y v * Complex.exp z)-(znM y:ℂ)*ntP y v-t*(a y*ntP y v) =
          (Complex.exp z-1-z)*ntP y v*(znM y:ℂ) by unfold z a;ring,
          norm_mul,norm_mul,ntPn,mul_one,Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine (Complex.norm_exp_sub_one_sub_id_le (by linarith [w.he])).trans ?_
        nlinarith [norm_nonneg z]
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left w.mass (by positivity)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

private lemma qSumErr (w : QWindow N X η J) (s : ℝ → ℝ) (hs : ∀ y, |s y-y| ≤ 1) :
    ∑ n ∈ ynI N X η, ‖qSum X J s n-qSum X J id n‖ ≤ 500*N*qSmall N η := by
  obtain ⟨hn,hl,hm,_⟩ := qScale w
  have he := w.he0
  let a := fun y => (znM y:ℂ)*((s y-y:ℝ):ℂ)
  have h := qLone w a (by
    intro y _
    unfold a
    rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (hs _))
  refine (sum_le_sum (s:=ynI N X η) fun n hn => qTaylor w s hs hn).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hk := mul_le_mul_of_nonneg_right (noCard w.hn w.hp) (show 0 ≤ 4*η^2*qM N by positivity)
  unfold qSmall
  unfold a at h
  nlinarith only [hk,h,show 0 ≤ (N:ℝ)*η^3*qM N by positivity,
    show 0 ≤ (N:ℝ)*Real.sqrt (η^3*qM N)*Real.log N by positivity]
private lemma qLiftErr (w : QWindow N X η J) (f g h : ℕ → ℂ)
    (hh : ∀ n ∈ ynI N X η, f n - g n = -(h n)/(Real.sqrt n:ℂ))
    (hs : ∑ n ∈ ynI N X η, ‖h n‖ ≤ 500*N*qSmall N η) :
    qErr (ynI N X η) f g ≤ qBudget N η := by
  obtain ⟨hn,hl,hm,_⟩ := qScale w
  calc
    _ ≤ ∑ n ∈ ynI N X η, ‖h n‖*(2/Real.sqrt N) := by
      refine sum_le_sum fun n h' => ?_
      rw [hh n h',norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (qRoot w h') (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2/Real.sqrt N)).trans_eq ?_
      unfold qBudget
      rw [← mul_div_assoc,div_eq_iff (by positivity)]
      nlinarith only [congrArg (fun x : ℝ => 1000*x*qSmall N η) (Real.sq_sqrt hn.le)]
private lemma qToneErr (w : QWindow N X η J) (s : ℝ → ℝ) (hs : ∀ y, |s y-y| ≤ 1) :
    qErr (ynI N X η) (qTone X J s) (qTone X J id) ≤ qBudget N η := by
  refine qLiftErr w _ _ (fun n => qSum X J s n-qSum X J id n) ?_ (qSumErr w s hs)
  intro n _
  unfold qTone
  ring
private lemma qPhiErr (w : QWindow N X η J) :
    qErr (ynI N X η) (qPhi X J) (qTone X J id) ≤ qBudget N η := by
  obtain ⟨hn,hl,hm,_⟩ := qScale w
  have he := w.he0
  refine qLiftErr w _ _ (fun n => ((ynS X n:ℂ)-1)*qSum X J id n) ?_ ?_
  · intro n _
    unfold qPhi qTone;ring
  calc
    _ ≤ ∑ _n ∈ ynI N X η, 2*η^2*qM N := by
      refine sum_le_sum fun n h => ?_
      rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      refine mul_le_mul (ynSerr w.hx (by linarith [w.hl]) he w.he h) ?_ (norm_nonneg _) (by positivity)
      refine (norm_sum_le _ _).trans ?_
      simpa only [norm_mul,Complex.norm_natCast,ntPn,mul_one] using
        (show ∑ y ∈ J, (znM y:ℝ) ≤ qM N from w.mass)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hk := mul_le_mul_of_nonneg_right (noCard w.hn w.hp) (show 0 ≤ 2*η^2*qM N by positivity)
      unfold qSmall
      nlinarith only [hk,show 0 ≤ (N:ℝ)*η^3*qM N by positivity,
        show 0 ≤ (N:ℝ)*Real.sqrt (η^3*qM N)*Real.log N by positivity]

end

section
variable {N : ℕ} {X η C : ℝ} {J : Finset ℝ}
private def qHar (J : Finset ℝ) := ∑ y ∈ J,(znM y:ℝ)/y
private def qRowCost (C : ℝ) (N : ℕ) (J : Finset ℝ) :=
  (400*(C+1)*Real.sqrt N*Real.log N^4)*qHar J
private lemma qHarPos (w : QWindow N X η J) : 0 ≤ qHar J :=
  sum_nonneg fun y hy => div_nonneg (by positivity) (by linarith [(w.range y hy).1])
private lemma qRowPos (w : QWindow N X η J) (hc : 0 < C) : 0 ≤ qRowCost C N J :=
  mul_nonneg (by positivity) (qHarPos w)

private lemma qPlane {X t C : ℝ} {a b : ℕ} (H : noHyp C) (hc : 0 < C)
    (hx : 4 ≤ X) (ht : 0 < t) (ht' : t ≤ 3*Real.sqrt X)
    (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X) :
    ‖∑ n ∈ Icc a b,noL n*ynF X t n‖ ≤ 2*C*Real.log X^4+152*Real.sqrt X/t := by
  have hp : 0 < X := by linarith
  let w (i : ℕ) := (Real.sqrt i)⁻¹
  have hm (i : ℕ) (hi : a ≤ i) : w (i+1) ≤ w i := by
    have hi' : (0:ℝ) < i := (show (0:ℝ)<X/2 by positivity).trans_le (ha.trans (Nat.cast_le.mpr hi))
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ i)))
  have h := ynWeighted hab w (fun n => noL n*ntP t n) (by intro i;unfold w;positivity) hm
    (by positivity : 0 ≤ C*Real.sqrt X*Real.log X^4+76*X/t) (fun j hj hj' =>
      noPlain H hx ht ht' ha hj ((Nat.cast_le.mpr hj').trans hb))
  have he : (∑ n ∈ Icc a b,noL n*ynF X t n) =
      (∑ n ∈ Icc a b,noL n*ntP t n*(w n:ℂ))*ntP (-t) X := by
    rw [sum_mul]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : 0 < (n:ℝ) := by linarith [show (a:ℝ) ≤ n from Nat.cast_le.mpr (mem_Icc.mp hn).1]
    have hv : ntP t ((n:ℝ)/X) = ntP t n*ntP (-t) X := by
      rw [ntP,ntP,ntP,← Complex.exp_add,Real.log_div hn0.ne' hp.ne']
      congr 1;push_cast;ring
    rw [ynF,hv,div_eq_mul_inv]
    unfold w;push_cast;ring
  rw [he,norm_mul,ntPn,mul_one]
  refine h.trans ((mul_le_mul_of_nonneg_left (ynRoot hx ha) (by positivity)).trans_eq ?_)
  field_simp
  <;> nlinarith only [Real.sq_sqrt hp.le]
private lemma qPlaneRow {N : ℕ} {X η C t y : ℝ} (H : noHyp C) (hc : 0 < C)
    (hx : 4 ≤ X) (hn : (N:ℝ) = 2*X) (he : η ≤ 1/2)
    (hy : 10 ≤ y) (hy' : y ≤ Real.sqrt N) (ht : |t-y| ≤ 1) (n : ℕ) :
    ‖noRow N (ynI N X η) (ynF X t) n‖ ≤
      2*C*Real.log N^4+304*Real.sqrt N/y := by
  have h0 : 0 < X := by linarith
  have h1 : 0 < y := by linarith
  have h2 := abs_le.mp ht
  have ht0 : 0 < t := by linarith
  have ht' : t ≤ 3*Real.sqrt X := by
    have h3 : Real.sqrt N ≤ 2*Real.sqrt X := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt h0.le]
      exact ⟨by positivity,by linarith⟩
    linarith [Real.one_le_sqrt.mpr (show 1 ≤ X by linarith)]
  unfold noRow
  by_cases hs : ((ynI N X η).filter fun m => n+m ≤ N).Nonempty
  · obtain ⟨a,b,ha,hb,hab,hI⟩ := ynRange hs
    rw [hI]
    refine (qPlane H hc hx ht0 ht' (ynBand hx he ha).1 hab (ynBand hx he hb).2).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
        (Real.log_le_log h0 (by linarith)) 4) (by positivity)
    rw [div_le_div_iff₀ ht0 h1]
    have hp := Real.sqrt_le_sqrt (show X ≤ N by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hp h1.le,
      mul_le_mul_of_nonneg_left (show y ≤ 2*t by linarith) (Real.sqrt_nonneg (N:ℝ))]
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero];positivity
private lemma qToneRow (w : QWindow N X η J) (H : noHyp C) (hc : 0 < C)
    (s : ℝ → ℝ) (hs : ∀ y, |s y-y| ≤ 1) (n : ℕ) :
    ‖noRow N (ynI N X η) (qTone X J s) n‖ ≤ qRowCost C N J := by
  have eq : noRow N (ynI N X η) (qTone X J s) n =
      ∑ y ∈ J, -(znM y:ℂ)*noRow N (ynI N X η) (ynF X (s y)) n := by
    unfold noRow
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [qTone,qSum,← sum_neg_distrib,sum_div,mul_sum]
    exact sum_congr rfl fun y _ => by unfold ynF;ring
  rw [eq,qRowCost,qHar,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
  rw [norm_mul,norm_neg,Complex.norm_natCast]
  obtain ⟨h1,h2⟩ := w.range y hy
  have h3 : 0 < y := by linarith
  have h4 : 1 ≤ Real.sqrt N/y := (one_le_div h3).mpr h2
  have hl : 1 ≤ Real.log N^4 := one_le_pow₀ w.hlN
  have hrow := qPlaneRow (η:=η) H hc w.hx w.hn (by linarith [w.he]) h1 h2 (hs y) n
  refine (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ (znM y:ℝ))).trans ?_
  rw [show 400*(C+1)*Real.sqrt N*Real.log N^4*((znM y:ℝ)/y) =
    (znM y:ℝ)*(400*(C+1)*Real.log N^4*(Real.sqrt N/y)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have t := mul_le_mul_of_nonneg_left h4 (show 0 ≤ C*Real.log N^4 by positivity)
  have u := mul_le_mul_of_nonneg_right hl (show 0 ≤ Real.sqrt N/y by positivity)
  rw [mul_div_assoc 304]
  nlinarith only [t,u,show 0 ≤ C*Real.log N^4 by positivity,show 0 ≤ Real.sqrt N/y by positivity]

private lemma qPhiRow (w : QWindow N X η J) (H : noHyp C) (hc : 0 < C) (n : ℕ) :
    ‖noRow N (ynI N X η) (qPhi X J) n‖ ≤ qRowCost C N J := by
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
  unfold noRow
  simp_rw [eq,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (f:=fun m u => noL m*qTone X J (s u) m)
    (fun m _ => (continuous_const.mul (ct m)).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=qRowCost C N J) ?_).trans_eq (by norm_num)
  intro u hu
  refine qToneRow w H hc (s u) ?_ n
  intro y
  rw [Set.uIoc_of_le (by norm_num : (-1/2:ℝ) ≤ 1/2)] at hu
  have hu' : |u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],hu.2⟩
  simp only [s,ynShift,add_sub_cancel_left]
  rw [abs_div,abs_of_pos (by linarith [w.hl] : 0 < Real.log X),div_le_iff₀ (by linarith [w.hl]),
    abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  nlinarith [Real.pi_le_four,Real.pi_pos,w.hl]

end

section
variable {N : ℕ} {X η C : ℝ} {J : Finset ℝ}
private def qδ (X : ℝ) := 2*Real.pi/Real.log X
private def qR (c : ℝ) := Complex.exp (Complex.I*((2*Real.pi*c:ℝ):ℂ))
private def qMod (c : ℝ) (f : ℕ → ℂ) (n : ℕ) := qR c*f n + conj (qR c*f n)
private def qS (X c : ℝ) (y : ℝ) := noS (qδ X) y c
private def qP (X : ℝ) (J : Finset ℝ) (c : ℝ) (n : ℕ) := noP (qδ X) J 1 c 0 n
private def qU (X : ℝ) (J : Finset ℝ) := qTone X J id
private lemma qUnit (c : ℝ) : ‖qR c‖ = 1 := by simp [qR,Complex.norm_exp]
private lemma qSdist (w : QWindow N X η J) (c y : ℝ) : |qS X c y-y| ≤ 1 := by
  have hl : 0 < Real.log X := by linarith [w.hl]
  exact noShift (by positivity) ((div_le_one hl).mpr (by linarith [Real.pi_le_four,w.hl])) y c
private lemma qRotate (hx : 4 ≤ X) (hl : 8 ≤ Real.log X) (c y : ℝ) {n : ℕ} (hn : 0 < n) :
    ntP (qS X c y) n = qR c*ntP (qS X c y) ((n:ℝ)/X) := by
  have hx0 : 0 < X := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl0 : 0 < Real.log X := by linarith
  let k := ⌊y/qδ X-c+1/2⌋
  have he : qS X c y*Real.log X = 2*Real.pi*((k:ℝ)+c) := by
    change (2*Real.pi/Real.log X*((k:ℝ)+c))*Real.log X = _
    field_simp
  rw [qR,ntP,ntP,Real.log_div hn0.ne' hx0.ne',← Complex.exp_add]
  rw [show Complex.I*((qS X c y * Real.log n:ℝ):ℂ) =
      Complex.I*((2*Real.pi*c:ℝ):ℂ)+Complex.I*((qS X c y*(Real.log n-Real.log X):ℝ):ℂ)+
      (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by
        rw [mul_sub,he];push_cast;ring,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
private lemma qHalf (c : ℝ) : qR (c+1/2) = -qR c := by
  unfold qR
  rw [show Complex.I*((2*Real.pi*(c+1/2):ℝ):ℂ) =
    Complex.I*((2*Real.pi*c:ℝ):ℂ)+(Real.pi:ℂ)*Complex.I by push_cast;ring,
    Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
private lemma qCos (t : ℝ) (n : ℕ) :
    ntP t n+conj (ntP t n) = 2*(Real.cos (t*Real.log n):ℂ) := by
  rw [Complex.add_conj]
  have h : (ntP t n).re = Real.cos (t*Real.log n) := by
    rw [ntP,Complex.exp_re]
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_im,zero_mul,one_mul,zero_sub,neg_zero,zero_add,Real.exp_zero]
  rw [h]
  push_cast
  <;> ring
private lemma qModSum (hx : 4 ≤ X) (hl : 8 ≤ Real.log X) (J : Finset ℝ) (c : ℝ) {n : ℕ} (hn : 0 < n) :
    qMod c (qTone X J (qS X c)) n =
      ∑ y ∈ J, -(znM y:ℂ)/(Real.sqrt n:ℂ)*(2*(Real.cos (qS X c y*Real.log n):ℂ)) := by
  have eq : qR c*qTone X J (qS X c) n =
      ∑ y ∈ J,-(znM y:ℂ)/(Real.sqrt n:ℂ)*ntP (qS X c y) n := by
    rw [qTone,qSum,← sum_neg_distrib,sum_div,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [qRotate hx hl c y hn];ring
  rw [qMod,eq,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← qCos,map_mul,map_div₀,map_neg,map_natCast,Complex.conj_ofReal,mul_add]
private lemma qPEq (w : QWindow N X η J) (c : ℝ) {n : ℕ} (hn : n ∈ ynI N X η) :
    qP X J c n = (qMod c (qTone X J (qS X c)) n+
      qMod c (qTone X J (qS X (c+1/2))) n)/2 := by
  have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
  have eq (f : ℕ → ℂ) : qMod c f n = -qMod (c+1/2) f n := by
    simp only [qMod,qHalf,neg_mul,map_neg];ring
  rw [eq (qTone X J (qS X (c+1/2))),qModSum w.hx w.hl _ _ hn',qModSum w.hx w.hl _ _ hn']
  unfold qP noP
  simp only [show (1:ℕ) ≠ 0 by decide,ite_false,neg_one_mul,← sum_neg_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  unfold noAtom qS
  simp only [show (0:ℕ) ≠ 1 by decide,ite_false,add_zero]
  push_cast
  ring

private lemma qModErr (c : ℝ) (f g : ℕ → ℂ) (n : ℕ) :
    ‖qMod c f n-qMod c g n‖ ≤ 2*‖f n-g n‖ := by
  unfold qMod
  rw [show qR c*f n + conj (qR c*f n) - (qR c*g n + conj (qR c*g n)) =
      qR c*(f n-g n)+conj (qR c*(f n-g n)) by rw [mul_sub,map_sub];ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [Complex.norm_conj,norm_mul,qUnit,one_mul,two_mul]

private lemma qPErr (w : QWindow N X η J) (c : ℝ) :
    qErr (ynI N X η) (qP X J c) (qMod c (qU X J)) ≤ 2*qBudget N η := by
  let f := fun t => qTone X J (qS X t)
  have aux (t : ℝ) := qToneErr w (qS X t) (qSdist w t)
  rw [two_mul]
  refine le_trans ?_ (add_le_add (aux c) (aux (c+1/2)))
  unfold qErr
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  rw [qPEq w c hn]
  let u := qMod c (qU X J) n
  rw [show (qMod c (f c) n + qMod c (f (c+1/2)) n)/2-u =
      ((qMod c (f c) n-u)+(qMod c (f (c+1/2)) n-u))/2 by ring,norm_div,Complex.norm_ofNat]
  refine (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_
  refine (norm_add_le _ _).trans ((add_le_add (qModErr c (f c) (qU X J) n)
    (qModErr c (f (c+1/2)) (qU X J) n)).trans_eq ?_)
  unfold f qU;ring

private lemma qModRow (N : ℕ) (I : Finset ℕ) (c : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖noRow N I (qMod c f) n‖ ≤ 2*‖noRow N I f n‖ := by
  have eq : noRow N I (qMod c f) n = qR c*noRow N I f n + conj (qR c*noRow N I f n) := by
    rw [noRow,noRow,mul_sum,map_sum,← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [qMod,map_mul,noL,Complex.conj_ofReal]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans_eq ?_
  rw [Complex.norm_conj,norm_mul,qUnit,one_mul,two_mul]
private lemma qPRow (w : QWindow N X η J) (H : noHyp C) (hc : 0 < C) (c : ℝ) (n : ℕ) :
    ‖noRow N (ynI N X η) (qP X J c) n‖ ≤ 2*qRowCost C N J := by
  let f := fun t => qTone X J (qS X t)
  let B := fun t => noRow N (ynI N X η) (qMod c (f t)) n
  have h (t : ℝ) : ‖B t‖ ≤ 2*qRowCost C N J :=
    (qModRow _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (qToneRow w H hc _ (qSdist w t) _) (by norm_num))
  have eq : noRow N (ynI N X η) (qP X J c) n = (B c + B (c+1/2))/2 := by
    unfold B noRow
    rw [← sum_add_distrib,sum_div]
    refine sum_congr rfl fun m hm => ?_
    rw [qPEq w c (mem_filter.mp hm).1]
    unfold f;ring
  rw [eq,norm_div,Complex.norm_ofNat]
  refine (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_
  exact (norm_add_le _ _).trans ((add_le_add (h _) (h _)).trans_eq (by ring))

end

section
private def snNice (f : ℝ → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

private lemma snConst (z : ℂ) : snNice (fun _ => z) :=
  ⟨measurable_const,‖z‖,fun _ => le_rfl⟩

private lemma snAdd {f g : ℝ → ℂ} (h : snNice f) (k : snNice g) :
    snNice (fun c => f c + g c) := by
  obtain ⟨hf,A,ha⟩ := h
  obtain ⟨hg,B,hb⟩ := k
  exact ⟨hf.add hg,A+B,fun x => (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

private lemma snMul {f g : ℝ → ℂ} (h : snNice f) (k : snNice g) :
    snNice (fun c => f c * g c) := by
  obtain ⟨hf,A,ha⟩ := h
  obtain ⟨hg,B,hb⟩ := k
  refine ⟨hf.mul hg,A*B,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (ha x))

private lemma snSub {f g : ℝ → ℂ} (h : snNice f) (k : snNice g) :
    snNice (fun c => f c - g c) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using snAdd h (snMul (snConst (-1)) k)

private lemma snSum {ι : Type} (I : Finset ι) {f : ℝ → ι → ℂ}
    (h : ∀ i, snNice (fun c => f c i)) : snNice (fun c => ∑ i ∈ I, f c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact snConst _
  | @insert i s hi ih => simp only [sum_insert hi]; exact snAdd (h i) ih

private lemma snShift {f : ℝ → ℂ} (hf : snNice f) (a : ℝ) :
    snNice (fun c => f (c+a)) := by
  obtain ⟨hm,A,h⟩ := hf
  exact ⟨hm.comp (measurable_id.add measurable_const),A,fun x => h _⟩

private def snE (c : ℝ) := Complex.exp (Complex.I * ((-4*Real.pi*c:ℝ):ℂ))
private def snH (f : ℝ → ℂ) := ∫ c in Set.Icc (0:ℝ) 1, f c * snE c

private lemma snInt {f : ℝ → ℂ} (hf : snNice f) :
    IntegrableOn (fun c => f c * snE c) (Set.Icc (0:ℝ) 1) := by
  obtain ⟨hm,A,h⟩ := hf
  have he : Measurable snE := by unfold snE; fun_prop
  apply Integrable.mono' (integrableOn_const (C := A) measure_Icc_lt_top.ne)
    (hm.mul he).aestronglyMeasurable
  filter_upwards with c
  change ‖f c * snE c‖ ≤ A
  simpa [snE,norm_mul,Complex.norm_exp] using h c

private lemma snHadd {f g : ℝ → ℂ} (hf : snNice f) (hg : snNice g) :
    snH (fun c => f c + g c) = snH f + snH g := by
  simp only [snH,add_mul]
  exact integral_add (snInt hf) (snInt hg)

private lemma snHmul (a : ℂ) (f : ℝ → ℂ) :
    snH (fun c => a * f c) = a * snH f := by
  simp only [snH,mul_assoc,integral_const_mul]

private lemma snHsum (s : Finset ℕ) {f : ℝ → ℕ → ℂ} (hf : ∀ i, snNice (fun c => f c i)) :
    snH (fun c => ∑ i ∈ s, f c i) = ∑ i ∈ s, snH (fun c => f c i) := by
  simp only [snH,sum_mul]
  exact integral_finsetSum s (f := fun i c => f c i * snE c) (fun i _ => snInt (hf i))

private lemma snCos (f : ℝ → ℝ) (h : Measurable f) :
    snNice (fun c => (Real.cos (f c) : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp (Real.measurable_cos.comp h),1,fun c => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

variable {N : ℕ} {X η C : ℝ} {J : Finset ℝ}
private def qE (c : ℝ) := Complex.exp (Complex.I*((-2*Real.pi*c:ℝ):ℂ))
private def qF (X : ℝ) (J : Finset ℝ) (n : ℕ) :=
  ∫ c in Set.Icc (0:ℝ) 1,qP X J c n*qE c
private lemma qPi (X : ℝ) (J : Finset ℝ) (n : ℕ) : snNice (fun c => qP X J c n) := by
  have atom (y : ℝ) : snNice (fun c => noAtom (qδ X) y c 0 n) := by
    simp only [noAtom,show (0:ℕ) ≠ 1 by decide,ite_false,add_zero,Complex.ofReal_mul,Complex.ofReal_sub]
    exact snMul (snConst _) (snSub (snCos (fun c => noS (qδ X) y c*Real.log n)
      (by unfold noS;fun_prop)) (snConst _))
  have sum := snSum J (f:=fun c y => noAtom (qδ X) y c 0 n) atom
  simp only [qP,noP,show (1:ℕ) ≠ 0 by decide,ite_false,neg_one_mul,← sub_eq_add_neg,div_eq_mul_inv]
  exact snMul (snSub sum (snShift sum (1/2))) (snConst _)
private lemma qNiceInt {f : ℝ → ℂ} (hf : snNice f) : IntegrableOn f (Set.Icc (0:ℝ) 1) := by
  obtain ⟨hm,A,h⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable A (.of_forall h)
private lemma qEone (c : ℝ) : ‖qE c‖ = 1 := by simp [qE,Complex.norm_exp]
private lemma qFn (X : ℝ) (J : Finset ℝ) (n : ℕ) :
    snNice (fun c => qP X J c n*qE c) :=
  snMul (qPi X J n) (show snNice qE from ⟨by unfold qE;fun_prop,1,fun c => (qEone c).le⟩)
private lemma qMi (f : ℕ → ℂ) (n : ℕ) : snNice (fun c => qMod c f n) := by
  have hm : Continuous (fun c => qMod c f n) := by unfold qMod qR;fun_prop
  refine ⟨hm.measurable,2*‖f n‖,fun c => (norm_add_le _ _).trans_eq ?_⟩
  rw [Complex.norm_conj,norm_mul,qUnit,one_mul,two_mul]
private lemma qDi (N : ℕ) (I : Finset ℕ) (f : ℝ → ℕ → ℂ)
    (hf : ∀ n,snNice (fun c => f c n)) :
    snNice (fun c => noD N I (f c) (f c)) := by
  unfold noD
  refine snSum I (fun n => snSum I (fun m => ?_))
  by_cases h : n+m ≤ N
  · simp only [h,ite_true]
    exact snMul (snMul (snConst _) (hf n)) (hf m)
  simp only [h,ite_false];exact snConst _
private lemma qVan (k : ℤ) (hk : k ≠ 0) :
    (∫ c in Set.Icc (0:ℝ) 1,Complex.exp (((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I))*(c:ℂ))) = 0 := by
  have hi : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex (mul_ne_zero hi (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero))]
  simp [Complex.exp_int_mul_two_pi_mul_I]
private lemma qV1 : (∫ c in Set.Icc (0:ℝ) 1,snE c) = 0 := by
  refine Eq.trans ?_ (qVan (-2) (by decide))
  apply setIntegral_congr_fun measurableSet_Icc
  intro c _
  unfold snE
  congr 1;push_cast;ring
private lemma qV2 : (∫ c in Set.Icc (0:ℝ) 1,snE c * snE c) = 0 := by
  refine Eq.trans ?_ (qVan (-4) (by decide))
  apply setIntegral_congr_fun measurableSet_Icc
  intro c _
  dsimp only
  rw [snE,← Complex.exp_add]
  congr 1;push_cast;ring
private lemma qRinv (c : ℝ) : conj (qR c) = qE c ∧ qR c*qE c = 1 ∧ qE c*qE c = snE c := by
  unfold qR qE snE
  refine ⟨?_,?_,?_⟩
  · rw [← Complex.exp_conj];congr 1
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast;ring
  · rw [← Complex.exp_add,← Complex.exp_zero];congr 1;push_cast;ring
  rw [← Complex.exp_add];congr 1;push_cast;ring

private lemma qRcancel (c : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    qMod c f n * qE c = f n + conj (f n)*snE c := by
  obtain ⟨h,e,k⟩ := qRinv c
  rw [qMod,map_mul,h,← k]
  rw [add_mul, mul_right_comm (qR c) (f n),e];ring
private lemma qOrth (a b d : ℂ) :
    (∫ c in Set.Icc (0:ℝ) 1, a + b*snE c + d*(snE c*snE c)) = a := by
  have h : Continuous snE := by unfold snE;fun_prop
  have hb : Continuous (fun c => b*snE c) := continuous_const.mul h
  have hd : Continuous (fun c => d*(snE c*snE c)) := continuous_const.mul (h.mul h)
  have ha : Continuous (fun c => a + b*snE c) := continuous_const.add hb
  rw [integral_add (f:=fun c => a + b*snE c) (g:=fun c => d*(snE c*snE c))
      ha.integrableOn_Icc hd.integrableOn_Icc,
    integral_add (f:=fun _ => a) (g:=fun c => b*snE c)
      (integrableOn_const measure_Icc_lt_top.ne) hb.integrableOn_Icc,
    integral_const_mul,integral_const_mul,qV1,qV2,setIntegral_const,Real.volume_real_Icc]
  norm_num
private lemma qOrthOne (f : ℕ → ℂ) (n : ℕ) :
    (∫ c in Set.Icc (0:ℝ) 1, qMod c f n*qE c) = f n := by
  simpa only [qRcancel,zero_mul,add_zero] using qOrth (f n) (conj (f n)) 0
private lemma qOrthTwo (f : ℕ → ℂ) (i j : ℕ) :
    snH (fun c => qMod c f i*qMod c f j) = f i*f j := by
  refine Eq.trans ?_ (qOrth (f i*f j) (f i*conj (f j)+conj (f i)*f j) (conj (f i)*conj (f j)))
  unfold snH
  apply setIntegral_congr_fun measurableSet_Icc
  intro c _
  dsimp only
  rw [show qMod c f i*qMod c f j*snE c = (qMod c f i*qE c)*(qMod c f j*qE c) by
    rw [← (qRinv c).2.2];ring, qRcancel,qRcancel]
  ring

private lemma qHmod (N : ℕ) (I : Finset ℕ) (f : ℕ → ℂ) :
    snH (fun c => noD N I (qMod c f) (qMod c f)) = noD N I f f := by
  let A := fun i j => ((vonMangoldt i*vonMangoldt j:ℝ):ℂ)
  let term := fun (i j : ℕ) (c : ℝ) => if i+j ≤ N then A i j*qMod c f i*qMod c f j else 0
  have nice (i j) : snNice (term i j) := by
    unfold term
    by_cases h : i+j ≤ N
    · simp only [h,ite_true]
      exact snMul (snMul (snConst _) (qMi f i)) (qMi f j)
    simp only [h,ite_false]
    exact snConst _
  change snH (fun c => ∑ i ∈ I, ∑ j ∈ I, term i j c) = _
  rw [snHsum I (f:=fun c i => ∑ j ∈ I, term i j c) (fun i => snSum I (f:=fun c j => term i j c) (nice i))]
  refine sum_congr rfl fun i _ => ?_
  rw [snHsum I (f:=fun c j => term i j c) (nice i)]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i+j ≤ N
  · simp only [term,h,ite_true,mul_assoc]
    exact (snHmul (A i j) (fun c => qMod c f i*qMod c f j)).trans (congrArg (A i j * ·) (qOrthTwo f i j))
  simp [term,h,snH]

end

section
variable {N : ℕ} {X η C : ℝ} {J : Finset ℝ}
private lemma qFR (w : QWindow N X η J) (H : noHyp C) (hc : 0 < C) (n : ℕ) :
    ‖noRow N (ynI N X η) (qF X J) n‖ ≤ 2*qRowCost C N J := by
  have eq : noRow N (ynI N X η) (qF X J) n =
      ∫ c in Set.Icc (0:ℝ) 1,noRow N (ynI N X η) (qP X J c) n*qE c := by
    unfold noRow qF
    simp_rw [sum_mul,mul_assoc]
    rw [integral_finsetSum _ (f:=fun m c => noL m*(qP X J c m*qE c))
      (fun m _ => qNiceInt (snMul (snConst _) (qFn X J m)))]
    exact sum_congr rfl fun _ _ => (integral_const_mul _ _).symm
  rw [eq]
  refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top) (C:=2*qRowCost C N J) ?_).trans_eq (by rw [Real.volume_real_Icc];norm_num)
  intro c _
  rw [norm_mul,qEone,mul_one]
  exact qPRow w H hc c n

private lemma qFE (w : QWindow N X η J) :
    qErr (ynI N X η) (qF X J) (qU X J) ≤ 2*qBudget N η := by
  let f := fun (n : ℕ) (c : ℝ) => qP X J c n*qE c - qMod c (qU X J) n*qE c
  have fi (n) : IntegrableOn (f n) (Set.Icc (0:ℝ) 1) :=
    qNiceInt (snSub (qFn _ _ _) (snMul (qMi _ _) (show snNice qE from
      ⟨by unfold qE;fun_prop,1,fun c => (qEone c).le⟩)))
  have eq (n) : qF X J n - qU X J n = ∫ c in Set.Icc (0:ℝ) 1, f n c := by
    unfold f
    rw [integral_sub (qNiceInt (qFn X J n)) (qNiceInt (snMul (qMi _ _) (show snNice qE from
      ⟨by unfold qE;fun_prop,1,fun c => (qEone c).le⟩))), qOrthOne]
    rfl
  unfold qErr
  simp_rw [eq]
  refine (sum_le_sum (s:=ynI N X η) (fun n _ => norm_integral_le_integral_norm
    (μ:=volume.restrict (Set.Icc (0:ℝ) 1)) (f n))).trans ?_
  rw [← integral_finsetSum _ (f:=fun n c => ‖f n c‖) (fun n _ => (fi n).norm)]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top) (C:=2*qBudget N η) ?_).trans_eq (by rw [Real.volume_real_Icc];norm_num)
  intro c _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simp only [f,← sub_mul,norm_mul,qEone,mul_one]
  exact qPErr w c

private def qFactor (N : ℕ) (η C : ℝ) (J : Finset ℝ) :=
  Real.log N*qBudget N η*qRowCost C N J
private lemma qDerr (w : QWindow N X η J) (hc : 0 < C)
    (f g : ℕ → ℂ) (e : qErr (ynI N X η) f g ≤ 2*qBudget N η)
    (r : ∀ n, ‖noRow N (ynI N X η) f n‖ ≤ 2*qRowCost C N J)
    (s : ∀ n, ‖noRow N (ynI N X η) g n‖ ≤ 2*qRowCost C N J) :
    ‖noD N (ynI N X η) f f-noD N (ynI N X η) g g‖ ≤ 8*qFactor N η C J := by
  have hl := (qScale w).2.1
  have hq := qRowPos w hc
  have aux (k : ℕ → ℂ) (h : ∀ n, ‖noRow N (ynI N X η) k n‖ ≤ 2*qRowCost C N J) :
      ‖noD N (ynI N X η) (f-g) k‖ ≤ 4*qFactor N η C J := by
    rw [noDrow]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ ynI N X η,Real.log N*‖f n-g n‖*(2*qRowCost C N J) := by
        refine sum_le_sum fun n hn => ?_
        rw [norm_mul,norm_mul,Pi.sub_apply]
        have ha := mem_Icc.mp (mem_filter.mp hn).1
        have hL : ‖noL n‖ ≤ Real.log N := by
          rw [noL,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (vonMangoldt_nonneg)]
          exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast ha.1) (Nat.cast_le.mpr ha.2))
        exact mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) (h n) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← sum_mul,← mul_sum]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hl.le)
          (by positivity : 0 ≤ 2*qRowCost C N J)).trans_eq ?_
        unfold qFactor;ring
  rw [noSplit]
  exact (norm_add_le _ _).trans ((add_le_add (aux f r) (aux g s)).trans_eq (by ring))
private def qD (N : ℕ) (X η : ℝ) (f : ℕ → ℂ) := noD N (ynI N X η) f f
private def qH (N : ℕ) (X η : ℝ) (J : Finset ℝ) :=
  snH (fun c => qD N X η (qP X J c))
private lemma qBlock (w : QWindow N X η J) (H : noHyp C) (hc : 0 < C) :
    ‖qD N X η (qF X J)-qD N X η (qPhi X J)‖ +
      ‖qH N X η J-qD N X η (qF X J)‖ ≤ 32*qFactor N η C J := by
  let I := ynI N X η
  let u := qU X J
  have hq := qRowPos w hc
  have hu (n : ℕ) : ‖noRow N I u n‖ ≤ qRowCost C N J :=
    qToneRow w H hc id (by intro y;simp) n
  have ef : ‖qD N X η (qF X J)-qD N X η u‖ ≤ 8*qFactor N η C J :=
    qDerr w hc _ _ (qFE w) (qFR w H hc) (fun n => (hu n).trans (by linarith))
  have ep : ‖qD N X η (qPhi X J)-qD N X η u‖ ≤ 8*qFactor N η C J :=
    qDerr w hc _ _ ((qPhiErr w).trans (by linarith [qPos w]))
      (fun n => (qPhiRow w H hc n).trans (by linarith)) (fun n => (hu n).trans (by linarith))
  have eh : ‖qH N X η J-qD N X η u‖ ≤ 8*qFactor N η C J := by
    change ‖snH (fun c => noD N I (qP X J c) (qP X J c))-noD N I u u‖ ≤ _
    rw [← qHmod N I u,snH,snH,← integral_sub
      (snInt (qDi N I (qP X J) (qPi X J)))
      (snInt (qDi N I (fun c => qMod c u) (qMi u)))]
    refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
      (C:=8*qFactor N η C J) ?_).trans_eq (by rw [Real.volume_real_Icc];norm_num)
    intro c _
    rw [← sub_mul,norm_mul,show ‖snE c‖ = 1 by simp [snE,Complex.norm_exp],mul_one]
    exact qDerr w hc _ _ (qPErr w c) (qPRow w H hc c) (fun n =>
      (qModRow N I c u n).trans (mul_le_mul_of_nonneg_left (hu n) (by norm_num)))
  refine (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (qD N X η u) _)
    (norm_sub_le_norm_sub_add_norm_sub _ (qD N X η u) _)).trans ?_
  rw [norm_sub_rev (qD N X η u) (qD N X η (qPhi X J)),
    norm_sub_rev (qD N X η u) (qD N X η (qF X J))]
  linarith

end

section
private lemma qLimitAux (N : ℕ) (hN : 0 < (N:ℝ)) (hl : 1 ≤ Real.log N)
    (C ε δ : ℝ) (hc : 0 < C) (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : δ ≤ ε/(307200000*(C+1)))
    (h : Real.log N^13 ≤ δ^2/2 * (N:ℝ)^(1/20:ℝ)) :
    153600000*(C+1)*qSmall N ((N:ℝ)^(-1/10:ℝ))*Real.log N^4 ≤ ε := by
  let v := ((N:ℝ)^(-1/10:ℝ))^3*qM N
  have hl0 : 0 < Real.log N := by linarith
  have hv : 0 ≤ v := by unfold v qM;positivity
  have h1 : v*Real.log N^10 ≤ δ^2 := by
    have eq : v*Real.log N^10 = 2*((N:ℝ)^(1/20:ℝ))⁻¹*Real.log N^13 := by
      unfold v qM
      rw [← Real.rpow_mul_natCast hN.le,← Real.rpow_neg hN.le,
        show -(1/20:ℝ) = (-1/10:ℝ)*((3:ℕ):ℝ)+1/4 by norm_num,Real.rpow_add hN]
      ring
    rw [eq]
    have hp : 0 < (N:ℝ)^(1/20:ℝ) := by positivity
    field_simp
    <;> linarith
  have h2 : Real.sqrt v * Real.log N^5 ≤ δ := by
    refine le_of_sq_le_sq ?_ hd.le
    rw [mul_pow,Real.sq_sqrt hv,← pow_mul];exact h1
  have h3 : v*Real.log N^4 ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (show 4 ≤ 10 by decide)) hv).trans ?_
    nlinarith
  have h4 : qSmall N ((N:ℝ)^(-1/10:ℝ))*Real.log N^4 ≤ 2*δ := by
    change (v+Real.sqrt v*Real.log N)*_ ≤ _
    linarith
  have h5 := (le_div_iff₀ (by positivity : 0 < 307200000*(C+1))).mp he
  linarith only [h5,mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 153600000*(C+1))]
private lemma qLarge (C ε : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 100 ≤ N ∧
      let A := (N:ℝ)^(1/4:ℝ)
      let X := (N:ℝ)/2
      let η := (N:ℝ)^(-1/10:ℝ)
      10 ≤ A ∧ 12 ≤ Real.log A ∧ A+10 ≤ Real.sqrt N/4 ∧
      4 ≤ X ∧ 8 ≤ Real.log X ∧ 2 ≤ Real.log N ∧ η ≤ 1/5 ∧ 2 ≤ X*η ∧
      153600000*(C+1)*qSmall N η*Real.log N^4 ≤ ε := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA : Tendsto (fun N : ℕ => (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hn
  have hx : Tendsto (fun N : ℕ => (N:ℝ)/2) atTop atTop :=
    hn.atTop_div_const (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hn
  let δ := min 1 (ε/(307200000*(C+1)))
  have hd : 0 < δ := by unfold δ;positivity
  have hs := (isLittleO_log_rpow_rpow_atTop 13 (by norm_num : (0:ℝ)<1/20)).bound
    (by positivity : (0:ℝ) < δ^2/2)
  filter_upwards [eventually_ge_atTop 100,hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 8),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 2),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/5)),
    hn.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).eventually_ge_atTop 4),
    hn.eventually hs] with N hN ha hal hxl hnl het hxp h
  have h0 : (0:ℝ) < N := by positivity
  have h1 : (100:ℝ) ≤ N := by exact_mod_cast hN
  have hsq : ((N:ℝ)^(1/4:ℝ))^2 = Real.sqrt N := by
    rw [← Real.rpow_mul_natCast h0.le,Real.sqrt_eq_rpow]
    norm_num
  refine ⟨hN,by linarith,hal,by nlinarith,by linarith,hxl,hnl,?_,?_,?_⟩
  · rw [neg_div]
    exact le_of_lt het
  · have hh : (N:ℝ)*(N:ℝ)^(-1/10:ℝ) = (N:ℝ)^(9/10:ℝ) := by
      rw [show (9/10:ℝ) = 1+ -1/10 by norm_num,Real.rpow_add h0,Real.rpow_one]
    linarith
  have hl0 : 0 < Real.log N := by linarith
  simp only [Real.norm_eq_abs,show Real.log N ^ (13:ℝ) = Real.log N ^ (13:ℕ) by
      simpa using Real.rpow_natCast (Real.log N) 13,
    abs_of_pos (by positivity : 0 < Real.log N^13),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  exact qLimitAux N h0 (by linarith) C ε δ hc hd (min_le_left _ _) (min_le_right _ _) h

private lemma qAssemble {N W : ℕ} {X η C ε : ℝ} {J : ℕ → Finset ℝ}
    (H : noHyp C) (hc : 0 < C) (hN : 0 < (N:ℝ)) (hl : 1 ≤ Real.log N) (he : 0 < η)
    (win : ∀ i ∈ range W, QWindow N X η (J i))
    (har : (∑ i ∈ range W, qHar (J i)) ≤ 12*Real.log N^2)
    (small : 153600000*(C+1)*qSmall N η*Real.log N^4 ≤ ε) :
    ‖(∑ i ∈ range W, qD N X η (qF X (J i)))-(∑ i ∈ range W,qD N X η (qPhi X (J i)))‖ +
    ‖snH (fun c => ∑ i ∈ range W,qD N X η (qP X (J i) c))-
      (∑ i ∈ range W, qD N X η (qF X (J i)))‖ ≤ ε*(N:ℝ)*Real.log N^3 := by
  rw [snHsum _ (f:=fun c i => qD N X η (qP X (J i) c)) (fun i =>
    qDi N _ (qP X (J i)) (qPi X (J i))), ← sum_sub_distrib,← sum_sub_distrib]
  refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum (s:=range W) fun i hi => qBlock (win i hi) H hc).trans ?_
  have hl0 : 0 < Real.log N := by linarith
  have hs : 0 ≤ qSmall N η := by unfold qSmall qM;positivity
  unfold qFactor qRowCost
  simp_rw [← mul_assoc]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left har (by unfold qBudget;positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small hN.le)
    (show 0 ≤ Real.log N^3 by positivity))
  unfold qBudget
  have h := Real.sq_sqrt hN.le
  apply le_of_eq
  calc
    _ = 153600000*(C+1)*qSmall N η*Real.log N^7*(Real.sqrt N)^2 := by ring
    _ = _ := by rw [h];ring

end


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN12 : (RiemannHypothesis →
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
let δ := 2*Real.pi/L
let s : ℝ → ℝ → ℝ := fun y c => δ*((⌊y/δ-c+1/2⌋:ℤ)+c)
let d : ℕ → ℕ → ℝ → ℕ → ℂ := fun r i c n =>
  ∑ y ∈ J i, let m := (mult y:ℝ)
             let v := Real.log n
             let u := s y c
             let b := 2*m^2/(n:ℝ)*(1-Real.cos ((u-y)*v))
             ((-2*m/Real.sqrt n*(Real.cos (u*v)-Real.cos (y*v)) + (if r = 1 then b else 0):ℝ):ℂ)
let P : ℕ → ℕ → ℕ → ℝ → ℕ → ℂ := fun r k i c n =>
  (d r i c n + (if k = 0 then 1 else -1)*d r i (c+1/2) n)/2
let H : (ℝ → ℂ) → ℂ := fun f => ∫ c in Set.Icc (0:ℝ) 1, f c*e (-4*Real.pi*c)
let Λ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
let D : (ℕ → ℂ) → (ℕ → ℂ) → ℂ := fun f g =>
 ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then ((Λ n*Λ m:ℝ):ℂ)*f n*g m else 0
let F : ℕ → ℕ → ℂ := fun i n =>
 ∫ c in Set.Icc (0:ℝ) 1, P 0 1 i c n * e (-2*Real.pi*c)
let φ : ℕ → ℕ → ℂ := fun i n =>
 let u := Real.pi*Real.log ((n:ℝ)/X)/L;
 -((if u = 0 then 1 else Real.sin u/u : ℝ):ℂ)/(Real.sqrt n:ℂ) *
   ∑ y ∈ J i, (mult y:ℂ)*e (y*Real.log ((n:ℝ)/X))
let R := ∑ i ∈ Finset.range W, D (F i) (F i)
‖R-(∑ i ∈ Finset.range W, D (φ i) (φ i))‖ +
 ‖H (fun c => ∑ i ∈ Finset.range W, D (P 0 1 i c) (P 0 1 i c))-R‖ ≤ ε*(N:ℝ)*Real.log N^3) := by
  intro rh ε hε
  have Z : znZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  obtain ⟨C,hC,H0⟩ := ntCentered Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
  have hC' : noHyp C := H0
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (qLarge C ε hC hε)
  refine ⟨N₀,(hN₀ N₀ le_rfl).1,?_⟩
  intro N hN mult X L η A cap W t Γ hw ht B hstep hg _ M hm _ J e δ s d P H lam I D F φ R
  obtain ⟨hn,ha,hla,hc,hx,hl,hL,he,hp,hu⟩ := hN₀ N hN
  have hn0 : 0 < (N:ℝ) := by positivity
  have hx' : (N:ℝ) = 2*X := by unfold X;ring
  have he0 : 0 < η := by unfold η;positivity
  change 10 ≤ A at ha
  change 12 ≤ Real.log A at hla
  change A+10 ≤ Real.sqrt N/4 at hc
  change 4 ≤ X at hx
  change 8 ≤ Real.log X at hl
  change η ≤ 1/5 at he
  change 2 ≤ X*η at hp
  change (∑ y ∈ Γ,znM y) ≤ ⌊Real.sqrt (X*(1-η))/4⌋₊ at hm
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
  have hb' := hb.trans hb1
  have hg' (y) (hy : y ∈ Γ) : 10 ≤ y ∧ y ≤ (N:ℝ) :=
    ⟨ha.trans ((hg y).mp hy).1.le,((hg y).mp hy).2.1.trans hb'⟩
  have hbin := noBinBound Z rh ha hla hb' hg
  have har : (∑ i ∈ range W,qHar (J i)) ≤ 12*Real.log N^2 := by
    refine (noBlocks (Γ:=Γ) (t:=t) (f:=fun y => (znM y:ℝ)/y)
      (fun i hi => (hstep i hi).1) ?_).trans (noHarm (by linarith) hg' hbin)
    intro y hy
    exact div_nonneg (by positivity) (by linarith [(hg' y hy).1])
  have win (i) (hi : i ∈ range W) : QWindow N X η (J i) := by
    have hti := mem_range.mp hi
    have low := hlow i hti.le
    have hnext := hmono (i+1) W hti le_rfl
    refine ⟨hx,hx',hl,by linarith,by linarith,he0,hp,?_,?_,?_⟩
    · intro y hy
      have h := (mem_filter.mp hy).1
      exact ⟨(hg' y h).1,((hg y).mp h).2.1.trans hb⟩
    · intro k
      refine le_trans ?_ (hbin k)
      refine sum_le_sum_of_subset_of_nonneg ?_ (by intros;positivity)
      exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
    have len : t (i+1)-t i ≤ Real.log N^2*Real.sqrt (t i) := by
      rw [(hstep i hti).2]
      linarith [min_le_right (t W) (t i+Real.log N^2*Real.sqrt (t i))]
    have wt := ynMass Z rh Γ (ha.trans low) (hla.trans (Real.log_le_log (by linarith) low))
      (hstep i hti).1.le (hnext.trans hb') len (by
        intro y hy hz
        rw [hg]
        exact ⟨fun h => h.2.2,fun h => ⟨low.trans_lt hy,hz.trans hnext,h⟩⟩)
    refine wt.trans ?_
    have hsq : A^2 = Real.sqrt N := by
      unfold A
      rw [← Real.rpow_mul_natCast hn0.le,Real.sqrt_eq_rpow]
      norm_num
    have hrt : Real.sqrt (t i) ≤ A :=
      Real.sqrt_le_iff.mpr ⟨by linarith,by rw [hsq]; exact (hmono i W hti.le le_rfl).trans hb⟩
    change _ ≤ 2*A*Real.log N^3
    have hpos : 0 < Real.log N := by linarith
    exact (mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ 2*Real.log N^3)).trans_eq (by ring)
  exact qAssemble hC' hC hn0 (by linarith) he0 win har hu
