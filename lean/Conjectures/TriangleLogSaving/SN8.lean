import Conjectures.Goldbach.ZetaZeroCountExplicit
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

private def vnZ (n : ℕ) : ℂ := ((vonMangoldt n - 1:ℝ):ℂ)
private def vnT (X y : ℝ) (n : ℕ) := vnZ n * ynF X y n
private def vnHyp (C : ℝ) := ∀ (X y : ℝ) (a b : ℕ), 4 ≤ X → |y| ≤ 3*Real.sqrt X →
    X/2 ≤ (a:ℝ) → a ≤ b → (b:ℝ) ≤ 2*X →
    ‖∑ n ∈ Icc a b, vnZ n * ntP y ((n:ℝ)/X)‖ ≤ C*Real.sqrt X*Real.log X^4

private lemma vnTwist {C X y : ℝ} (hc : 0 < C) (h : vnHyp C)
    (hx : 4 ≤ X) (hy : |y| ≤ 3*Real.sqrt X)
    {a b : ℕ} (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X) :
    ‖∑ n ∈ Icc a b, vnT X y n‖ ≤ 2*C*Real.log X^4 := by
  have hp : 0 < X := by linarith
  let w (i : ℕ) := (Real.sqrt i)⁻¹
  have hm (i : ℕ) (hi : a ≤ i) : w (i+1) ≤ w i := by
    have hi' : (0:ℝ) < i := (show (0:ℝ)<X/2 by positivity).trans_le (ha.trans (Nat.cast_le.mpr hi))
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ i)))
  have hh := ynWeighted hab w (fun n => vnZ n*ntP y ((n:ℝ)/X)) (by intro i;unfold w;positivity) hm
    (by positivity : 0 ≤ C*Real.sqrt X*Real.log X^4) (fun j hj hj' =>
      h X y a j hx hy ha hj ((Nat.cast_le.mpr hj').trans hb))
  simp only [w,Complex.ofReal_inv,mul_assoc (vnZ _)] at hh
  simp only [vnT,ynF,div_eq_mul_inv] at hh ⊢
  refine (hh.trans (mul_le_mul_of_nonneg_left (ynRoot hx ha) (by positivity))).trans_eq ?_
  field_simp
  <;> ring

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

private lemma vnLog {a x b : ℝ} (ha : 0 < a) (hx : a ≤ x) (hb : x+1 ≤ b) :
    1/b ≤ Real.log (x+1)-Real.log x ∧ Real.log (x+1)-Real.log x ≤ 1/a := by
  have h0 := ha.trans_le hx
  have h1 : 0 < x+1 := by linarith
  constructor
  · refine (one_div_le_one_div_of_le h1 hb).trans ?_
    have h := Real.log_le_sub_one_of_pos (div_pos h0 h1)
    rw [Real.log_div h0.ne' h1.ne',div_sub_one h1.ne',show x-(x+1) = -1 by ring,neg_div] at h
    linarith
  refine le_trans ?_ (one_div_le_one_div_of_le ha hx)
  rw [← Real.log_div h1.ne' h0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h1 h0)).trans_eq ?_
  rw [div_sub_one h0.ne',add_sub_cancel_left]

set_option maxHeartbeats 1000000 in
private lemma vnSlope {a b X t x : ℝ} (hx : 0 < X) (ht : 0 < t)
    (ha : X/2 ≤ a) (hb : X/2 ≤ 2*X-b) (h1 : a ≤ x) (h2 : x+1 ≤ b) :
    |t*a/(2*X-a)*(Real.log (x+1)-Real.log x) -
      t*(Real.log (2*X-x)-Real.log (2*X-(x+1)))| ≤ 16*t*(b-a)/X^2 := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hc : 0 < 2*X-b := by linarith
  have hd : 0 < 2*X-a := by linarith
  have h3 := vnLog ha' h1 h2
  have h4 := vnLog hc (show 2*X-b ≤ 2*X-(x+1) by linarith)
    (show 2*X-(x+1)+1 ≤ 2*X-a by linarith)
  rw [show 2*X-(x+1)+1 = 2*X-x by ring] at h4
  have h5 := mul_le_mul_of_nonneg_left h3.2 (by positivity : 0 ≤ t*a/(2*X-a))
  rw [show t*a/(2*X-a)*(1/a) = t*(1/(2*X-a)) by field_simp] at h5
  rw [abs_of_nonpos (sub_nonpos.mpr (h5.trans (mul_le_mul_of_nonneg_left h4.1 ht.le))),neg_sub]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left h4.2 ht.le)
    (mul_le_mul_of_nonneg_left h3.1 (by positivity : 0 ≤ t*a/(2*X-a)))).trans ?_
  have hab : 0 ≤ b-a := by linarith
  have hh := mul_le_mul (mul_le_mul hb (show X/2 ≤ 2*X-a by linarith)
    (by positivity) hc.le) (show X/2 ≤ b by linarith) (by positivity) (by positivity)
  calc
    _ = 2*X*t*(b-a)/((2*X-b)*(2*X-a)*b) := by field_simp;ring
    _ ≤ 2*X*t*(b-a)/(X/2*(X/2)*(X/2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hh
    _ = _ := by field_simp <;> ring

private def vnPhase (N : ℕ) (v t : ℝ) (n : ℕ) :=
    ntP v n * ntP t (N-n:ℕ)
private lemma vnMove {N : ℕ} {a b n : ℕ} {X t : ℝ} (hx : 0 < X)
    (hN : (N:ℝ) = 2*X) (ht : 0 < t) (ha : X/2 ≤ (a:ℝ)) (hb : X/2 ≤ 2*X-b)
    (h1 : a ≤ n) (h2 : n < b) :
    ‖vnPhase N (t*a/(2*X-a)) t n - vnPhase N (t*a/(2*X-a)) t (n+1)‖ ≤
      16*t*((b:ℝ)-a)/X^2 := by
  let v := t*a/(2*X-a)
  have hle : b ≤ N := by exact_mod_cast (show (b:ℝ) ≤ N by linarith)
  let u (i : ℕ) := v*Real.log i + t*Real.log (N-i:ℕ)
  have he (i : ℕ) : vnPhase N v t i = Complex.exp (Complex.I*(u i:ℂ)) := by
    rw [vnPhase,ntP,ntP,← Complex.exp_add];unfold u;push_cast;congr 1;ring
  change ‖vnPhase N v t n-vnPhase N v t (n+1)‖ ≤ _
  rw [norm_sub_rev,show vnPhase N v t (n+1)-vnPhase N v t n =
      (Complex.exp (Complex.I*((u (n+1)-u n:ℝ):ℂ))-1)*vnPhase N v t n by
        rw [he,he,sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub];congr 2;ring]
  rw [norm_mul,vnPhase,norm_mul,ntPn,ntPn,mul_one,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs]
  unfold u
  rw [Nat.cast_sub (by omega : n+1 ≤ N),Nat.cast_sub (by omega : n ≤ N),hN,Nat.cast_succ]
  rw [show ∀ c d e f : ℝ, v*c+t*d-(v*e+t*f) = v*(c-e)-t*(f-d) by intros;ring]
  exact vnSlope hx ht ha hb (Nat.cast_le.mpr h1) (by exact_mod_cast h2 : (n:ℝ)+1 ≤ b)

private lemma vnFactor {N n : ℕ} {X : ℝ} (hx : 0 < X) (hn : 0 < n)
    (hm : 0 < N-n) (y v t : ℝ) :
    vnT X y n * vnE X t (N-n) =
    vnT X (y-v) n * vnPhase N v t n * (Real.sqrt (N-n:ℕ):ℂ) *
      (ntP (-v) X*ntP (-t) X/vnCoef t) := by
  have h1 : ntP y ((n:ℝ)/X) = ntP (y-v) ((n:ℝ)/X)*ntP v n*ntP (-v) X := by
    unfold ntP
    rw [← Complex.exp_add,← Complex.exp_add,Real.log_div (by positivity) hx.ne']
    push_cast;congr 1;ring
  have h2 : ntP t (((N-n:ℕ):ℝ)/X) = ntP t (N-n:ℕ)*ntP (-t) X := by
    unfold ntP
    rw [← Complex.exp_add,Real.log_div (by positivity) hx.ne']
    push_cast;congr 1;ring
  rw [vnForm hx t hm,vnT,vnT,ynF,ynF,vnPhase,h1,h2]
  ring

set_option maxHeartbeats 1200000 in
private lemma vnLocal {C X y t η A : ℝ} {N a b : ℕ} (hc : 0 < C) (h : vnHyp C)
    (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X) (he : η ≤ 1/5)
    (hy : 0 < y) (hy' : y ≤ 2*Real.sqrt X) (ht : 0 < t) (ht' : t ≤ 2*Real.sqrt X)
    (ha : a ∈ ynI N X η) (hb : b ∈ ynI N X η) (hab : a ≤ b)
    (hA : 0 < A) (hA' : Real.sqrt X ≤ A^2) (hs : (b:ℝ)-a ≤ X/A) :
    ‖∑ n ∈ Icc a b, vnT X y n * vnE X t (N-n)‖ ≤
      132*C*Real.log X^4*Real.sqrt X/t := by
  have h0 : 0 < X := by linarith
  have ha' := (ynBand hx (by linarith) ha).1
  have hb' := (ynBand hx (by linarith) hb).2
  have hb1 := (mem_filter.mp hb).2.2
  have hb2 : X/2 ≤ 2*X-b := by nlinarith
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hd : 0 < 2*X-a := by linarith
  let v := t*a/(2*X-a)
  have hv : 0 ≤ v := by unfold v;positivity
  have hv' : v ≤ 3*Real.sqrt X := by
    rw [show v = _ from rfl,div_le_iff₀ hd]
    have h1 : 2*(a:ℝ) ≤ 3*(2*X-a) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg X),
      mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ) a)]
  have hu : |y-v| ≤ 3*Real.sqrt X := abs_le.mpr ⟨by linarith,by linarith⟩
  have hs' : 0 ≤ (b:ℝ)-a := by linarith
  have hstep : ((b:ℝ)-a)*(16*t*((b:ℝ)-a)/X^2) ≤ 32 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul ht' (pow_le_pow_left₀ hs' hs 2) (sq_nonneg _) (by positivity)
    have h2 : 2*Real.sqrt X*(X/A)^2 ≤ 2*X^2 := by
      rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hA' (sq_nonneg X)]
    linarith
  have hpart (j : ℕ) (hj : a ≤ j) (hj' : j ≤ b) :
      ‖∑ n ∈ Icc a j, vnT X (y-v) n * vnPhase N v t n‖ ≤ 66*C*Real.log X^4 := by
    refine (vnAbel hj _ _ (by positivity : 0 ≤ 2*C*Real.log X^4)
      (by positivity : 0 ≤ 16*t*((b:ℝ)-a)/X^2) (fun k hk hk' =>
        vnTwist hc h hx hu ha' hk ((Nat.cast_le.mpr (hk'.trans hj')).trans hb'))
      (by simp [vnPhase,norm_mul,ntPn] : ‖vnPhase N v t j‖ ≤ 1)
      (fun i hi hi' => vnMove h0 hN ht ha' hb2 hi (hi'.trans_le hj'))).trans ?_
    have h1 := mul_le_mul_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le.mpr hj' : (j:ℝ) ≤ b) (a:ℝ))
      (by positivity : 0 ≤ 16*t*((b:ℝ)-a)/X^2)
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h1.trans hstep))
      (by positivity : 0 ≤ 2*C*Real.log X^4)).trans_eq (by ring)
  have hnb : b < N := by exact_mod_cast (show (b:ℝ) < N by linarith)
  rw [sum_congr rfl (fun n hn => vnFactor h0 (lt_of_lt_of_le
    (mem_Icc.mp (mem_filter.mp ha).1).1 (mem_Icc.mp hn).1)
    (show 0 < N-n by have := (mem_Icc.mp hn).2;omega) y v t),← sum_mul,
    norm_mul,norm_div,norm_mul,ntPn,ntPn,one_mul]
  have hw := ynWeighted hab (fun n => Real.sqrt (N-n:ℕ))
    (fun n => vnT X (y-v) n * vnPhase N v t n) (by intro;positivity)
    (fun i _ => Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))) (by positivity) hpart
  have hh : Real.sqrt (N-a:ℕ) ≤ 2*Real.sqrt X := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt h0.le]
    exact ⟨by positivity,by linarith [show ((N-a:ℕ):ℝ) ≤ N by exact_mod_cast Nat.sub_le N a]⟩
  exact (mul_le_mul (hw.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
    (one_div_le_one_div_of_le ht (vnDen ht)) (by positivity) (by positivity)).trans_eq (by ring)

private lemma vnIcc {N a b n : ℕ} {X η : ℝ}
    (ha : a ∈ ynI N X η) (hb : b ∈ ynI N X η) (h1 : a ≤ n) (h2 : n ≤ b) :
    n ∈ ynI N X η := by
  simp only [ynI,mem_filter,mem_Icc] at ha hb ⊢
  exact ⟨⟨ha.1.1.trans h1,h2.trans hb.1.2⟩,ha.2.1.trans (Nat.cast_le.mpr h1),
    (Nat.cast_le.mpr h2).trans hb.2.2⟩

private lemma vnPartition {N : ℕ} {X η H D : ℝ} (hH : 0 < H) (hd : 0 ≤ D)
    (f : ℕ → ℂ) (hf : ∀ a b : ℕ, a ∈ ynI N X η → b ∈ ynI N X η → a ≤ b →
      (b:ℝ)-a ≤ H → ‖∑ i ∈ Icc a b, f i‖ ≤ D)
    (k : ℕ) {a b : ℕ} (ha : a ∈ ynI N X η) (hb : b ∈ ynI N X η) (hab : a ≤ b)
    (hk : (b:ℝ)-a ≤ (k:ℝ)*H) : ‖∑ i ∈ Icc a b, f i‖ ≤ ((k:ℝ)+1)*D := by
  induction k generalizing a with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul]
    rw [Nat.cast_zero] at hk
    exact hf a b ha hb hab (by linarith)
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    by_cases hs : (b:ℝ)-a ≤ H
    · exact (hf a b ha hb hab hs).trans (le_mul_of_one_le_left hd (by simp;positivity))
    let c := ⌊(a:ℝ)+H⌋₊
    have h1 : (c:ℝ) ≤ a+H := Nat.floor_le (by positivity)
    have h2 : (a:ℝ)+H < (c:ℝ)+1 := Nat.lt_floor_add_one _
    have h3 : a ≤ c := Nat.le_floor (by linarith : (a:ℝ) ≤ a+H)
    have h4 : c < b := by exact_mod_cast (show (c:ℝ) < b by linarith)
    have he : Icc a b = Icc a c ∪ Icc (c+1) b := by
      ext;simp only [mem_Icc,mem_union];omega
    rw [he,sum_union (by rw [disjoint_left];simp only [mem_Icc];intros;omega)]
    refine (norm_add_le _ _).trans ((add_le_add
      (hf a c ha (vnIcc ha hb h3 h4.le) h3 (by linarith))
      (ih (vnIcc ha hb (show a ≤ c+1 by omega) h4) h4 ?_)).trans_eq (by ring))
    rw [Nat.cast_succ];linarith

private lemma vnRemSum {C X y t η : ℝ} {N a b : ℕ} (hc : 0 < C) (h : vnHyp C)
    (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X) (he : η ≤ 1/5)
    (hy : 0 < y) (hy' : y ≤ 2*Real.sqrt X) (ht : 0 < t) (ht' : t ≤ 2*Real.sqrt X)
    (ha : a ∈ ynI N X η) (hb : b ∈ ynI N X η) (hab : a ≤ b) :
    ‖∑ n ∈ Icc a b, vnT X y n * vnR N X η t n‖ ≤
      468*C*Real.log X^4*Real.sqrt X/t := by
  have h0 : 0 < X := by linarith
  have ha' := (ynBand hx (by linarith) ha).1
  have hb' := (ynBand hx (by linarith) hb).2
  refine (vnAbel hab _ _ (by positivity : 0 ≤ 2*C*Real.log X^4)
    (by positivity : 0 ≤ 40/(t*Real.sqrt X)) (fun k hk hk' =>
      vnTwist hc h hx (by rw [abs_of_pos hy];linarith : |y| ≤ 3*Real.sqrt X)
        ha' hk ((Nat.cast_le.mpr hk').trans hb'))
    (vnRbd hx hN he ht ht' hb) (fun i hi hi' => vnDelta hx hN he ht ht'
      (vnIcc ha hb hi hi'.le) (vnIcc ha hb (by omega) hi'))).trans ?_
  have hs : ((b:ℝ)-a)*(40/(t*Real.sqrt X)) ≤ 80*Real.sqrt X/t := by
    refine (mul_le_mul_of_nonneg_right (by linarith : (b:ℝ)-a ≤ 2*X) (by positivity)).trans_eq ?_
    field_simp
    <;> rw [Real.sq_sqrt h0.le]
    <;> ring
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (by positivity : 0 ≤ 2*C*Real.log X^4)).trans_eq
    (by ring)

private def vnK (N : ℕ) (X η y t : ℝ) :=
    ∑ n ∈ ynI N X η, ∑ m ∈ ynI N X η, if n+m ≤ N then
      vnZ n*ynF X y n*ynF X t m else 0

set_option maxHeartbeats 1200000 in
private lemma vnPair {C X y t η A : ℝ} {N : ℕ} (hc : 0 < C) (h : vnHyp C)
    (hx : 4 ≤ X) (hN : (N:ℝ) = 2*X) (he : η ≤ 1/5) (he0 : 0 < η)
    (hy : 0 < y) (hy' : y ≤ 2*Real.sqrt X) (ht : 0 < t) (ht' : t ≤ 2*Real.sqrt X)
    (hA : 0 < A) (hA' : Real.sqrt X ≤ A^2) (hs : 1 ≤ η*A) :
    ‖vnK N X η y t‖ ≤ 1000*η*A*C*Real.log X^4*Real.sqrt X/t := by
  have h0 : 0 < X := by linarith
  by_cases hi : (ynI N X η).Nonempty
  · have hh : ((ynI N X η).filter (fun m => 0+m ≤ N)) = ynI N X η :=
      filter_eq_self.mpr fun m hm => by rw [zero_add];exact (mem_Icc.mp (mem_filter.mp hm).1).2
    obtain ⟨a,b,ha,hb,hab,heq⟩ := ynRange (show ((ynI N X η).filter
      (fun m => 0+m ≤ N)).Nonempty by rwa [hh])
    rw [hh] at heq
    let k := ⌈2*η*A⌉₊
    have hk : (b:ℝ)-a ≤ (k:ℝ)*(X/A) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (2*η*A)) (by positivity : 0 ≤ X/A))
      rw [show 2*η*A*(X/A) = 2*η*X by field_simp]
      linarith [(mem_filter.mp ha).2.1,(mem_filter.mp hb).2.2]
    have hk' : (k:ℝ)+1 ≤ 4*η*A := by
      have hk0 : (k:ℝ) < 2*η*A+1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hmain := vnPartition (by positivity : 0 < X/A)
      (by positivity : 0 ≤ 132*C*Real.log X^4*Real.sqrt X/t)
      (fun n => vnT X y n * vnE X t (N-n))
      (fun i j hi hj hij hlen => vnLocal hc h hx hN he hy hy' ht ht' hi hj hij hA hA' hlen)
      k ha hb hab hk
    have heq' : vnK N X η y t =
        (∑ n ∈ Icc a b, vnT X y n * vnR N X η t n)+
        ∑ n ∈ Icc a b, vnT X y n * vnE X t (N-n) := by
      rw [← sum_add_distrib,← heq,vnK]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_filter,← mul_sum,vnR,← mul_add,sub_add_cancel]
      rfl
    rw [heq']
    refine (norm_add_le _ _).trans ((add_le_add
      (vnRemSum hc h hx hN he hy hy' ht ht' ha hb hab)
      (hmain.trans (mul_le_mul_of_nonneg_right hk' (by positivity)))).trans ?_)
    have hh1 := mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ 468*C*Real.log X^4*Real.sqrt X/t)
    simp only [div_eq_mul_inv] at hh1 ⊢
    linarith only [hh1,show 0 ≤ η*A*C*Real.log X^4*Real.sqrt X*t⁻¹ by positivity]
  rw [vnK,not_nonempty_iff_eq_empty.mp hi,sum_empty,norm_zero]
  positivity

private def vnBlock (N : ℕ) (X η : ℝ) (Γ : Finset ℝ) (s u : ℝ → ℝ → ℝ) (a b : ℝ) :=
    ∑ y ∈ znJ Γ a b, ∑ z ∈ znJ Γ a b,
      ((znM y*znM z:ℕ):ℝ)*‖vnK N X η (y+s y z) (z+u y z)‖

set_option maxHeartbeats 1200000 in
private lemma vnOne (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {C : ℝ} (hC : 0 < C) (h : vnHyp C) {N : ℕ} {X η a b A : ℝ}
    (hN : (N:ℝ) = 2*X) (hA : 0 < A) (hA' : Real.sqrt X ≤ A^2)
    (s u : ℝ → ℝ → ℝ) (hsu : ∀ y z, |s y z| ≤ Real.pi/Real.log X ∧ |u y z| ≤ Real.pi/Real.log X)
    (hx : 4 ≤ X) (hl : 4 ≤ Real.log X)
    (he0 : 0 < η) (he : η ≤ 1/5) (hp : 1 ≤ η*A)
    (ha : 10 ≤ a) (hla : 12 ≤ Real.log a) (hab : a ≤ b) (hb : b ≤ N)
    (hb' : b+1 ≤ 2*Real.sqrt X) (hs : b-a ≤ Real.log N^2*Real.sqrt a)
    (hg : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    vnBlock N X η Γ s u a b ≤ 8000*η*A*C*Real.log N^10*Real.sqrt X := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < X := by linarith
  have hn := (Real.log_le_log ha0 (hab.trans hb))
  have hL : 0 < Real.log N := by linarith
  have hZ := ynMass Z rh Γ ha hla hab hb hs hg
  have hcnt : 0 ≤ znCnt Γ a b := by unfold znCnt; positivity
  calc
    _ ≤ ∑ y ∈ znJ Γ a b, ∑ z ∈ znJ Γ a b,
        (znM y:ℝ)*znM z*(2000*η*A*C*Real.log N^4*Real.sqrt X/a) := by
      refine sum_le_sum fun y hy => sum_le_sum fun z hz => ?_
      have h1 := (mem_filter.mp hy).2
      have h2 := (mem_filter.mp hz).2
      rw [Nat.cast_mul]
      have hpi : Real.pi/Real.log X ≤ 1 := by
        rw [div_le_iff₀ (by linarith)];linarith [Real.pi_le_four]
      have h3 := abs_le.mp ((hsu y z).1.trans hpi)
      have h4 := abs_le.mp ((hsu y z).2.trans hpi)
      have hu : a/2 ≤ z+u y z := by linarith [h2.1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (vnPair hC h hx hN he he0 (by linarith [h1.1] : 0 < y+s y z)
        (by linarith [h1.2]) (by linarith : 0 < z+u y z) (by linarith [h2.2]) hA hA' hp).trans ?_
      have hlog := Real.log_le_log hx0 (show X ≤ N by linarith)
      refine (div_le_div₀ (by positivity) (show 1000*η*A*C*Real.log X^4*Real.sqrt X ≤
        1000*η*A*C*Real.log N^4*Real.sqrt X by gcongr) (by positivity) hu).trans_eq ?_
      ring
    _ = (znCnt Γ a b)^2*(2000*η*A*C*Real.log N^4*Real.sqrt X/a) := by
      simp only [← sum_mul,← mul_sum,znCnt,sq]
    _ ≤ (2*Real.log N^3*Real.sqrt a)^2*(2000*η*A*C*Real.log N^4*Real.sqrt X/a) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcnt hZ 2) (by positivity)
    _ = _ := by
      rw [mul_pow,Real.sq_sqrt ha0.le]
      field_simp
      <;> ring


set_option maxHeartbeats 1200000 in
private lemma vnLarge (C ε : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 100 ≤ N ∧
      let A := (N:ℝ)^(1/4:ℝ)
      let X := (N:ℝ)/2
      let η := (N:ℝ)^(-1/10:ℝ)
      10 ≤ A ∧ 12 ≤ Real.log A ∧ A+10 ≤ Real.sqrt N/4 ∧
      4 ≤ X ∧ 4 ≤ Real.log X ∧ 1 ≤ Real.log N ∧ η ≤ 1/5 ∧ 1 ≤ η*A ∧
      32000*C*η*Real.log N^10 ≤ ε := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA : Tendsto (fun N : ℕ => (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hn
  have hx : Tendsto (fun N : ℕ => (N:ℝ)/2) atTop atTop :=
    hn.atTop_div_const (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 10 (by norm_num : (0:ℝ)<1/10)).bound
    (by positivity : 0 < ε/(32000*C))
  filter_upwards [eventually_ge_atTop 100,hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/5)),
    hn.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/20)).eventually_ge_atTop 1),
    hn.eventually hs] with N hN ha hal hxl hnl het hxp h
  have h0 : (0:ℝ) < N := by positivity
  have h1 : (100:ℝ) ≤ N := by exact_mod_cast hN
  have hsq : ((N:ℝ)^(1/4:ℝ))^2 = Real.sqrt N := by
    rw [← Real.rpow_mul_natCast h0.le,Real.sqrt_eq_rpow]
    norm_num
  refine ⟨hN,by linarith,hal,by nlinarith,by linarith,hxl,hnl,?_,?_,?_⟩
  · rw [neg_div]
    exact le_of_lt het
  · rw [← Real.rpow_add h0,show (-1/10:ℝ)+1/4 = 3/20 by norm_num]
    exact hxp
  simp only [Real.norm_eq_abs,show Real.log N ^ (10:ℝ) = Real.log N ^ (10:ℕ) by
      simpa using Real.rpow_natCast (Real.log N) 10,
    abs_of_pos (by positivity : 0 < Real.log N^10),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  rw [neg_div,Real.rpow_neg h0.le,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  linarith

set_option maxHeartbeats 1800000 in
private lemma vnFinish (Z : znZ) {C : ℝ} (hC : 0 < C) (h : vnHyp C) (rh : RiemannHypothesis) {N : ℕ} {A X η ε : ℝ}
    (hn : 100 ≤ N) (hx' : X = N/2) (ha' : A = (N:ℝ)^(1/4:ℝ))
    (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hc : A+10 ≤ Real.sqrt N/4)
    (hx : 4 ≤ X) (hl : 4 ≤ Real.log X) (hL : 1 ≤ Real.log N) (he0 : 0 < η)
    (he : η ≤ 1/5) (hp : 1 ≤ η*A) (hu : 32000*C*η*Real.log N^10 ≤ ε)
    (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ) (hw : 0 < W) (ht : t 0 = A)
    (hstep : ∀ i < W, t i < t (i+1) ∧ t (i+1) = min (t W) (t i + Real.log N^2*Real.sqrt (t i)))
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ t W ∧ 0 < znM y)
    (hm : (∑ y ∈ Γ, znM y) ≤ ⌊Real.sqrt (X*(1-η))/4⌋₊)
    (s u : ℝ → ℝ → ℝ) (hsu : ∀ y z, |s y z| ≤ Real.pi/Real.log X ∧ |u y z| ≤ Real.pi/Real.log X) :
    (∑ i ∈ range W, vnBlock N X η Γ s u (t i) (t (i+1))) ≤ ε*(N:ℝ) := by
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
  have hs : Real.sqrt (Real.sqrt N) = A := by
    rw [ha',Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    norm_num
  have hA' : A^2 = Real.sqrt N := by rw [← hs,Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hA0 : Real.sqrt X ≤ A^2 := by rw [hA'];exact Real.sqrt_le_sqrt (by linarith)
  have hw' := ynLength ha (one_le_pow₀ hL) W t hw hstep hmono hlow hb hs
  calc
    _ ≤ ∑ _i ∈ range W, 8000*η*A*C*Real.log N^10*Real.sqrt X := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have h1 := hlow i hi'.le
      have h2 := hmono (i+1) W hi' le_rfl
      refine vnOne Z rh Γ hC h (by linarith : (N:ℝ) = 2*X) (by linarith : 0 < A) hA0 s u hsu hx hl he0 he hp (ha.trans h1)
        (hla.trans (Real.log_le_log (by linarith) h1)) (hstep i hi').1.le
        (h2.trans (hb.trans hb1)) (by linarith) ?_ ?_
      · rw [(hstep i hi').2,sub_le_iff_le_add,add_comm (Real.log _ ^ 2 * _)]
        exact min_le_right _ _
      intro y hy hy'
      rw [hg]
      exact ⟨fun h => h.2.2,fun h => ⟨h1.trans_lt hy,hy'.trans h2,h⟩⟩
    _ ≤ 4*A*(8000*η*A*C*Real.log N^10*Real.sqrt X) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hw' (by positivity)
    _ = 32000*C*η*Real.log N^10*(A^2*Real.sqrt X) := by ring
    _ ≤ _ := by
      have hh : A^2*Real.sqrt X ≤ N := by
        rw [hA']
        refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : X ≤ N))
          (Real.sqrt_nonneg _)).trans_eq ?_
        rw [← sq,Real.sq_sqrt (by positivity)]
      exact mul_le_mul hu hh (by positivity) (le_trans (by positivity) hu)


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN8 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
(∃ C : ℝ, 0 < C ∧ ∀ (Y u : ℝ) (a b : ℕ), 4 ≤ Y → |u| ≤ 3*Real.sqrt Y →
 Y/2 ≤ (a:ℝ) → a ≤ b → (b:ℝ) ≤ 2*Y →
 ‖∑ n ∈ Finset.Icc a b, (z n:ℂ)*e (u*Real.log ((n:ℝ)/Y))‖ ≤ C*Real.sqrt Y*Real.log Y^4) →
RiemannHypothesis →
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
let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
let f : ℝ → ℕ → ℂ := fun y n => e (y*Real.log ((n:ℝ)/X))/(Real.sqrt n:ℂ)
let K : ℝ → ℝ → ℂ := fun y z =>
  ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ)*f y n * f z m else 0
∀ s u : ℝ → ℝ → ℝ,
 (∀ y z, |s y z| ≤ Real.pi/L ∧ |u y z| ≤ Real.pi/L) →
 (∑ i ∈ Finset.range W, ∑ y ∈ J i, ∑ z ∈ J i, ((mult y*mult z:ℕ):ℝ) * ‖K (y+s y z) (z+u y z)‖) ≤ ε*(N:ℝ)) := by
  intro e z H rh ε he
  obtain ⟨C,hC,h⟩ := H
  obtain ⟨n,hn⟩ := eventually_atTop.mp (vnLarge C ε hC he)
  refine ⟨n,(hn n le_rfl).1,?_⟩
  intro N hN mult X L η A cap W t Γ hw ht B hstep hg _ M hm _ J I f K s u hsu
  obtain ⟨h0,ha,hla,hc,hx,hl,hL,he',hp,hu⟩ := hn N hN
  have hn0 : (0:ℝ) < N := by positivity
  exact vnFinish Conjectures.Goldbach.ZetaZeroCountExplicit hC h rh h0 rfl rfl ha hla hc hx hl hL
    (by unfold η;positivity : 0 < η) he' hp hu W t Γ hw ht hstep hg hm s u hsu
