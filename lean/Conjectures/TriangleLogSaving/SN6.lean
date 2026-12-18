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
private lemma ynMean {X t : ℝ} (hx : 4 ≤ X) (hl : 4 ≤ Real.log X)
    (ht0 : 4 ≤ t) (ht : t ≤ 2*Real.sqrt X)
    {a b : ℕ} (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X) :
    ‖∑ n ∈ Icc a b, ynF X t n*(ynS X n:ℂ)‖ ≤ 304*Real.sqrt X/t := by
  have hc (n : ℕ) : Continuous (fun u => ynF X (ynShift X t u) n) := by
    unfold ynF ynShift ntP;fun_prop
  simp_rw [ynInt]
  rw [← intervalIntegral.integral_finsetSum (f:=fun n u => ynF X (ynShift X t u) n)
    (fun n _ => (hc n).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=304*Real.sqrt X/t) ?_).trans_eq
    (by norm_num)
  intro u hu
  rw [Set.uIoc_of_le (by norm_num : (-1/2:ℝ) ≤ 1/2)] at hu
  have hu' : |u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],hu.2⟩
  have hd : |2*Real.pi*u/Real.log X| ≤ 1 := by
    rw [abs_div,abs_of_pos (by linarith : 0 < Real.log X),div_le_iff₀ (by linarith),
      abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    nlinarith [Real.pi_le_four,Real.pi_pos]
  have hs : t/2 ≤ ynShift X t u := by unfold ynShift;linarith [(abs_le.mp hd).1]
  have hh : ynShift X t u ≤ 3*Real.sqrt X := by unfold ynShift;linarith [(abs_le.mp hd).2]
  refine (ynWt hx (by linarith) hh ha hab hb).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg X)]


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

private lemma ynCard {N : ℕ} {X η : ℝ} (hp : 1 ≤ X*η) :
    ((ynI N X η).card:ℝ) ≤ 3*X*η := by
  by_cases hs : ((ynI N X η).filter (fun m => 0+m ≤ N)).Nonempty
  · obtain ⟨a,b,ha,hb,hab,h⟩ := ynRange hs
    rw [filter_eq_self.mpr (fun m hm => by
      rw [zero_add];exact (mem_Icc.mp (mem_filter.mp hm).1).2)] at h
    rw [h,Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith [(mem_filter.mp ha).2.1,(mem_filter.mp hb).2.2]
  have he : ynI N X η = ∅ := by
    apply eq_empty_of_forall_notMem
    intro m hm
    exact hs ⟨m,mem_filter.mpr ⟨hm,by rw [zero_add];exact (mem_Icc.mp (mem_filter.mp hm).1).2⟩⟩
  rw [he,card_empty,Nat.cast_zero]
  linarith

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

private def ynTri (N : ℕ) (I : Finset ℕ) (f g : ℕ → ℂ) :=
    ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then f n*g m else 0
private def ynG (X t : ℝ) (n : ℕ) := ynF X t n*(ynS X n:ℂ)
private def ynP (N : ℕ) (X η y z : ℝ) :=
    ∑ n ∈ ynI N X η, ∑ m ∈ ynI N X η, if n+m ≤ N then
      ynF X y n * ynF X z m * ((ynS X n*ynS X m:ℝ):ℂ) else 0
private def ynK (N : ℕ) (X η y z : ℝ) := ynTri N (ynI N X η) (ynF X y) (ynF X z)
private lemma ynSplit (N : ℕ) (X η y z : ℝ) :
    ynP N X η y z - ynK N X η y z =
      ynTri N (ynI N X η) (ynG X y-ynF X y) (ynG X z) +
      ynTri N (ynI N X η) (ynG X z-ynF X z) (ynF X y) := by
  let I := ynI N X η
  have hs : ynTri N I (ynG X z-ynF X z) (ynF X y) =
      ynTri N I (ynF X y) (ynG X z-ynF X z) := by
    unfold ynTri
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    rw [add_comm m n,mul_comm]
  rw [hs]
  unfold ynP ynK ynTri
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp only [Pi.sub_apply,ynG,Complex.ofReal_mul]
  split <;> ring
private lemma ynTriBd {N : ℕ} {X η y z : ℝ} (hx : 4 ≤ X) (hl : 4 ≤ Real.log X)
    (he0 : 0 < η) (he : η ≤ 1/4) (hp : 1 ≤ X*η) (hz : 0 < z)
    (g : ℕ → ℂ) (hg : ∀ a b : ℕ, X/2 ≤ a → a ≤ b → (b:ℝ) ≤ 2*X →
      ‖∑ m ∈ Icc a b, g m‖ ≤ 304*Real.sqrt X/z) :
    ‖ynTri N (ynI N X η) (ynG X y-ynF X y) g‖ ≤ 3648*X*η^3/z := by
  have h0 : 0 < X := by linarith
  have h1 (n : ℕ) (hn : n ∈ ynI N X η) :
      ‖(ynG X y - ynF X y) n‖ ≤ 2/Real.sqrt X*(2*η^2) := by
    rw [Pi.sub_apply,ynG,← mul_sub_one,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,ynF,norm_div,ntPn,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),one_div]
    exact mul_le_mul (ynRoot hx (ynBand hx (by linarith) hn).1)
      (ynSerr hx hl he0 he hn) (abs_nonneg _) (by positivity)
  have h2 (n : ℕ) : ‖∑ m ∈ (ynI N X η).filter (fun m => n+m ≤ N), g m‖ ≤
      304*Real.sqrt X/z := by
    by_cases hs : ((ynI N X η).filter (fun m => n+m ≤ N)).Nonempty
    · obtain ⟨a,b,ha,hb,hab,h⟩ := ynRange hs
      rw [h]
      exact hg a b (ynBand hx (by linarith) ha).1 hab (ynBand hx (by linarith) hb).2
    rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero];positivity
  unfold ynTri
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ ynI N X η, (2/Real.sqrt X*(2*η^2))*(304*Real.sqrt X/z) := by
      refine sum_le_sum fun n hn => ?_
      rw [← sum_filter,← mul_sum,norm_mul]
      exact mul_le_mul (h1 n hn) (h2 n) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (ynCard hp) (by positivity)).trans_eq (by field_simp;ring)
private lemma ynPair {N : ℕ} {X η a y z : ℝ} (hx : 4 ≤ X) (hl : 4 ≤ Real.log X)
    (he0 : 0 < η) (he : η ≤ 1/4) (hp : 1 ≤ X*η) (ha : 4 ≤ a)
    (hy : a ≤ y) (hy' : y ≤ 2*Real.sqrt X) (hz : a ≤ z) (hz' : z ≤ 2*Real.sqrt X) :
    ‖ynP N X η y z-ynK N X η y z‖ ≤ 7296*X*η^3/a := by
  have h0 : 0 < X := by linarith
  have ha0 : 0 < a := by linarith
  rw [ynSplit]
  refine (norm_add_le _ _).trans ?_
  have h1 := ynTriBd (N:=N) (y:=y) hx hl he0 he hp (ha0.trans_le hz) (ynG X z)
    (fun _ _ h1 h2 h3 => ynMean hx hl (ha.trans hz) hz' h1 h2 h3)
  have h2 := ynTriBd (N:=N) (y:=z) hx hl he0 he hp (ha0.trans_le hy) (ynF X y)
    (fun _ _ h1 h2 h3 => (ynWt hx (ha0.trans_le hy) (by linarith [Real.sqrt_nonneg X]) h1 h2 h3).trans
      (div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg X]) (ha0.trans_le hy).le))
  exact (add_le_add (h1.trans (div_le_div_of_nonneg_left (by positivity) ha0 hz))
    (h2.trans (div_le_div_of_nonneg_left (by positivity) ha0 hy))).trans_eq (by ring)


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

private def ynBlock (N : ℕ) (X η : ℝ) (Γ : Finset ℝ) (a b : ℝ) :=
    ∑ y ∈ znJ Γ a b, ∑ z ∈ znJ Γ a b,
      ((znM y*znM z:ℕ):ℝ)*‖ynP N X η y z-ynK N X η y z‖

set_option maxHeartbeats 1200000 in
private lemma ynOne (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {N : ℕ} {X η a b : ℝ} (hx : 4 ≤ X) (hl : 4 ≤ Real.log X)
    (he0 : 0 < η) (he : η ≤ 1/4) (hp : 1 ≤ X*η)
    (ha : 10 ≤ a) (hla : 12 ≤ Real.log a) (hab : a ≤ b) (hb : b ≤ N)
    (hb' : b ≤ 2*Real.sqrt X) (hs : b-a ≤ Real.log N^2*Real.sqrt a)
    (hg : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    ynBlock N X η Γ a b ≤ 29184*X*η^3*Real.log N^6 := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < X := by linarith
  have hn := (Real.log_le_log ha0 (hab.trans hb))
  have hL : 0 < Real.log N := by linarith
  have hZ := ynMass Z rh Γ ha hla hab hb hs hg
  have hcnt : 0 ≤ znCnt Γ a b := by unfold znCnt; positivity
  calc
    _ ≤ ∑ y ∈ znJ Γ a b, ∑ z ∈ znJ Γ a b,
        (znM y:ℝ)*znM z*(7296*X*η^3/a) := by
      refine sum_le_sum fun y hy => sum_le_sum fun z hz => ?_
      have h1 := (mem_filter.mp hy).2
      have h2 := (mem_filter.mp hz).2
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (ynPair hx hl he0 he hp (by linarith : 4 ≤ a)
        h1.1.le (h1.2.trans hb') h2.1.le (h2.2.trans hb')) (by positivity)
    _ = (znCnt Γ a b)^2*(7296*X*η^3/a) := by
      simp only [← sum_mul,← mul_sum,znCnt,sq]
    _ ≤ (2*Real.log N^3*Real.sqrt a)^2*(7296*X*η^3/a) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcnt hZ 2) (by positivity)
    _ = _ := by
      rw [mul_pow,Real.sq_sqrt ha0.le]
      field_simp
      <;> ring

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

set_option maxHeartbeats 1200000 in
private lemma ynLarge (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 100 ≤ N ∧
      let A := (N:ℝ)^(1/4:ℝ)
      let X := (N:ℝ)/2
      let η := (N:ℝ)^(-1/10:ℝ)
      10 ≤ A ∧ 12 ≤ Real.log A ∧ A+10 ≤ Real.sqrt N/4 ∧
      4 ≤ X ∧ 4 ≤ Real.log X ∧ 1 ≤ Real.log N ∧ η ≤ 1/4 ∧ 1 ≤ X*η ∧
      120000*A*η^3*Real.log N^3 ≤ ε := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA : Tendsto (fun N : ℕ => (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hn
  have hx : Tendsto (fun N : ℕ => (N:ℝ)/2) atTop atTop :=
    hn.atTop_div_const (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1/20)).bound
    (by positivity : 0 < ε/120000)
  filter_upwards [eventually_ge_atTop 100,hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    hn.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).eventually_ge_atTop 2),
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
  simp only [Real.norm_eq_abs,show Real.log N ^ (3:ℝ) = Real.log N ^ (3:ℕ) by
      simpa using Real.rpow_natCast (Real.log N) 3,
    abs_of_pos (by positivity : 0 < Real.log N^3),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  rw [mul_assoc 120000,← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0,
    show (1/4:ℝ)+ -1/10*↑(3:ℕ) = -(1/20:ℝ) by norm_num,Real.rpow_neg h0.le,
    ← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 1800000 in
private lemma ynFinish (Z : znZ) (rh : RiemannHypothesis) {N : ℕ} {A X η ε : ℝ}
    (hn : 100 ≤ N) (hx' : X = N/2) (ha' : A = (N:ℝ)^(1/4:ℝ))
    (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hc : A+10 ≤ Real.sqrt N/4)
    (hx : 4 ≤ X) (hl : 4 ≤ Real.log X) (hL : 1 ≤ Real.log N) (he0 : 0 < η)
    (he : η ≤ 1/4) (hp : 1 ≤ X*η) (hu : 120000*A*η^3*Real.log N^3 ≤ ε)
    (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ) (hw : 0 < W) (ht : t 0 = A)
    (hstep : ∀ i < W, t i < t (i+1) ∧ t (i+1) = min (t W) (t i + Real.log N^2*Real.sqrt (t i)))
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ t W ∧ 0 < znM y)
    (hm : (∑ y ∈ Γ, znM y) ≤ ⌊Real.sqrt (X*(1-η))/4⌋₊) :
    (∑ i ∈ range W, ynBlock N X η Γ (t i) (t (i+1))) ≤ ε*(N:ℝ)*Real.log N^3 := by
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
  have hb2 : Real.sqrt N ≤ 2*Real.sqrt X := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N),Real.sq_sqrt h0.le,Real.sqrt_nonneg X]
  have hs : Real.sqrt (Real.sqrt N) = A := by
    rw [ha',Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    norm_num
  have hw' := ynLength ha (one_le_pow₀ hL) W t hw hstep hmono hlow hb hs
  calc
    _ ≤ ∑ _i ∈ range W, 29184*X*η^3*Real.log N^6 := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have h1 := hlow i hi'.le
      have h2 := hmono (i+1) W hi' le_rfl
      refine ynOne Z rh Γ hx hl he0 he hp (ha.trans h1)
        (hla.trans (Real.log_le_log (by linarith) h1)) (hstep i hi').1.le
        (h2.trans (hb.trans hb1)) (h2.trans (hb.trans hb2)) ?_ ?_
      · rw [(hstep i hi').2,sub_le_iff_le_add,add_comm (Real.log _ ^ 2 * _)]
        exact min_le_right _ _
      intro y hy hy'
      rw [hg]
      exact ⟨fun h => h.2.2,fun h => ⟨h1.trans_lt hy,hy'.trans h2,h⟩⟩
    _ ≤ 4*A*(29184*X*η^3*Real.log N^6) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hw' (by positivity)
    _ = 58368*A*η^3*Real.log N^3*N*Real.log N^3 := by rw [hx'];ring
    _ ≤ _ := by
      have h : 58368*A*η^3*Real.log N^3 ≤ ε := by
        exact le_trans (by gcongr <;> norm_num) hu
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN6 : (RiemannHypothesis →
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
let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
let f : ℝ → ℕ → ℂ := fun y n => e (y*Real.log ((n:ℝ)/X))/(Real.sqrt n:ℂ)
let K : ℝ → ℝ → ℂ := fun y z =>
  ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then f y n * f z m else 0
let s : ℕ → ℝ := fun n =>
 let u := Real.pi*Real.log ((n:ℝ)/X)/L
 if u = 0 then 1 else Real.sin u/u
let P : ℝ → ℝ → ℂ := fun y z =>
 ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then f y n * f z m * ((s n*s m:ℝ):ℂ) else 0
(∑ i ∈ Finset.range W, ∑ y ∈ J i, ∑ z ∈ J i, ((mult y*mult z:ℕ):ℝ) * ‖P y z-K y z‖) ≤ ε*(N:ℝ)*Real.log N^3) := by
  intro rh ε he
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ynLarge ε he)
  refine ⟨n,(hn n le_rfl).1,?_⟩
  intro N hN mult X L η A cap W t Γ hw ht B hstep hg _ M hm _ J e I f K s P
  obtain ⟨h0,ha,hla,hc,hx,hl,hL,he',hp,hu⟩ := hn N hN
  have hn0 : (0:ℝ) < N := by positivity
  exact ynFinish Conjectures.Goldbach.ZetaZeroCountExplicit rh h0 rfl rfl ha hla hc hx hl hL
    (by unfold η;positivity : 0 < η) he' hp hu W t Γ hw ht hstep hg hm
