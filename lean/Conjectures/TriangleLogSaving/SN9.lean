import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSpectralAssembly
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowAdditiveTransfer
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset MeasureTheory
noncomputable section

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

private def nqR (t u : ℝ) := (Real.exp u:ℂ) * ntP t (Real.exp u)
private def nqD (t l r : ℝ) :=
  (Set.Ioc (Real.log l) (Real.log r)).indicator (nqR t)
private def nqA (t x : ℝ) := (x:ℂ)^(1+(t:ℂ)*Complex.I)/(1+(t:ℂ)*Complex.I)
private lemma nqCont (t : ℝ) : Continuous (nqR t) := by
  unfold nqR ntP
  simp only [Real.log_exp]
  fun_prop
private lemma nqInt (t l r : ℝ) : Integrable (nqD t l r) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr ((nqCont t).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
private lemma nqI (t : ℝ) {l r : ℝ} (hl : 0 < l) (hr : l ≤ r) :
    (∫ u in Set.Ioc (Real.log l) (Real.log r), nqR t u) = nqA t r - nqA t l := by
  have hp : 0 < r := by linarith
  have he : Real.exp '' Set.Ioc (Real.log l) (Real.log r) = Set.Ioc l r := by
    ext x
    constructor
    · rintro ⟨y,⟨h1,h2⟩,rfl⟩
      simpa only [Real.exp_log hl,Real.exp_log hp,Set.mem_Ioc] using
        And.intro (Real.exp_lt_exp.mpr h1) (Real.exp_le_exp.mpr h2)
    · rintro ⟨hx,hy⟩
      exact ⟨Real.log x,⟨Real.log_lt_log hl hx,Real.log_le_log (by linarith) hy⟩,
        Real.exp_log (by linarith)⟩
  have hi : -1 < ((t:ℂ)*Complex.I).re := by simp
  have h := integral_cpow (a:=l) (b:=r) (Or.inl hi)
  rw [intervalIntegral.integral_of_le hr,← he,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioc (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    show (t:ℂ)*Complex.I + 1 = 1 + (t:ℂ)*Complex.I by ring,sub_div] at h
  refine Eq.trans ?_ h
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  dsimp only
  rw [abs_of_pos (Real.exp_pos _),Complex.real_smul,ntPow t (Real.exp_pos _)]
  rfl

private def nqPhase (t : ℝ) : ℂ := Complex.exp (((-2*Real.pi*t : ℝ) : ℂ)*Complex.I)

private def nqSpec : Prop := ∀ (N : ℕ) (z : Fin N → ℝ) (a : Fin N → ℂ)
    (ρ : ℝ → ℂ) (b L A B M : ℝ) (hb : 0 ≤ b) (hL : 0 < L) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hρ : Integrable ρ)
    (hF : Continuous (fun t : ℝ => (∑ i, a i * nqPhase (t*z i)) -
       ∫ y : ℝ, ρ y*nqPhase (t*y)))
    (hbdd : ∀ t : ℝ, ‖(∑ i, a i*nqPhase (t*z i)) -
       ∫ y : ℝ, ρ y*nqPhase (t*y)‖ ≤ M)
    (hloc : ∀ t : ℝ, |t| ≤ L → ‖(∑ i, a i*nqPhase (t*z i)) -
       ∫ y : ℝ, ρ y*nqPhase (t*y)‖ ≤ A+B/(1+|t|)),
    let W := fun u : ℝ =>
      (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => z i ∈ Set.Ioc u (u+b)), a i) -
        ∫ y in Set.Ioc u (u+b), ρ y
    Integrable (fun u => ‖W u‖^2) ∧
      (∫ u : ℝ, ‖W u‖^2) ≤ 2*A^2*b + 4*B^2*b^2 + 2*M^2/L

private def nqAdd : Prop := ∀ (f : ℝ → ℂ) (Y h K A B T : ℝ)
    (mf : Measurable f) (hY : 0 < Y) (hh : 0 < h) (hsmall : h ≤ Y)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hf : ∀ u, ‖f u‖ ≤ K)
    (hlog : ∀ b ∈ Set.Icc (0 : ℝ) (2*h/Y),
      Integrable (fun u => ‖f (u+b)-f u‖^2) ∧
        (∫ u : ℝ, ‖f (u+b)-f u‖^2) ≤ A*b+B*b^2+T),
    (∫ x in Set.Icc Y (2*Y), ‖f (Real.log (x+h))-f (Real.log x)‖^2) ≤
      30*Y*(A*(2*h/Y)+B*(2*h/Y)^2+T)

private lemma nqTransform (t v : ℝ) {l r : ℝ} (hl : 0 < l) (hr : l ≤ r) :
    (∫ y : ℝ, nqD t l r y * nqPhase (v*y)) =
      nqA (t-2*Real.pi*v) r - nqA (t-2*Real.pi*v) l := by
  rw [← nqI _ hl hr,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with u
  simp only [nqD,Set.indicator]
  split
  · unfold nqR ntP nqPhase
    rw [Real.log_exp,mul_assoc,← Complex.exp_add]
    push_cast
    congr 2
    ring
  simp
private lemma nqNonzero (s : ℝ) : 1+(s:ℂ)*Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
private lemma nqCA (x : ℝ) (hx : 0 < x) : Continuous (fun s : ℝ => nqA s x) := by
  unfold nqA
  simp_rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne' : (x:ℂ) ≠ 0)]
  fun_prop (disch := exact nqNonzero)
private lemma nqNA (s x : ℝ) (hx : 0 < x) : ‖nqA s x‖ ≤ x := by
  unfold nqA
  rw [norm_div,Complex.cpow_add _ _ (by exact_mod_cast hx.ne' : (x:ℂ) ≠ 0),Complex.cpow_one,
    ntPow _ hx,norm_mul,ntPn,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  exact div_le_self hx.le (by simpa using Complex.abs_re_le_norm (1+(s:ℂ)*Complex.I))

private lemma nqMajor {X t : ℝ} (hx : 4 ≤ X) (ht : |t| ≤ 11*X^4)
    (N : ℕ) (hn : (N:ℝ) ≤ 2*X) :
    Real.sqrt ((N:ℝ)+1) * Real.log (4*(2*|t|+((N:ℝ)+2)^3+4))^2 ≤
    800*Real.sqrt X*Real.log X^4 := by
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
  have hUp : U ≤ X^9 := by
    have ha := pow_le_pow_left₀ (by positivity) (show (N:ℝ)+2 ≤ 3*X by linarith) 3
    have hb := pow_le_pow_left₀ (by norm_num) hx 5
    have hc : X^3 ≤ X^4 := by exact pow_le_pow_right₀ (by linarith) (by decide)
    have hd : 1 ≤ X^4 := one_le_pow₀ (by linarith)
    unfold U
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ X^4 by positivity)]
  have hs' := Real.log_le_log (show 0 < U by linarith) hUp
  rw [Real.log_pow] at hs'
  norm_num at hs'
  have he : Real.log U ^2 ≤ 400 * Real.log X^4 := by
    have h₂ := pow_le_pow_left₀ (Real.log_nonneg hlu) hs' 2
    nlinarith [mul_le_mul_of_nonneg_right (show 1/4 ≤ Real.log X^2 by nlinarith) (sq_nonneg (Real.log X))]
  exact (mul_le_mul hu he (sq_nonneg _) (by positivity)).trans_eq (by ring)


private def nqSum (a b : ℕ) (s : ℝ) :=
  (∑ n ∈ Icc a b, ntLam s n) - (ntA s b - ntA s (a-1))
private lemma nqSmall (h : ntHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X t : ℝ} {a b : ℕ}, 4 ≤ X → X/2 ≤ (a:ℝ) →
      a ≤ b → (b:ℝ) ≤ 2*X → |t| ≤ 3*Real.sqrt X →
      ∀ v : ℝ, |v| ≤ X^4 → ‖nqSum a b (t-2*Real.pi*v)‖ ≤ C*Real.sqrt X*Real.log X^4 := by
  obtain ⟨K,hK,hk⟩ := ntInteger h
  refine ⟨1600*K,by positivity,?_⟩
  intro X t a b hx ha hab hb ht v hv
  have hp : 0 < X := by linarith
  have ha' : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  let s := t-2*Real.pi*v
  have hs : |s| ≤ 11*X^4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    have hh : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hp.le,sq_nonneg (Real.sqrt X-1)]
    have hh' : X ≤ X^4 := by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ X) (by decide : 1 ≤ 4)
    nlinarith [mul_le_mul (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four]) hv (abs_nonneg v) (by norm_num)]
  let U (N : ℕ) : ℂ := (∑ n ∈ range (N+1), ntLam s n) - ntA s N
  have hu (N : ℕ) (hn : 1 ≤ N) (hn' : N ≤ b) :
      ‖U N‖ ≤ K*(800*Real.sqrt X*Real.log X^4) := by
    refine (hk N hn s).trans ?_
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left (nqMajor hx hs N ((Nat.cast_le.mpr hn').trans hb)) hK.le
  have he : nqSum a b s = U b - U (a-1) := by
    have hsum := sum_range_add_sum_Ico (ntLam s) (show a ≤ b+1 by omega)
    rw [show Ico a (b+1) = Icc a b by ext n;simp only [mem_Ico,mem_Icc];omega] at hsum
    unfold U nqSum
    rw [Nat.sub_add_cancel (show 1 ≤ a by omega),← hsum];ring
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (hu b (by omega) le_rfl)
    (hu (a-1) (by omega) (by omega))).trans_eq (by ring))

private lemma nqNS {X : ℝ} {a b : ℕ} (hx : 4 ≤ X) (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b)
    (hb : (b:ℝ) ≤ 2*X) (s : ℝ) : ‖nqSum a b s‖ ≤ 6*X^2 := by
  have ha' : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  have hc : (↑(a-1:ℕ):ℝ) ≤ b := by exact_mod_cast (show a-1 ≤ b by omega)
  have hd : 0 < a-1 := by omega
  have he : 0 < b := by omega
  have h : ‖∑ n ∈ Icc a b, ntLam s n‖ ≤ 4*X^2 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => 2*X) ?_).trans ?_)
    · intro n hn
      have hn' : 0 < n := by have := (mem_Icc.mp hn).1;omega
      rw [ntLam,norm_mul,ntPn,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      have hn'' := (Nat.cast_le.mpr (mem_Icc.mp hn).2 : (n:ℝ) ≤ b)
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n)]
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
    have hn : (↑(b+1-a:ℕ):ℝ) ≤ b := by exact_mod_cast (show b+1-a ≤ b by omega)
    nlinarith [mul_le_mul_of_nonneg_right (hn.trans hb) (by linarith : 0 ≤ 2*X)]
  have h1 : ‖ntA s b‖ ≤ (b:ℝ) := by simpa [nqA,ntA] using nqNA s b (by positivity)
  have h2 : ‖ntA s (a-1)‖ ≤ (↑(a-1:ℕ):ℝ) := by simpa [nqA,ntA] using nqNA s (↑(a-1:ℕ)) (by positivity)
  exact (norm_sub_le _ _).trans ((add_le_add h ((norm_sub_le _ _).trans (add_le_add h1 h2))).trans (by nlinarith))

private def nqPref (a b : ℕ) (t u : ℝ) : ℂ :=
  (∑ n ∈ Icc a b, if Real.log (n:ℝ) ≤ u then ntLam t n else 0) -
    ∫ y in Set.Iic u, nqD t (↑(a-1:ℕ)) b y

private lemma nqRegular (a b : ℕ) (t : ℝ) :
    Measurable (nqPref a b t) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ u, ‖nqPref a b t u‖ ≤ K := by
  let D := nqD t (↑(a-1:ℕ)) b
  have hi : Integrable D := nqInt _ _ _
  have hcont : Continuous (fun u => ∫ y in Set.Iic u, D y) := by
    have h := intervalIntegral.continuous_primitive (fun x y => hi.intervalIntegrable (a:=x) (b:=y)) 0
    have hh := h.add (continuous_const (y:= ∫ y in Set.Iic 0, D y))
    exact hh.congr (fun u => by
      simp only [Pi.add_apply]
      rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,sub_add_cancel])
  constructor
  · exact Measurable.sub (Finset.measurable_sum _ (fun n _ =>
      Measurable.ite measurableSet_Ici measurable_const measurable_const)) hcont.measurable
  refine ⟨(∑ n ∈ Icc a b, ‖ntLam t n‖) + ∫ y, ‖D y‖, by positivity,fun u => ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (sum_le_sum ?_))
    ((norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _))))
  intro n _
  split <;> simp

private lemma nqDiff (a b : ℕ) (t u d : ℝ) (hd : 0 ≤ d) :
    nqPref a b t (u+d) - nqPref a b t u =
    (∑ n ∈ (Icc a b).filter (fun n : ℕ => Real.log (n:ℝ) ∈ Set.Ioc u (u+d)), ntLam t n) -
    ∫ y in Set.Ioc u (u+d), nqD t (↑(a-1:ℕ)) b y := by
  have hi := nqInt t (↑(a-1:ℕ)) b
  unfold nqPref
  rw [sub_sub_sub_comm,intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
    intervalIntegral.integral_of_le (by linarith),← sum_sub_distrib,sum_filter]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  simp only [Set.mem_Ioc]
  split_ifs <;> first | rfl | simp_all only [sub_self,sub_zero,zero_sub] <;> grind

private lemma nqFinite (a b : ℕ) (f : ℕ → ℂ) :
    (∑ i : Fin (Icc a b).card, f ((Icc a b).equivFin.symm i).val) = ∑ n ∈ Icc a b, f n := by
  rw [← sum_coe_sort (Icc a b) f]
  apply Fintype.sum_equiv (Icc a b).equivFin.symm; intro i; rfl
set_option maxHeartbeats 1000000 in
private lemma nqMatch {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (t v : ℝ) :
    (∑ n ∈ Icc a b, ntLam t n * nqPhase (v*Real.log n)) -
      (∫ y : ℝ, nqD t (↑(a-1:ℕ)) b y * nqPhase (v*y)) =
    nqSum a b (t-2*Real.pi*v) := by
  have hp : 0 < a-1 := by omega
  have hr : (↑(a-1:ℕ):ℝ) ≤ b := by exact_mod_cast (show a-1 ≤ b by omega)
  rw [nqTransform t v (by positivity) hr,nqSum]
  simp only [nqA,ntA,Complex.ofReal_natCast]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold ntLam ntP nqPhase
  rw [mul_assoc,← Complex.exp_add]
  push_cast;congr 2;ring

private lemma nqSumCont {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Continuous (nqSum a b) := by
  have hp : 0 < a-1 := by omega
  have hr : 0 < b := by omega
  unfold nqSum
  apply Continuous.sub
  · unfold ntLam ntP
    fun_prop
  · simpa only [nqA,ntA,Complex.ofReal_natCast,Pi.sub_def] using
      (nqCA b (by positivity)).sub (nqCA (↑(a-1:ℕ)) (by positivity))

set_option maxHeartbeats 1500000 in
private lemma nqLog (sp : nqSpec) {X t C : ℝ} {a b : ℕ} (hx : 4 ≤ X)
    (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X) (hc : 0 < C)
    (hloc : ∀ v : ℝ, |v| ≤ X^4 → ‖nqSum a b (t-2*Real.pi*v)‖ ≤ C*Real.sqrt X*Real.log X^4)
    (d : ℝ) (hd : 0 ≤ d) :
    Integrable (fun u => ‖nqPref a b t (u+d)-nqPref a b t u‖^2) ∧
    (∫ u : ℝ, ‖nqPref a b t (u+d)-nqPref a b t u‖^2) ≤
      2*(C*Real.sqrt X*Real.log X^4)^2*d+0*d^2+72 := by
  classical
  have hp : 0 < X := by linarith
  have ha' : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  let m := fun i : Fin (Icc a b).card => ((Icc a b).equivFin.symm i).val
  let z := fun i => Real.log (m i:ℝ)
  let w := fun i => ntLam t (m i)
  let D := nqD t (↑(a-1:ℕ)) b
  let F := fun v : ℝ => (∑ i, w i * nqPhase (v*z i)) - ∫ y : ℝ, D y*nqPhase (v*y)
  have hf : F = fun v => nqSum a b (t-2*Real.pi*v) := by
    funext v
    unfold F w z m D
    rw [nqFinite a b (fun n => ntLam t n * nqPhase (v*Real.log n)),nqMatch ha' hab]
  have hF : Continuous F := by
    rw [hf]
    exact (nqSumCont ha' hab).comp (show Continuous (fun v : ℝ => t-2*Real.pi*v) by fun_prop)
  have hB (v : ℝ) : ‖F v‖ ≤ 6*X^2 := by rw [hf];exact nqNS hx ha hab hb _
  have hL (v : ℝ) (hv : |v| ≤ X^4) : ‖F v‖ ≤ C*Real.sqrt X*Real.log X^4 + 0/(1+|v|) := by
    rw [hf,zero_div,add_zero];exact hloc v hv
  have h := sp _ z w D d (X^4) (C*Real.sqrt X*Real.log X^4) 0 (6*X^2)
    hd (by positivity) (by positivity) le_rfl (by positivity) (nqInt _ _ _) hF hB hL
  have hw (u : ℝ) : (∑ i ∈ univ.filter (fun i => z i ∈ Set.Ioc u (u+d)), w i) -
      (∫ y in Set.Ioc u (u+d), D y) = nqPref a b t (u+d) - nqPref a b t u := by
    rw [nqDiff a b t u d hd,sum_filter,sum_filter]
    exact congrArg (fun r => r - ∫ y in Set.Ioc u (u+d), D y)
      (nqFinite a b (fun n => if Real.log n ∈ Set.Ioc u (u+d) then ntLam t n else 0))
  dsimp only at h
  simp_rw [hw] at h
  exact ⟨h.1,h.2.trans_eq (by field_simp;ring)⟩

private def nqClip (a b : ℕ) (x : ℝ) := max (↑(a-1:ℕ):ℝ) (min (b:ℝ) x)
private lemma nqBounds {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (x : ℝ) :
    1 ≤ nqClip a b x ∧ a-1 ≤ ⌊nqClip a b x⌋₊ ∧ ⌊nqClip a b x⌋₊ ≤ b := by
  have h1 : (1:ℝ) ≤ ↑(a-1:ℕ) := by exact_mod_cast (show 1 ≤ a-1 by omega)
  have h2 : (↑(a-1:ℕ):ℝ) ≤ b := by exact_mod_cast (show a-1 ≤ b by omega)
  unfold nqClip
  refine ⟨h1.trans (le_max_left _ _),Nat.le_floor (le_max_left _ _),?_⟩
  exact Nat.floor_le_of_le (max_le h2 (min_le_left _ _))

private lemma nqClipInt {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ y in Set.Iic (Real.log x), nqD t (↑(a-1:ℕ)) b y) =
      nqA t (nqClip a b x) - ntA t (a-1) := by
  have hl : (0:ℝ) < ↑(a-1:ℕ) := by exact_mod_cast (show 0 < a-1 by omega)
  have hr : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have he : Set.Iic (Real.log x) ∩ Set.Ioc (Real.log ↑(a-1:ℕ)) (Real.log b) =
      Set.Ioc (Real.log ↑(a-1:ℕ)) (Real.log (nqClip a b x)) := by
    rw [Set.inter_comm,Set.Ioc_inter_Iic]
    unfold nqClip
    have e : Real.log (min (b:ℝ) x) = min (Real.log b) (Real.log x) := by
      rcases le_total (b:ℝ) x with h|h
      · rw [min_eq_left h,min_eq_left (Real.log_le_log hr h)]
      rw [min_eq_right h,min_eq_right (Real.log_le_log hx h)]
    rw [show Real.log b ⊓ Real.log x = min (Real.log b) (Real.log x) by rfl,← e]
    rcases le_total (↑(a-1:ℕ):ℝ) (min (b:ℝ) x) with h|h
    · rw [max_eq_right h]
    rw [max_eq_left h,Set.Ioc_eq_empty (not_lt.mpr (Real.log_le_log (lt_min hr hx) h)),Set.Ioc_self]
  unfold nqD
  rw [setIntegral_indicator measurableSet_Ioc,he,nqI t (r:=nqClip a b x) hl (le_max_left _ _)]
  simp only [nqA,ntA,Complex.ofReal_natCast]

private lemma nqEndpoint (t : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ‖nqA t x - ntA t ⌊x⌋₊‖ ≤ 1 := by
  have hh : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast ((Nat.one_le_floor_iff x).mpr hx)
  have hle := Nat.floor_le (by linarith : 0 ≤ x)
  have hi : -1 < ((t:ℂ)*Complex.I).re := by simp
  have h := integral_cpow (a:=(⌊x⌋₊:ℝ)) (b:=x) (Or.inl hi)
  rw [add_comm _ (1:ℂ),sub_div,Complex.ofReal_natCast] at h
  unfold nqA ntA
  rw [← h]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_).trans ?_
  · intro y hy
    rw [Set.uIoc_of_le hle] at hy
    rw [ntPow t (by linarith [hy.1] : 0 < y),ntPn]
  rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith [Nat.lt_floor_add_one x]

private def nqJ (a b : ℕ) (x h : ℝ) :=
  (Icc a b).filter (fun n : ℕ => x < (n:ℝ) ∧ (n:ℝ) ≤ x+h)
private lemma nqJI {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (x h : ℝ) :
    nqJ a b x h = Ioc ⌊nqClip a b x⌋₊ ⌊nqClip a b (x+h)⌋₊ := by
  have h0 (y : ℝ) := (show (0:ℝ) ≤ 1 by norm_num).trans (nqBounds ha hab y).1
  ext n
  rw [nqJ,mem_filter,mem_Icc,mem_Ioc,Nat.floor_lt (h0 _),Nat.le_floor_iff (h0 _)]
  simp only [nqClip,max_lt_iff,min_lt_iff,le_max_iff,le_min_iff,Nat.cast_lt,Nat.cast_le]
  grind
private lemma nqCard {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {x h : ℝ} (hh : 1 ≤ h) :
    ((nqJ a b x h).card:ℝ) ≤ 2*h := by
  let l := ⌊nqClip a b x⌋₊
  let r := ⌊nqClip a b (x+h)⌋₊
  rw [nqJI ha hab,Nat.card_Ioc]
  change (↑(r-l:ℕ):ℝ) ≤ _
  by_cases e : l < r
  · have hr : r ∈ nqJ a b x h := by rw [nqJI ha hab];exact mem_Ioc.mpr ⟨e,le_rfl⟩
    have hl : l+1 ∈ nqJ a b x h := by rw [nqJI ha hab];exact mem_Ioc.mpr ⟨Nat.lt_succ_self _,e⟩
    have h1 := (mem_filter.mp hr).2.2
    have h2 := (mem_filter.mp hl).2.1
    rw [Nat.cast_add,Nat.cast_one] at h2
    rw [Nat.cast_sub e.le];linarith
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero];linarith

private lemma nqDelta {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (t : ℝ) {x h : ℝ}
    (hx : 0 < x) (hh : 1 ≤ h) :
    nqPref a b t (Real.log (x+h))-nqPref a b t (Real.log x) =
      (∑ n ∈ nqJ a b x h, ntLam t n) -
       (nqA t (nqClip a b (x+h)) - nqA t (nqClip a b x)) := by
  have hxp : 0 < x+h := by linarith
  unfold nqPref
  rw [sub_sub_sub_comm,nqClipInt ha hab t hxp,nqClipInt ha hab t hx,sub_sub_sub_cancel_right,
    ← sum_sub_distrib,nqJ,sum_filter]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn' : 0 < n := by have := (mem_Icc.mp hn).1;omega
  have hn'' : (0:ℝ) < n := by positivity
  simp only [Real.log_le_log_iff hn'' hxp,Real.log_le_log_iff hn'' hx]
  split_ifs <;> simp <;> grind

private lemma nqPlain {X t x h : ℝ} {a b : ℕ} (hx : 4 ≤ X) (ht : |t| ≤ 3*Real.sqrt X)
    (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hh : 1 ≤ h) (hhx : h ≤ X) :
    ‖(∑ n ∈ nqJ a b x h, ntP t n) -
      (nqA t (nqClip a b (x+h)) - nqA t (nqClip a b x))‖ ≤ 26*Real.sqrt h := by
  have ha' : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  have hp : 0 < X := by linarith
  let l := ⌊nqClip a b x⌋₊
  let r := ⌊nqClip a b (x+h)⌋₊
  have hlr : l ≤ r := Nat.floor_mono (max_le_max le_rfl (min_le_min le_rfl (by linarith : x ≤ x+h)))
  have he : (∑ n ∈ nqJ a b x h, (ntA t n-ntA t (n-1))) = ntA t r - ntA t l := by
    rw [nqJI ha' hab,show Ioc l r = Ico (l+1) (r+1) by ext n;simp only [mem_Ioc,mem_Ico];omega]
    simpa only [Nat.add_sub_cancel] using sum_Ico_sub (fun j => ntA t (j-1))
      (show l+1 ≤ r+1 by omega)
  have h1 : ‖(∑ n ∈ nqJ a b x h, ntP t n) - (ntA t r-ntA t l)‖ ≤ 24*Real.sqrt h := by
    rw [← he,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => 4*|t|/X) ?_).trans ?_)
    · intro n hn
      exact ntStep hx t n (ha.trans (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).1))
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (nqCard (x:=x) ha' hab hh) (by positivity : 0 ≤ 4*|t|/X)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hp]
    have h2 : h*Real.sqrt X ≤ Real.sqrt h*X := by
      calc
        _ = Real.sqrt h * (Real.sqrt h*Real.sqrt X) := by
          rw [← mul_assoc,Real.mul_self_sqrt (by linarith)]
        _ ≤ Real.sqrt h * (Real.sqrt X*Real.sqrt X) := by gcongr
        _ = _ := by rw [Real.mul_self_sqrt hp.le]
    nlinarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ h)]
  have h2 : ‖(ntA t r-ntA t l) - (nqA t (nqClip a b (x+h)) - nqA t (nqClip a b x))‖ ≤ 1+1 := by
    rw [norm_sub_rev,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (nqEndpoint t (nqBounds ha' hab _).1)
      (nqEndpoint t (nqBounds ha' hab _).1))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ntA t r-ntA t l) _).trans
    (by linarith [Real.one_le_sqrt.mpr hh])

private def nqGoal (X t h : ℝ) (a b : ℕ) (x : ℝ) :=
  ‖∑ n ∈ nqJ a b x h, ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) * ntP t ((n:ℝ)/X)‖^2
private lemma nqCompare {X t h x : ℝ} {a b : ℕ} (hx : 4 ≤ X) (ht : |t| ≤ 3*Real.sqrt X)
    (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hh : 1 ≤ h) (hhx : h ≤ X) (hxp : 0 < x) :
    nqGoal X t h a b x ≤ 2*‖nqPref a b t (Real.log (x+h))-nqPref a b t (Real.log x)‖^2 +
      1352*h := by
  have ha' : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  have hp : 0 < X := by linarith
  let D := nqPref a b t (Real.log (x+h))-nqPref a b t (Real.log x)
  let E := (∑ n ∈ nqJ a b x h, ntP t n) -
      (nqA t (nqClip a b (x+h)) - nqA t (nqClip a b x))
  have he : (∑ n ∈ nqJ a b x h, ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) * ntP t ((n:ℝ)/X)) =
      (D-E)*ntP (-t) X := by
    unfold D E
    rw [nqDelta ha' hab t hxp hh,sub_sub_sub_cancel_right,← sum_sub_distrib,sum_mul]
    refine sum_congr rfl fun n hn => ?_
    have hn' : 0 < n := by have := (mem_Icc.mp (mem_filter.mp hn).1).1;omega
    have hp' : ntP t ((n:ℝ)/X) = ntP t n * ntP (-t) X := by
      unfold ntP
      rw [Real.log_div (by positivity) hp.ne',← Complex.exp_add]
      push_cast;congr 1;ring
    rw [hp',ntLam,Complex.ofReal_sub,Complex.ofReal_one];ring
  rw [nqGoal,he,norm_mul,ntPn,mul_one]
  have h1 : ‖E‖ ≤ 26*Real.sqrt h := nqPlain hx ht ha hab hh hhx
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le D E).trans (add_le_add le_rfl h1)) 2
  change _ ≤ 2*‖D‖^2 + 1352*h
  nlinarith [sq_nonneg (‖D‖ - 26*Real.sqrt h),Real.sq_sqrt (by linarith : 0 ≤ h)]

private lemma nqIntGoal (X t h : ℝ) (a b : ℕ) (l r : ℝ) :
    IntegrableOn (nqGoal X t h a b) (Set.Icc l r) := by
  let w (n : ℕ) := ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) * ntP t ((n:ℝ)/X)
  have hm : Measurable (nqGoal X t h a b) := by
    unfold nqGoal nqJ
    simp_rw [sum_filter]
    apply Measurable.pow_const
    apply Measurable.norm
    refine Finset.measurable_sum _ fun n _ => Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))
  refine (integrableOn_const (C:=(∑ n ∈ Icc a b, ‖w n‖)^2) (measure_Icc_lt_top.ne)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,nqGoal,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => norm_nonneg _))) 2

private lemma nqSupport {X t h l : ℝ} {a b : ℕ} (ha : X/2 ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*X)
    (hl : l ≤ X/2-h) :
    (∫ x : ℝ, nqGoal X t h a b x) = ∫ x in Set.Icc l (2*X), nqGoal X t h a b x := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc l (2*X)
  · rw [Set.indicator_of_mem hx]
  rw [Set.indicator_of_notMem hx]
  have he : nqJ a b x h = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨hn,h1,h2⟩ := mem_filter.mp hn
    have h3 := ha.trans (Nat.cast_le.mpr (mem_Icc.mp hn).1)
    have h4 := (Nat.cast_le.mpr (mem_Icc.mp hn).2 : (n:ℝ) ≤ b).trans hb
    exact hx ⟨by linarith,by linarith⟩
  simp [nqGoal,he]

private lemma nqJoin (X t h : ℝ) (a b : ℕ) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    (∫ x in Set.Icc u w, nqGoal X t h a b x) =
      (∫ x in Set.Icc u v, nqGoal X t h a b x) + ∫ x in Set.Icc v w, nqGoal X t h a b x := by
  have hi (l r : ℝ) (hl : l ≤ r) : IntervalIntegrable (nqGoal X t h a b) volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr ((nqIntGoal _ _ _ _ _ l r).mono_set Set.Ioc_subset_Icc_self)
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (hu.trans hv),← intervalIntegral.integral_of_le hu,
    ← intervalIntegral.integral_of_le hv,intervalIntegral.integral_add_adjacent_intervals (hi _ _ hu) (hi _ _ hv)]

private lemma nqTotal {X : ℝ} (hx : 4 ≤ X) : 1 ≤ 256*Real.log X^8 := by
  have hl : 1/2 ≤ Real.log X := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ X)]
  linarith [pow_le_pow_left₀ (by norm_num) hl 8]

private lemma nqIntDif (f : ℝ → ℂ) (h Y K : ℝ) (mf : Measurable f) (hf : ∀ u, ‖f u‖ ≤ K) :
    IntegrableOn (fun x : ℝ => ‖f (Real.log (x+h))-f (Real.log x)‖^2) (Set.Icc Y (2*Y)) := by
  refine (integrableOn_const (C:=(K+K)^2) (measure_Icc_lt_top.ne)).mono' ?_ ?_
  · exact (((mf.comp (Real.measurable_log.comp (measurable_id.add measurable_const))).sub
      (mf.comp Real.measurable_log)).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hf _) (hf _))) 2

set_option maxHeartbeats 1500000 in
private lemma nqBlock (sp : nqSpec) (ad : nqAdd) {X t h C : ℝ} {a b : ℕ}
    (hx : 4 ≤ X) (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X)
    (ht : |t| ≤ 3*Real.sqrt X) (hh : 1 ≤ h) (hc : 0 < C)
    (hloc : ∀ v : ℝ, |v| ≤ X^4 → ‖nqSum a b (t-2*Real.pi*v)‖ ≤ C*Real.sqrt X*Real.log X^4)
    (Y : ℝ) (hy : h ≤ Y) (hyx : Y ≤ X) :
    (∫ x in Set.Icc Y (2*Y), nqGoal X t h a b x) ≤
      (240*C^2+1500000)*h*X*Real.log X^8 := by
  have hp : 0 < X := by linarith
  have hy' : 0 < Y := by linarith
  obtain ⟨mf,K,hK,hf⟩ := nqRegular a b t
  let f := nqPref a b t
  let g := fun x : ℝ => ‖f (Real.log (x+h))-f (Real.log x)‖^2
  have hi : IntegrableOn g (Set.Icc Y (2*Y)) := nqIntDif f h Y K mf hf
  have he := ad f Y h K (2*(C*Real.sqrt X*Real.log X^4)^2) 0 72 mf hy' (by linarith)
    hy hK (by positivity) le_rfl (by norm_num) hf
    (fun d hd => nqLog sp hx ha hab hb hc hloc d hd.1)
  have hu : IntegrableOn (fun _ : ℝ => 1352*h) (Set.Icc Y (2*Y)) := integrableOn_const measure_Icc_lt_top.ne
  refine (setIntegral_mono_on (nqIntGoal _ _ _ _ _ _ _) ((hi.const_mul 2).add hu)
    measurableSet_Icc (fun x hxx => nqCompare hx ht ha hab hh (hy.trans hyx) (hy'.trans_le hxx.1))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul 2) hu,integral_const_mul,setIntegral_const,
    Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans ?_
  have hs : 30*Y*(2*(C*Real.sqrt X*Real.log X^4)^2*(2*h/Y)+0*(2*h/Y)^2+72) =
      120*C^2*h*X*Real.log X^8 + 2160*Y := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
    field_simp;ring
  rw [hs]
  have hz := mul_le_mul_of_nonneg_left (nqTotal hx) (by positivity : 0 ≤ h*X)
  nlinarith [mul_le_mul_of_nonneg_left hyx (by linarith : 0 ≤ h),mul_le_mul_of_nonneg_right hh hp.le,
    show 0 ≤ h*X*Real.log X^8 by positivity]

private lemma nqLarge (H : ntHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X t h : ℝ} {a b : ℕ}, 4 ≤ X → X/2 ≤ (a:ℝ) → a ≤ b →
      (b:ℝ) ≤ 2*X → |t| ≤ 3*Real.sqrt X → X/4 ≤ h → h ≤ X →
      (∫ x : ℝ, nqGoal X t h a b x) ≤ C*h*X*Real.log X^8 := by
  obtain ⟨C,hC,hc⟩ := ntCentered H
  refine ⟨12*C^2,by positivity,?_⟩
  intro X t h a b hx ha hab hb ht hh hhx
  have hp : 0 < X := by linarith
  have ha' : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  have hu (x : ℝ) : nqGoal X t h a b x ≤ (C*Real.sqrt X*Real.log X^4)^2 := by
    let l := ⌊nqClip a b x⌋₊
    let r := ⌊nqClip a b (x+h)⌋₊
    rw [nqGoal,nqJI ha' hab,show Ioc l r = Icc (l+1) r by ext n;simp only [mem_Ioc,mem_Icc];omega]
    by_cases e : l+1 ≤ r
    · have hl : a ≤ l+1 := by have hh : a-1 ≤ l := (nqBounds ha' hab x).2.1;omega
      have hr : r ≤ b := (nqBounds ha' hab (x+h)).2.2
      exact pow_le_pow_left₀ (norm_nonneg _) (hc X t _ _ hx
        ⟨ha.trans (Nat.cast_le.mpr hl),e,(Nat.cast_le.mpr hr).trans hb,ht⟩) 2
    rw [Icc_eq_empty_of_lt (by omega : r < l+1),sum_empty,norm_zero]
    simpa using sq_nonneg (C*Real.sqrt X*Real.log X^4)
  rw [nqSupport ha hb (show -X ≤ X/2-h by linarith)]
  refine (setIntegral_mono_on (nqIntGoal _ _ _ _ _ _ _) (integrableOn_const
    (C:=(C*Real.sqrt X*Real.log X^4)^2) (measure_Icc_lt_top.ne)) measurableSet_Icc (fun x _ => hu x)).trans ?_
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul,
    mul_pow,mul_pow,Real.sq_sqrt hp.le]
  nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 12*C^2*X*Real.log X^8 by positivity)]

set_option maxHeartbeats 1500000 in
private lemma nqFinal (H : ntHyp) (sp : nqSpec) (ad : nqAdd) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X t h : ℝ) (a b : ℕ), 4 ≤ X →
      (X/2 ≤ (a:ℝ) ∧ a ≤ b ∧ (b:ℝ) ≤ 2*X ∧ |t| ≤ 3*Real.sqrt X) → 1 ≤ h → h ≤ X →
      (∫ x : ℝ, nqGoal X t h a b x) ≤ C*h*X*Real.log X^8 := by
  obtain ⟨C,hC,hc⟩ := nqSmall H
  obtain ⟨B,hB,hb'⟩ := nqLarge H
  refine ⟨max B (3*(240*C^2+1500000)),lt_of_lt_of_le hB (le_max_left _ _),?_⟩
  rintro X t h a b hx ⟨ha,hab,hb,ht⟩ hh hhx
  have hp : 0 < X := by linarith
  by_cases hbig : X/4 ≤ h
  · exact (hb' hx ha hab hb ht hbig hhx).trans (by gcongr;exact le_max_left _ _)
  have hw := nqBlock sp ad hx ha hab hb ht hh hC (hc hx ha hab hb ht)
  have h1 := hw (X/4) (by linarith) (by linarith)
  have h2 := hw (X/2) (by linarith) (by linarith)
  have h3 := hw X hhx le_rfl
  rw [show 2*(X/4) = X/2 by ring] at h1
  rw [show 2*(X/2) = X by ring] at h2
  rw [nqSupport ha hb (show X/4 ≤ X/2-h by linarith),
    nqJoin _ _ _ _ _ (v:=X) (by linarith) (by linarith),
    nqJoin _ _ _ _ _ (v:=X/2) (by linarith) (by linarith)]
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  apply le_trans (b:=3*(240*C^2+1500000)*h*X*Real.log X^8)
  · exact le_of_eq (by ring)
  gcongr
  exact le_max_right _ _


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN9 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let J : ℕ → ℕ → Finset ℕ := fun a b => Finset.Icc a b
let ok : ℝ → ℕ → ℕ → ℝ → Prop := fun X a b t =>
  X/2 ≤ (a:ℝ) ∧ a ≤ b ∧ (b:ℝ) ≤ 2*X ∧ |t| ≤ 3*Real.sqrt X
let f : ℝ → ℝ → ℕ → ℂ := fun X t n => (z n:ℂ)*e (t*Real.log ((n:ℝ)/X))
RiemannHypothesis →
∃ C : ℝ, 0 < C ∧ ∀ (X t H : ℝ) (a b : ℕ), 4 ≤ X → ok X a b t → 1 ≤ H → H ≤ X →
  (∫ y : ℝ, ‖∑ n ∈ (J a b).filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y+H), f X t n‖^2) ≤
    C*H*X*Real.log X^8) := by
  intro e z J ok f _
  exact nqFinal Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger StepWindowSpectralAssembly.logWindowSquaredBound StepWindowAdditiveTransfer.log_to_additive
