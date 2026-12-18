import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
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


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN7 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let J : ℕ → ℕ → Finset ℕ := fun a b => Finset.Icc a b
let ok : ℝ → ℕ → ℕ → ℝ → Prop := fun X a b t =>
  X/2 ≤ (a:ℝ) ∧ a ≤ b ∧ (b:ℝ) ≤ 2*X ∧ |t| ≤ 3*Real.sqrt X
let f : ℝ → ℝ → ℕ → ℂ := fun X t n => (z n:ℂ)*e (t*Real.log ((n:ℝ)/X))
RiemannHypothesis →
∃ C : ℝ, 0 < C ∧ ∀ (X t : ℝ) (a b : ℕ), 4 ≤ X → ok X a b t →
  ‖∑ n ∈ J a b, f X t n‖ ≤ C*Real.sqrt X*Real.log X^4) := by
  intro e z J ok f _
  exact ntCentered Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
