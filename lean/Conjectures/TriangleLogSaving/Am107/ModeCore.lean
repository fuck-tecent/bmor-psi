import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
namespace Mode
open Finset
noncomputable section

def z (n : ℕ) := ArithmeticFunction.vonMangoldt n - 1

def S (n : ℕ) := ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 (n-i), z i*z j

def e (x : ℝ) := Complex.exp (Complex.I*x)

def twist (r : ℂ) (n : ℕ) := (z n:ℂ)*r^n

def ps (u : ℕ → ℂ) (n : ℕ) := ∑ i ∈ Icc 1 n, u i

def tri (u v : ℕ → ℂ) (n : ℕ) := ∑ i ∈ Icc 1 n, u i * ps v (n-i)

def wt (v : ℕ → ℂ) (X : ℕ) : ℂ :=
  v X / ((X:ℂ)+1) + ∑ n ∈ Icc 1 X, v n / ((n:ℂ)*(n+1))

def M (r : ℂ) (X : ℕ) := ∑ n ∈ Icc 1 X, (S n:ℂ)*r^n/(n:ℂ)

def rot (r : ℂ) (n : ℕ) := (S n:ℂ)*r^n

def T (r : ℂ) := tri (twist r) (twist r)

def oneT (c : ℂ) := tri (fun _ => c) (fun _ => c)

def good (X : ℕ) (u : ℕ → ℂ) (c : ℂ) (E : ℝ) : Prop :=
  ∀ n ≤ X, ‖ps u n - n*c‖ ≤ E

theorem logX {X : ℕ} (hX : 3 ≤ X) : 1 ≤ Real.log X := by
  exact (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hX))

theorem sum_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∑ i ∈ Icc 1 (n+1), f i) = (∑ i ∈ Icc 1 n, f i) + f (n+1) := by
  rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) by ext; simp; omega]
  rw [sum_insert (by simp),add_comm]

@[simp] theorem ps_zero (u : ℕ → ℂ) : ps u 0 = 0 := by simp [ps]

theorem ps_succ (u : ℕ → ℂ) (n : ℕ) : ps u (n+1) = ps u n + u (n+1) := sum_succ _ _

@[simp] theorem tri_zero (u v : ℕ → ℂ) : tri u v 0 = 0 := by simp [tri]

@[simp] theorem S_zero : S 0 = 0 := by simp [S]

theorem tri_one (n : ℕ) : T 1 n = (S n:ℂ) := by
  simp [T,S,tri,ps,twist,mul_sum]

theorem tri_delta (u v : ℕ → ℂ) (n : ℕ) :
    tri u v (n+1) = tri u v n + ∑ i ∈ Icc 1 n, u i * v (n+1-i) := by
  unfold tri
  rw [sum_succ,Nat.sub_self,ps_zero,mul_zero,add_zero,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  rw [show n+1-i = n-i+1 by have := mem_Icc.mp hi;omega,ps_succ,mul_add]

theorem mode_delta (r : ℂ) (n : ℕ) :
    T r (n+1) - T r n = ((S (n+1):ℂ)- S n) * r^(n+1) := by
  rw [←tri_one,←tri_one]
  unfold T
  rw [tri_delta,tri_delta (twist 1),add_sub_cancel_left,add_sub_cancel_left,sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  simp only [twist,one_pow,mul_one]
  rw [mul_mul_mul_comm,←pow_add,show i+(n+1-i)=n+1 by have := mem_Icc.mp hi;omega]

end
end Mode

namespace Mode
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem coprime_indicator {q : ℕ} (hq : 0<q) (a : ℕ) :
    (∑ d ∈ q.divisors.filter (fun d => d ∣ a), ((μ d:ℤ):ℂ)) =
      if a.Coprime q then 1 else 0 := by
  have he : q.divisors.filter (fun d => d ∣ a) = (a.gcd q).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · exact fun h => ⟨⟨h.2,h.1.1⟩,(Nat.gcd_pos_of_pos_right a hq).ne'⟩
    · exact fun h => ⟨⟨h.1.2,hq.ne'⟩,h.1.1⟩
  rw [he]
  have hs := congrArg (fun f : ArithmeticFunction ℤ => f (a.gcd q)) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hs
  have h := congrArg (fun i : ℤ => (i:ℂ)) hs
  simpa only [Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero,Nat.coprime_iff_gcd_eq_one] using h

theorem divisor_geom_sum {q d : ℕ} (hq : 0<q) (hd : d∣q) {r : ℂ} (hr : IsPrimitiveRoot r q) :
    (∑ a ∈ (range q).filter (fun a => d∣a), r^a) = if d=q then 1 else 0 := by
  have hd0 : 0<d := Nat.pos_of_dvd_of_pos hd hq
  have he : d*(q/d) = q := Nat.mul_div_cancel' hd
  have hsum : (∑ a ∈ (range q).filter (fun a => d∣a), r^a) =
      ∑ b ∈ range (q/d), (r^d)^b := by
    symm
    refine sum_bij (fun b _ => d*b) ?_ ?_ ?_ ?_
    · intro b hb
      refine mem_filter.mpr ⟨mem_range.mpr ?_,dvd_mul_right d b⟩
      rw [←he]
      exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hd0
    · intro b hb c hc e
      exact Nat.mul_left_cancel hd0 e
    · intro a ha
      obtain ⟨ha₁,⟨b,rfl⟩⟩ := mem_filter.mp ha
      have hh : d*b < d*(q/d) := by simpa only [he] using mem_range.mp ha₁
      exact ⟨b,mem_range.mpr (Nat.lt_of_mul_lt_mul_left hh),rfl⟩
    · intro b hb
      exact (pow_mul _ _ _).symm
  rw [hsum]
  by_cases heq : d=q
  · subst d
    rw [ite_eq_left rfl,Nat.div_self hq]
    simp
  · rw [ite_eq_right heq]
    have hlt : 1<q/d := by
      have hp := Nat.div_pos (Nat.le_of_dvd hq hd) hd0
      by_contra h
      have h' : q/d=1 := by omega
      rw [h',mul_one] at he
      exact heq he
    exact (hr.pow_of_dvd hd0.ne' hd).geom_sum_eq_zero hlt

theorem ram_moebius {q : ℕ} (hq : 0<q) {r : ℂ} (hr : IsPrimitiveRoot r q) :
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), r^a) = (μ q:ℂ) := by
  rw [sum_filter]
  calc
    _ = ∑ a ∈ range q,
        (∑ d ∈ q.divisors.filter (fun d => d∣a), (μ d:ℂ))* r^a := by
      apply sum_congr rfl
      intro a _
      rw [coprime_indicator hq a]
      by_cases hc : a.Coprime q <;> simp [hc]
    _ = ∑ d ∈ q.divisors, (μ d:ℂ) * ∑ a ∈ (range q).filter (fun a => d∣a), r^a := by
      simp_rw [sum_mul,sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
    _ = _ := by
      calc
        _ = ∑ d ∈ q.divisors, if d=q then (μ d:ℂ) else 0 := by
          apply sum_congr rfl
          intro d hd
          rw [divisor_geom_sum hq (Nat.dvd_of_mem_divisors hd) hr]
          by_cases he : d=q <;> simp [he]
        _ = _ := by simp [Nat.mem_divisors_self q hq.ne']

theorem ram_sq {q : ℕ} (hq : 0 < q) {r : ℂ} (hr : IsPrimitiveRoot r q) :
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), r^a)^2 =
      if Squarefree q then 1 else 0 := by
  rw [ram_moebius hq hr]
  by_cases h : Squarefree q
  · rw [ite_eq_left h]
    exact_mod_cast moebius_sq_eq_one_of_squarefree h
  · rw [moebius_eq_zero_of_not_squarefree h,ite_eq_right h]
    simp

theorem ram_small {q : ℕ} (hq : 0 < q) {r : ℂ} (hr : IsPrimitiveRoot r q) :
    ‖∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), r^a‖ ≤ 1 := by
  rw [ram_moebius hq hr,Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n:=q))

end Mode

namespace Mode
open Finset
noncomputable section

theorem wt_succ (f : ℕ → ℂ) (n : ℕ) :
    wt f (n+1) = wt f n + (f (n+1)-f n)/((n:ℂ)+1) := by
  unfold wt
  rw [sum_succ,Nat.cast_add,Nat.cast_one]
  have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h' : (n:ℂ)+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  field_simp
  ring

theorem mode_id (r : ℂ) (X : ℕ) :
    (1-r)*M r X = wt (T r) X - r*wt (rot r) X := by
  induction X with
  | zero => simp [M,wt,T,rot]
  | succ n ih =>
    unfold M at *
    rw [sum_succ,mul_add,ih,wt_succ,wt_succ (rot r),mode_delta,Nat.cast_add,Nat.cast_one]
    unfold rot
    rw [pow_succ]
    ring

theorem wt_sub (f g : ℕ → ℂ) (n : ℕ) :
    wt (fun i => f i-g i) n = wt f n - wt g n := by
  simp only [wt,sub_div,sum_sub_distrib]
  ring

theorem wt_const (c : ℂ) (n : ℕ) :
    wt (oneT c) n = c^2*((n:ℂ)-(harmonic n:ℂ)) := by
  induction n with
  | zero => simp [wt,oneT]
  | succ n ih =>
    rw [wt_succ,ih,harmonic_succ]
    have hd : oneT c (n+1)-oneT c n = n*(c*c) := by
      unfold oneT
      rw [tri_delta,add_sub_cancel_left,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    rw [hd]
    push_cast
    have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring

theorem harmonic_bound {X : ℕ} (hX : 3 ≤ X) :
    (∑ n ∈ Icc 1 X, (n:ℝ)⁻¹) ≤ 2*Real.log X := by
  have h := harmonic_le_one_add_log X
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  linarith only [logX hX,h]

theorem harmonic_complex {X : ℕ} (hX : 3 ≤ X) :
    ‖(harmonic X:ℂ)‖ ≤ 2*Real.log X := by
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_inv,Complex.norm_natCast] using harmonic_bound hX

theorem wt_bound {X : ℕ} (hX : 3 ≤ X) {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n ≤ X, ‖f n‖ ≤ n*B) :
    ‖wt f X‖ ≤ 3*Real.log X*B := by
  have h1 : ‖f X / ((X:ℂ)+1)‖ ≤ B := by
    rw [norm_div,show (X:ℂ)+1 = ((X+1:ℕ):ℂ) by simp,Complex.norm_natCast]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith only [hf X le_rfl,hB]
  have h2 : ‖∑ n ∈ Icc 1 X, f n / ((n:ℂ)*(n+1))‖ ≤ (2*Real.log X)*B := by
    apply (norm_sum_le _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (harmonic_bound hX) hB)
    rw [sum_mul]
    apply sum_le_sum
    intro n hn
    obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn₀
    rw [norm_div,norm_mul,show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by simp,Complex.norm_natCast,
      Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ n*B := hf n hn₁
      _ ≤ (n+1:ℝ)*B := by linarith
      _ = _ := by field_simp
  apply (norm_add_le _ _).trans
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_right (logX hX) hB]

end
end Mode

namespace Mode
open Finset
noncomputable section

theorem tri_comm (u v : ℕ → ℂ) (n : ℕ) : tri u v n = tri v u n := by
  have aux (f g : ℕ → ℂ) : tri f g n =
      ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, if i+j≤n then f i*g j else 0 := by
    unfold tri ps
    refine sum_congr rfl ?_
    intro i hi
    rw [mul_sum,←sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [mem_Icc,mem_filter]
    omega
  rw [aux,aux,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm,mul_comm (u j)]

theorem tri_single {X : ℕ} {u v : ℕ → ℂ} {c : ℂ} {E B : ℝ}
    (h : good X v c E)
    (hu : ∀ i ∈ Icc 1 X, ‖u i‖ ≤ B) (n : ℕ) (hn : n ≤ X) :
    ‖tri u v n - tri u (fun _ => c) n‖ ≤ n*(B*E) := by
  unfold tri
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ _i ∈ Icc 1 n, B*E) ?_ ?_
  · apply sum_le_sum
    intro i hi
    rw [←mul_sub,norm_mul,show ps (fun _ => c) (n-i) = ((n-i:ℕ):ℂ)*c by
      simp only [ps,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]]
    have h' := h (n-i) ((Nat.sub_le _ _).trans hn)
    exact mul_le_mul (hu i (Icc_subset_Icc_right hn hi)) h' (norm_nonneg _)
      ((norm_nonneg _).trans (hu i (Icc_subset_Icc_right hn hi)))
  · simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,le_refl]

theorem z_bound {X i : ℕ} (hi : i ∈ Icc 1 X) :
    |z i| ≤ Real.log X+1 := by
  have hl := ArithmeticFunction.vonMangoldt_le_log (n:=i)
  have hg := ArithmeticFunction.vonMangoldt_nonneg (n:=i)
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have hl' : Real.log i ≤ Real.log X :=
    Real.log_le_log (by positivity) (by exact_mod_cast h2)
  unfold z
  rw [abs_le]
  constructor <;> linarith

theorem T_bound {X : ℕ} (hX : 3 ≤ X) {r c : ℂ} (hr : ‖r‖ = 1) (hc : ‖c‖ ≤ 1)
    {E : ℝ} (he : 0 ≤ E) (h : good X (twist r) c E) (n : ℕ) (hn : n ≤ X) :
    ‖T r n - oneT c n‖ ≤ n*(3*Real.log X*E) := by
  have h₁ := tri_single (u:=twist r) (B:=Real.log X+1) h (by
    intro i hi
    rw [twist,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,hr,one_pow,mul_one]
    exact z_bound hi) n hn
  have h₂ := tri_single (u:=fun _ => c) (B:=1) h (by intro _ _;exact hc) n hn
  rw [tri_comm (fun _ => c) (twist r)] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tri (twist r) (fun _ => c) n) _).trans
    ((add_le_add h₁ h₂).trans ?_)
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  nlinarith only [mul_le_mul_of_nonneg_right (logX hX) he]

theorem rot_bound {X : ℕ} (hX : 3 ≤ X) {r : ℂ} (hr : ‖r‖ = 1)
    {E : ℝ} (he : 0 ≤ E) (h : good X (twist 1) 0 E) (n : ℕ) (hn : n ≤ X) :
    ‖rot r n‖ ≤ n*(3*Real.log X*E) := by
  have hz : oneT 0 n = 0 := by simp [oneT,tri]
  have h' := T_bound hX (norm_one (α:=ℂ)) (by simp : ‖(0:ℂ)‖ ≤ 1) he h n hn
  rw [hz,sub_zero,tri_one] at h'
  rw [rot,norm_mul,norm_pow,hr,one_pow,mul_one]
  exact h'

theorem mode_bound {X : ℕ} (hX : 3 ≤ X) {r c : ℂ} (hr : ‖r‖ = 1) (hc : ‖c‖ ≤ 1)
    {E : ℝ} (he : 1 ≤ E) (h : good X (twist r) c E) (h₀ : good X (twist 1) 0 E) :
    ‖(1-r)*M r X - c^2*X‖ ≤ 20*(Real.log X)^2*E := by
  have hl := logX hX
  have hp : 0 ≤ E := by linarith
  have hB : 0 ≤ 3*Real.log X*E := by positivity
  have ha := wt_bound hX hB (f:=fun n => T r n - oneT c n) (T_bound hX hr hc hp h)
  rw [wt_sub,wt_const] at ha
  have hb := wt_bound hX hB (rot_bound hX hr hp h₀)
  have hb' : ‖r * wt (rot r) X‖ ≤ 3*Real.log X*(3*Real.log X*E) := by
    rwa [norm_mul,hr,one_mul]
  have hc' : ‖c^2*(harmonic X:ℂ)‖ ≤ 2*Real.log X := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)).trans
      (harmonic_complex hX)
  rw [mode_id,show wt (T r) X - r * wt (rot r) X - c ^ 2 * X =
      (wt (T r) X - c^2*((X:ℂ)-(harmonic X:ℂ))) - r * wt (rot r) X -
      c^2*(harmonic X:ℂ) by ring]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb')) hc').trans
  have hle : Real.log X ≤ (Real.log X)^2 := by nlinarith
  have ht := hle.trans (le_mul_of_one_le_right (sq_nonneg _) he)
  linarith only [ht]

end
end Mode

namespace Mode
open Finset
noncomputable section

theorem mode_root {a q : ℕ} (hq : 1 < q) (hc : a.Coprime q) :
    IsPrimitiveRoot (e (-2*Real.pi*a/q)) q := by
  have h := (Complex.isPrimitiveRoot_exp_of_coprime a q (by omega) hc).inv
  unfold e
  rw [←Complex.exp_neg] at h
  convert h using 2
  push_cast
  ring

theorem mode_power (t : ℝ) (n : ℕ) : e (t*n) = e t ^ n := by
  unfold e
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem chord {q : ℕ} (hq : 1 < q) {r : ℂ} (hr : IsPrimitiveRoot r q) :
    1 ≤ q*‖1-r‖ := by
  have hn := hr.norm'_eq_one (by omega)
  have hpow (i : ℕ) : ‖1-r^i‖ ≤ i*‖1-r‖ := by
    rw [norm_sub_rev,←geom_sum_mul,norm_mul,norm_sub_rev r]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simp [norm_pow,hn]
  have hsum : (∑ i ∈ range q, (1-r^i)) = (q:ℂ) := by
    rw [sum_sub_distrib,hr.geom_sum_eq_zero hq]
    simp
  have hreal : 0 < (q:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hreal
  calc
    (q:ℝ)*1 = ‖∑ i ∈ range q, (1-r^i)‖ := by rw [hsum,Complex.norm_natCast,mul_one]
    _ ≤ ∑ i ∈ range q, ‖1-r^i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range q, q*‖1-r‖ := by
      apply sum_le_sum
      intro i hi
      refine (hpow i).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (norm_nonneg _)
    _ = _ := by simp

theorem geom {q : ℕ} (hq : 1 < q) {r : ℂ} (hr : IsPrimitiveRoot r q) (n : ℕ) :
    ‖∑ i ∈ Icc 1 n, r^i‖ ≤ 2*q := by
  have hn := hr.norm'_eq_one (by omega)
  have h₁ : ‖(∑ i ∈ Icc 1 n, r^i) * (r-1)‖ ≤ 2 := by
    rw [←Ico_add_one_right_eq_Icc,geom_sum_Ico_mul r (by omega),pow_one]
    apply (norm_sub_le _ _).trans
    rw [norm_pow,hn,one_pow]
    norm_num
  rw [norm_mul,norm_sub_rev r] at h₁
  calc
    _ ≤ ‖∑ i ∈ Icc 1 n, r^i‖ * (q*‖1-r‖) :=
      le_mul_of_one_le_right (norm_nonneg _) (chord hq hr)
    _ = ‖∑ i ∈ Icc 1 n, r^i‖ * ‖1-r‖ * q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)

end
end Mode

namespace Mode
open Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def ap (n q a : ℕ) := ∑ k ∈ Icc 1 n with k % q = a, Λ k

def main (n q a : ℕ) : ℝ := if a.Coprime q then (n:ℝ)/q.totient else 0

def m (q : ℕ) (r : ℂ) :=
  (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), r^a)/(q.totient:ℂ)

def b (q : ℕ) : ℝ := if Squarefree q then 1/(q.totient:ℝ)^2 else 0

theorem m_sq {q : ℕ} (hq : 0 < q) {r : ℂ} (hr : IsPrimitiveRoot r q) :
    m q r ^ 2 = (b q:ℂ) := by
  rw [m,div_pow,ram_sq hq hr]
  by_cases h : Squarefree q <;> simp [b,h]

theorem m_le {q : ℕ} (hq : 0 < q) {r : ℂ} (hr : IsPrimitiveRoot r q) :
    ‖m q r‖ ≤ 1 := by
  have hp : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [m,norm_div,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) hp).trans (ram_small hq hr)

theorem sum_main {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (∑ a ∈ range q, main n q a) = (n:ℝ) := by
  unfold main
  have hp : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have he : (range q).filter (fun a => a.Coprime q) = (range q).filter q.Coprime := by
    ext a
    simp only [mem_filter,Nat.coprime_comm (n:=a) (m:=q)]
  rw [←sum_filter,he,sum_const,nsmul_eq_mul,←Nat.totient_eq_card_coprime]
  field_simp

theorem sum_ap {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (∑ a ∈ range q, ap n q a) = ∑ k ∈ Icc 1 n, Λ k :=
  sum_fiberwise_of_maps_to (g:=fun k => k % q)
    (fun k _ => mem_range.mpr (Nat.mod_lt k hq)) _

theorem fourier_ap {q : ℕ} (hq : 0 < q) {r : ℂ} (hr : IsPrimitiveRoot r q) (n : ℕ) :
    (∑ a ∈ range q, (ap n q a:ℂ)*r^a) = ∑ k ∈ Icc 1 n, (Λ k:ℂ)*r^k := by
  rw [←sum_fiberwise_of_maps_to (g:=fun k => k % q)
    (fun k (_ : k ∈ Icc 1 n) => mem_range.mpr (Nat.mod_lt k hq)) (fun k => (Λ k:ℂ)*r^k)]
  apply sum_congr rfl
  intro a _
  rw [ap,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [←(mem_filter.mp hk).2,←pow_eq_pow_mod k hr.pow_eq_one]

theorem fourier_main (q n : ℕ) (r : ℂ) :
    (∑ a ∈ range q, (main n q a:ℂ)*r^a) = n*m q r := by
  unfold m
  rw [←mul_div_assoc,sum_filter,mul_sum,sum_div]
  apply sum_congr rfl
  intro a _
  by_cases h : a.Coprime q
  · rw [main,ite_eq_left h,ite_eq_left h,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
    ring
  · simp [main,h]

theorem ap_abs {q : ℕ} (hq : 0 < q) (n : ℕ) {E : ℝ} (he : 0 ≤ E)
    (hp : |(∑ k ∈ Icc 1 n, Λ k) - (n:ℝ)| ≤ E)
    (ha : ∀ a < q, Nat.Coprime a q → |ap n q a - (n:ℝ)/q.totient| ≤ E) :
    (∑ a ∈ range q, |ap n q a - main n q a|) ≤ E + q*(2*E) := by
  calc
    _ ≤ ∑ a ∈ range q, (ap n q a - main n q a + 2*E) := by
      apply sum_le_sum
      intro a ha'
      have hl : -E ≤ ap n q a - main n q a := by
        unfold main
        split
        · exact (abs_le.mp (ha a (mem_range.mp ha') (by assumption))).1
        · have hx : 0 ≤ ap n q a :=
            sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          linarith
      exact abs_le.mpr (by constructor <;> linarith)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_main hq,sum_ap hq,sum_const,nsmul_eq_mul,card_range]
      exact add_le_add_left (abs_le.mp hp).2 _

theorem ap_one (n : ℕ) : ap n 1 0 = ∑ k ∈ Icc 1 n, Λ k := by simp [ap,Nat.mod_one]

theorem prefix_zero (n : ℕ) :
    ‖ps (twist 1) n - n*(0:ℂ)‖ = |(∑ k ∈ Icc 1 n, Λ k) - (n:ℝ)| := by
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  simp [ps,twist,z,sum_sub_distrib,Nat.card_Icc]

theorem prefix_twist {q : ℕ} (hq : 1 < q) {r : ℂ} (hr : IsPrimitiveRoot r q)
    (n : ℕ) {E : ℝ} (he : 1 ≤ E)
    (hp : |(∑ k ∈ Icc 1 n, Λ k) - (n:ℝ)| ≤ E)
    (ha : ∀ a < q, Nat.Coprime a q → |ap n q a - (n:ℝ)/q.totient| ≤ E) :
    ‖ps (twist r) n - n*m q r‖ ≤ 5*q*E := by
  have hq' : 0 < q := by omega
  have hn := hr.norm'_eq_one hq'.ne'
  have heq : ps (twist r) n - n*m q r =
      (∑ a ∈ range q, ((ap n q a-main n q a:ℝ):ℂ)*r^a) - ∑ k ∈ Icc 1 n, r^k := by
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,fourier_ap hq' hr,fourier_main]
    simp only [ps,twist,z,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,sum_sub_distrib]
    ring
  rw [heq]
  apply (norm_sub_le _ _).trans
  have h₁ := ap_abs hq' n (show 0 ≤ E by linarith) hp ha
  have h₂ := geom hq hr n
  apply (add_le_add (norm_sum_le _ _) h₂).trans
  simp only [norm_mul,norm_pow,hn,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  nlinarith only [h₁,le_mul_of_one_le_left (by linarith : 0 ≤ E) hq₁,
    le_mul_of_one_le_right (Nat.cast_nonneg q) he]

end
end Mode

namespace Mode
open Finset Filter
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def SW : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ n q a : ℕ, 2 ≤ n → 1 ≤ q → (q:ℝ) ≤ (Real.log n)^A → a < q → a.Coprime q →
    |ap n q a - (n:ℝ)/q.totient| ≤ C*n*Real.exp (-c*Real.sqrt (Real.log n))

def accuracy (X q : ℕ) (E : ℝ) : Prop :=
  ∀ n ≤ X, ∀ a < q, Nat.Coprime a q → |ap n q a - (n:ℝ)/q.totient| ≤ E

def uniform : Prop :=
  ∀ A K : ℝ, 0 < A → 0 < K → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    let E := C*X/(Real.log X)^K
    1 ≤ E ∧ ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log X)^A → accuracy X q E

theorem decay {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → t^K * Real.exp (-c*t) ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero K c hc).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨1+(max N 0)^K,by positivity,?_⟩
  intro t ht
  by_cases h : N ≤ t
  · exact (hN t h).le.trans (le_add_of_nonneg_right (by positivity))
  have he : Real.exp (-c*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  apply (mul_le_of_le_one_right (by positivity) he).trans
  exact le_add_of_nonneg_of_le zero_le_one
    (Real.rpow_le_rpow ht ((le_of_not_ge h).trans (le_max_left _ _)) hK.le)

def short (X : ℕ) : ℝ := 2*Real.exp 2 * Real.exp (Real.log X / 2) * Real.log X

theorem short_cap {K : ℝ} (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, 3 ≤ X → short X * (Real.log X)^K ≤ B*X := by
  obtain ⟨D,hD,h⟩ := decay (K:=K+1) (c:=1/2) (by positivity) (by norm_num)
  refine ⟨2*Real.exp 2*D,by positivity,?_⟩
  intro X hX
  have hx : 0 < Real.log X := lt_of_lt_of_le zero_lt_one (logX hX)
  have h₁ := h (Real.log X) hx.le
  rw [Real.rpow_add_one hx.ne'] at h₁
  have ht : Real.exp (Real.log X / 2) = Real.exp (-(1/2:ℝ)*Real.log X) * X := by
    conv => rhs; arg 2; rw [←Real.exp_log (show (0:ℝ) < X by positivity)]
    rw [←Real.exp_add]
    congr 1
    ring
  unfold short
  rw [ht]
  have hb := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*Real.exp 2*X by positivity)
  linarith only [hb]

theorem short_ge {X : ℕ} (hX : 3 ≤ X) : 1 ≤ short X := by
  have hl := logX hX
  unfold short
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (Real.one_le_exp_iff.mpr (by norm_num)))
      (Real.one_le_exp_iff.mpr (by linarith))) hl

theorem short_ap {X q n : ℕ} (hX : 3 ≤ X) (hq : 1 ≤ q) (hn : n ≤ X)
    (hs : Real.log n ≤ 2 + Real.log X / 2) (a : ℕ) :
    |ap n q a - (n:ℝ)/q.totient| ≤ short X := by
  have hl := logX hX
  have h0 : 0 ≤ Real.log X := by linarith
  have h₁ : (n:ℝ) ≤ Real.exp 2 * Real.exp (Real.log X / 2) := by
    rw [←Real.exp_add]
    by_cases h : n=0
    · rw [h,Nat.cast_zero]
      exact (Real.exp_pos _).le
    rw [←Real.log_le_iff_le_exp (by positivity)]
    exact hs
  have hp : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hx : ap n q a ≤ n*Real.log X := by
    unfold ap
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, Real.log X := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hk₀,hk₁⟩ := mem_Icc.mp hk
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hk₁.trans hn))
      _ = _ := by simp [nsmul_eq_mul]
  have hy : (n:ℝ)/q.totient ≤ n*Real.log X :=
    (div_le_self (by positivity) hp).trans (le_mul_of_one_le_right (by positivity) hl)
  have hz : 0 ≤ ap n q a := sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hr : 0 ≤ (n:ℝ)/q.totient := by positivity
  unfold short
  have hm := mul_le_mul_of_nonneg_right h₁ h0
  rw [abs_le]
  constructor <;> linarith only [hx,hy,hz,hr,hm]

end
end Mode

namespace Mode
open Finset
noncomputable section

theorem long_cap {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ n X : ℕ, 3 ≤ X → 2 + Real.log X / 2 < Real.log n →
      Real.exp (-c*Real.sqrt (Real.log n)) * (Real.log X)^K ≤ B := by
  obtain ⟨D,hD,h⟩ := decay (K:=2*K) (by positivity) hc
  refine ⟨2^K*D,by positivity,?_⟩
  intro n X hX hn
  have hx : 0 < Real.log X := zero_lt_one.trans_le (logX hX)
  have hn' : 0 < Real.log n := by linarith
  have ht := h (Real.sqrt (Real.log n)) (by positivity)
  rw [Real.rpow_mul (by positivity),Real.rpow_two,Real.sq_sqrt hn'.le] at ht
  have hm := Real.rpow_le_rpow hx.le (by linarith : Real.log X ≤ 2*Real.log n) hK.le
  rw [Real.mul_rpow (by norm_num) hn'.le] at hm
  apply (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (2:ℝ)^K by positivity)]

theorem pass_modulus {X n q : ℕ} {A : ℝ} (hX : 3 ≤ X) (hA : 0 < A)
    (hq : (q:ℝ) ≤ (Real.log X)^A) (hn : 2 + Real.log X / 2 < Real.log n) :
    2 ≤ n ∧ (q:ℝ) ≤ (Real.log n)^(2*A) := by
  have hx := logX hX
  have hl : 2 < Real.log n := by linarith
  constructor
  · by_contra! h
    have h' : n = 0 ∨ n = 1 := by omega
    rcases h' with h'|h' <;> simp [h'] at hl <;> linarith
  · have hm : Real.log X ≤ (Real.log n)^2 := by nlinarith
    rw [Real.rpow_mul (by linarith),Real.rpow_two]
    exact hq.trans (Real.rpow_le_rpow (by linarith) hm hA.le)

theorem uniform_of_sw (hs : SW) : uniform := by
  intro A K hA hK
  obtain ⟨C,c,hC,hc,h⟩ := hs (2*A) (by positivity)
  obtain ⟨D,hD,hd⟩ := short_cap hK
  obtain ⟨B,hB,hb⟩ := long_cap hK hc
  refine ⟨D+B*C,by positivity,?_⟩
  intro X hX
  have hx : 0 < Real.log X := zero_lt_one.trans_le (logX hX)
  have h₀ : short X ≤ (D+B*C)*X/(Real.log X)^K := by
    rw [le_div_iff₀ (by positivity)]
    exact (hd X hX).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))
  refine ⟨(short_ge hX).trans h₀,?_⟩
  intro q hq hq' n hn a ha hac
  by_cases ht : Real.log n ≤ 2 + Real.log X/2
  · exact (short_ap hX hq hn ht a).trans h₀
  obtain ⟨hn₂,hq₂⟩ := pass_modulus hX hA hq' (not_le.mp ht)
  refine (h n q a hn₂ hq hq₂ ha hac).trans ?_
  rw [le_div_iff₀ (by positivity),mul_assoc]
  have h₁ := hb n X hX (not_le.mp ht)
  have hm := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ C*n by positivity)
  have hn' := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ X by exact_mod_cast hn)
    (show 0 ≤ B*C by positivity)
  linarith only [hm,hn',show 0 ≤ D*X by positivity]

end
end Mode

namespace Mode
open Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem estimate {X q : ℕ} (hX : 3 ≤ X) (hq : 1 < q)
    {r : ℂ} (hr : IsPrimitiveRoot r q)
    {E : ℝ} (he : 1 ≤ E) (h₀ : accuracy X 1 E) (h : accuracy X q E) :
    ‖M r X/(X:ℂ) - (b q:ℂ)/(1-r)‖*X ≤ 100*(q:ℝ)^2*(Real.log X)^2*E := by
  have hq' : 0 < q := by omega
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hp (n : ℕ) (hn : n ≤ X) : |(∑ k ∈ Icc 1 n, Λ k) - (n:ℝ)| ≤ E := by
    simpa [ap_one] using h₀ n hn 0 (by norm_num) (by simp)
  have he' : E ≤ 5*q*E := le_mul_of_one_le_left
    (by linarith) (by linarith only [hq₁])
  have ha : good X (twist r) (m q r) (5*q*E) := by
    intro n hn
    exact prefix_twist hq hr n he (hp n hn) (h n hn)
  have hz : good X (twist 1) 0 (5*q*E) := by
    intro n hn
    rw [prefix_zero]
    exact (hp n hn).trans he'
  have heq : (M r X/(X:ℂ) - (b q:ℂ)/(1-r)) * X * (1-r) = (1-r)*M r X - m q r^2 * X := by
    have hne : 1-r ≠ 0 := sub_ne_zero.mpr (hr.ne_one hq).symm
    have hx : (X:ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
    rw [m_sq hq' hr]
    field_simp
  have hs := mode_bound hX (hr.norm'_eq_one hq'.ne') (m_le hq' hr) (he.trans he') ha hz
  rw [←heq,norm_mul,norm_mul,Complex.norm_natCast] at hs
  let J := M r X/(X:ℂ) - (b q:ℂ)/(1-r)
  calc
    _ ≤ ‖J‖*X * (q*‖1-r‖) :=
      le_mul_of_one_le_right (by positivity) (chord hq hr)
    _ = ‖J‖*X * ‖1-r‖ * q := by ring
    _ ≤ 20*(Real.log X)^2*(5*q*E) * q := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

theorem extract (hs : SW) :
    ∀ A D : ℝ, 0 < A → 0 < D → ∃ C : ℝ, 0 < C ∧
    ∀ X a q : ℕ, 3 ≤ X → 1 ≤ a → a < q → Nat.Coprime a q →
      (q:ℝ) ≤ (Real.log X)^A →
      let t := -2*Real.pi*a/q
      ‖(∑ n ∈ Icc 1 X, (S n:ℂ)*e (t*n)/(n:ℂ))/(X:ℂ) -
        (b q:ℂ)/(1-e t)‖ ≤ C/(Real.log X)^D := by
  intro A D hA hD
  obtain ⟨C,hC,h⟩ := uniform_of_sw hs A (A+A+2+D) hA (by positivity)
  refine ⟨100*C,by positivity,?_⟩
  intro X a q hX ha haq hc hq
  have hq' : 1 < q := by omega
  have hx : (0:ℝ) < X := by positivity
  have hl : 0 < Real.log X := zero_lt_one.trans_le (logX hX)
  obtain ⟨he,hb⟩ := h X hX
  have h₀ := hb 1 le_rfl (by simpa only [Nat.cast_one] using Real.one_le_rpow (logX hX) hA.le)
  have hh := estimate hX hq' (mode_root hq' hc) he h₀ (hb q hq'.le hq)
  simp only [mode_power]
  apply le_of_mul_le_mul_right _ hx
  apply hh.trans
  calc
    _ ≤ 100*((Real.log X)^A)^2*(Real.log X)^2*(C*X/(Real.log X)^(A+A+2+D)) := by
      gcongr
    _ = _ := by
      rw [Real.rpow_add hl,Real.rpow_add hl,Real.rpow_add hl,Real.rpow_two]
      field_simp

end
end Mode
