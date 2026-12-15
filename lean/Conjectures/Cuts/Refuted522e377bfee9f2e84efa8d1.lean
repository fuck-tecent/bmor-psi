import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount

open Finset ArithmeticFunction
open Conjectures.Goldbach.GmDirichletZeroCountAux.ZetaCaseQ1
noncomputable section
namespace Sampling

set_option maxHeartbeats 1200000 in
private lemma step {f g : ℝ → ℂ} {a B : ℝ} (k : ℕ)
    (hd : ∀ x ≥ a, HasDerivAt f (g x) x)
    (hb : ∀ x ≥ a, ‖(fwdDiff 1)^[k] g x‖ ≤ B) :
    ∀ x ≥ a, ‖(fwdDiff 1)^[k+1] f x‖ ≤ B := by
  have der (n : ℕ) (x : ℝ) (hx : a ≤ x) :
      HasDerivAt ((fwdDiff 1)^[n] f) ((fwdDiff 1)^[n] g x) x := by
    induction n generalizing x with
    | zero => exact hd x hx
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ((ih (x+1) (by linarith)).comp_add_const x 1).sub (ih x hx)
  intro x hx
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := (fwdDiff 1)^[k] f) (f' := (fwdDiff 1)^[k] g)
    (fun y hy => (der k y hy).hasDerivWithinAt) hb (convex_Ici a)
    (show x ∈ Set.Ici a from hx) (show x+1 ∈ Set.Ici a from by change a ≤ _; linarith)
  rw [Function.iterate_succ_apply']
  simpa [fwdDiff,add_sub_cancel_left] using h

set_option maxHeartbeats 1200000 in
private lemma bound (k : ℕ) (a : ℝ) (ha : 1 ≤ a) (z c : ℂ)
    (hz : z.re < 0) (hs : ‖z‖ + k ≤ 1.2*a) :
    ∀ x ≥ a, ‖(fwdDiff 1)^[k] (fun y : ℝ => c * (y : ℂ)^z) x‖ ≤
      ‖c‖ * a^z.re * 1.2^k := by
  have ap : 0 < a := by linarith
  induction k generalizing z c with
  | zero =>
    intro x hx
    simp only [Function.iterate_zero_apply,pow_zero,mul_one,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (ap.trans_le hx)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ap hx hz.le) (norm_nonneg _)
  | succ k ih =>
    have zn : z ≠ 0 := by intro h; simp [h] at hz
    refine step (g := fun y => c*z*(y : ℂ)^(z-1)) k (fun x hx => ?_) ?_
    · rw [mul_assoc]
      exact (hasDerivAt_ofReal_cpow_const (ap.trans_le hx).ne' zn).const_mul c
    intro x hx
    push_cast at hs
    refine (ih (z-1) (c*z) (by simp; linarith) (by
      have ht := norm_sub_le z 1
      rw [norm_one] at ht
      linarith) x hx).trans ?_
    rw [norm_mul,Complex.sub_re,Complex.one_re,Real.rpow_sub_one ap.ne',pow_succ]
    calc
      _ = ‖c‖ * a^z.re * 1.2^k * (‖z‖ / a) := by ring
      _ ≤ ‖c‖ * a^z.re * 1.2^k * 1.2 := by
        gcongr
        exact (div_le_iff₀ ap).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      _ = _ := by ring

def term (z : ℂ) (x : ℝ) := (analyticOrderNatAt riemannZeta z : ℂ)*(x : ℂ)^z/z
def Z (S : Finset ℂ) := ∑ z ∈ S, term z

set_option maxHeartbeats 1200000 in
lemma upper (k : ℕ) (a T : ℝ) (ha : 1 ≤ a) (ht : T + k + 2 ≤ 1.2*a)
    (S : Finset ℂ) (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ riemannZeta z = 0) :
    ‖(fwdDiff 1)^[k+1] (Z S) a‖ ≤
      (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) * 1.2^k := by
  rw [Z,fwdDiff_iter_finsetSum,Finset.sum_apply,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  obtain ⟨hp,hl,hi,_⟩ := hs z hz
  have zn : z ≠ 0 := by intro h; simp [h] at hp
  let c : ℂ := analyticOrderNatAt riemannZeta z
  refine step (g := fun y => c*(y : ℂ)^(z-1)) k ?_ ?_ a le_rfl
  · intro x hx
    have h := ((hasDerivAt_ofReal_cpow_const (show x ≠ 0 by linarith) zn).const_mul c).div_const z
    rw [show c * (z * (x : ℂ)^(z-1)) / z = c*(x : ℂ)^(z-1) by field_simp] at h
    exact h
  intro x hx
  have hn := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hp] at hn
  have hr : (z-1).re < 0 := by simp [hl]
  refine (bound k a ha (z-1) c hr (by
    have h := norm_sub_le z 1
    rw [norm_one] at h
    linarith) x hx).trans ?_
  have h := Real.rpow_le_rpow_of_nonpos zero_lt_one ha hr.le
  rw [Real.one_rpow] at h
  unfold c
  rw [Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h) (by positivity)
set_option maxHeartbeats 1200000 in
lemma big (n : ℕ) (hn : 600 ≤ n) : 12 * 4^n ≤ n * n.centralBinom := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.centralBinom,Nat.choose_eq_factorial_div_factorial (by norm_num)]
    rw [show (4:ℕ)^600 = (4^200)^3 by rw [← pow_mul]]
    norm_num
  | succ n hn ih =>
    rw [Nat.succ_mul_centralBinom_succ,pow_succ]
    nlinarith

set_option maxHeartbeats 1200000 in
lemma large (m p : ℕ) (hm : 300 ≤ m) (hp : 2^m < p) :
    4 * (2:ℝ)^(4*m) ≤ ((4*m).choose (2*m) : ℝ) * Real.log p := by
  have h : 12 * (4:ℝ)^(2*m) ≤ 2*(m:ℝ)*((4*m).choose (2*m) : ℝ) := by
    have u := big (2*m) (by omega)
    rw [Nat.centralBinom,show 2*(2*m)=4*m by ring] at u
    exact_mod_cast u
  rw [show 4*m = 2*(2*m) by ring, pow_mul, show 2*(2*m)=4*m by ring]
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^m)
    (show (2:ℝ)^m ≤ p by exact_mod_cast hp.le)
  rw [Real.log_pow] at hl
  have ht : 2*(m:ℝ) ≤ 3*Real.log p := by nlinarith [Real.log_two_gt_d9]
  norm_num at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) ((4*m).choose (2*m)))]

set_option maxHeartbeats 1200000 in
lemma lower (m p : ℕ) (hm : 300 ≤ m) (hp : 2^m < p) (hp' : Nat.Prime p)
    (hpm : 2*m+2 ≤ p) (F : ℝ → ℂ) (a : ℝ)
    (h : ∀ i : ℕ, i ≤ 4*m →
      |-(F (a+i)).re - vonMangoldt (p-2*m+i)| ≤ 2) :
    (2:ℝ)^(4*m) ≤ ‖(fwdDiff 1)^[4*m] F a‖ := by
  let w (i : ℕ) : ℝ := (4*m).choose i
  let b (i : ℕ) := (-1:ℝ)^(4*m-i) * w i * (F (a+i)).re
  have pos (i : ℕ) (hi : i ∈ range (4*m+1)) : 0 ≤ 3*w i - b i := by
    have ii := mem_range.mp hi
    have ht := abs_le.mp (h i (by omega))
    have hw : 0 ≤ w i := by unfold w; positivity
    unfold b
    rcases Nat.even_or_odd (4*m-i) with he | ho
    · rw [he.neg_one_pow,one_mul]
      nlinarith [vonMangoldt_nonneg (n := p-2*m+i)]
    · rw [ho.neg_one_pow]
      have op := hp'.odd_of_ne_two (by omega)
      have ev : 2 ∣ p-2*m+i := by
        rw [← even_iff_two_dvd,Nat.even_iff]
        rw [Nat.odd_iff] at ho op
        omega
      have hv : vonMangoldt (p-2*m+i) ≤ 1 := by
        rw [vonMangoldt_apply,(Nat.minFac_eq_two_iff _).mpr ev]
        split
        · push_cast; linarith [Real.log_two_lt_d9]
        · norm_num
      nlinarith
  have single := single_le_sum pos (show 2*m ∈ range (4*m+1) by simp; omega)
  rw [sum_sub_distrib, ← mul_sum] at single
  have sw : ∑ i ∈ range (4*m+1), w i = (2:ℝ)^(4*m) := by
    unfold w
    exact_mod_cast Nat.sum_range_choose (4*m)
  rw [sw] at single
  have hc := (abs_le.mp (h (2*m) (by omega))).1
  rw [Nat.sub_add_cancel (by omega),vonMangoldt_apply_prime hp'] at hc
  have ce : b (2*m) = w (2*m) * (F (a+↑(2*m : ℕ))).re := by
    unfold b
    rw [(show Even (4*m-2*m) by rw [Nat.even_iff]; omega).neg_one_pow,one_mul]
  rw [ce] at single
  have heq : ((fwdDiff 1)^[4*m] F a).re = ∑ i ∈ range (4*m+1), b i := by
    rw [fwdDiff_iter_eq_sum_shift,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases Nat.even_or_odd (4*m-i) with he | ho
    · simp [b,w,zsmul_eq_mul,he.neg_one_pow]
    · simp [b,w,zsmul_eq_mul,ho.neg_one_pow]
  have hn := (abs_le.mp (Complex.abs_re_le_norm ((fwdDiff 1)^[4*m] F a))).1
  rw [heq] at hn
  have hw : 0 ≤ w (2*m) := by unfold w; positivity
  have hh : 4 * (2:ℝ)^(4*m) ≤ w (2*m) * Real.log p := large m p hm hp
  nlinarith [mul_le_mul_of_nonneg_left hc hw]

set_option maxHeartbeats 1200000 in
lemma count (T : ℝ) (ht : 2 ≤ T) (S : Finset ℂ)
    (hs : ∀ r : ℂ, r ∈ S ↔ 0 < r.re ∧ r.re < 1 ∧ |r.im| ≤ T ∧ riemannZeta r = 0) :
    ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) ≤ 4*T^2 := by
  obtain ⟨U,hu,h⟩ := zeta_zero_count ht
  have he : U = S := by ext r; rw [hu,hs]
  subst U
  have tp : 0 < T := by linarith
  have hpi := Real.pi_gt_three
  have hd : 1 ≤ 2*Real.pi*Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
  have hl := Real.log_le_sub_one_of_pos (show 0 < T/(2*Real.pi*Real.exp 1) by positivity)
  have ht' := div_le_self tp.le hd
  have hr : T/Real.pi * Real.log (T/(2*Real.pi*Real.exp 1)) ≤ T*T :=
    mul_le_mul_of_nonneg_left (show Real.log (T/(2*Real.pi*Real.exp 1)) ≤ T by linarith)
      (by positivity : 0 ≤ T/Real.pi) |>.trans
      (mul_le_mul_of_nonneg_right (div_le_self tp.le (by linarith)) tp.le)
  push_cast at h
  nlinarith [(abs_le.mp h).2, Real.log_le_sub_one_of_pos tp]

set_option maxHeartbeats 1200000 in
lemma grows (m : ℕ) (hm : 300 ≤ m) : 100*m+100 ≤ 2^m := by
  have hh : 20 ≤ m := by omega
  clear hm
  induction m, hh using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

set_option maxHeartbeats 1200000 in
lemma small (m : ℕ) (hm : 300 ≤ m) (T : ℝ) (ht : 0 ≤ T) (hu : T ≤ 3*2^m) :
    4*T^2*1.2^(4*m) < (2:ℝ)^(4*m) := by
  have h : 36*(4*1.2^4:ℝ)^m < (2^4:ℝ)^m := by
    have hh : 10 ≤ m := by omega
    clear hm hu
    induction m, hh using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ,pow_succ (2^4:ℝ)]
      rw [← mul_assoc]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ih (by norm_num) (by positivity) (by positivity)
  calc
    _ ≤ 4*(3*2^m)^2*1.2^(4*m) := by gcongr
    _ = 36*(4*1.2^4:ℝ)^m := by rw [mul_pow (4:ℝ),pow_mul,show (4:ℝ)^m = (2^m)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
    _ < _ := by rw [pow_mul (2:ℝ) 4 m]; exact h

set_option maxHeartbeats 1200000 in
lemma corr (x : ℝ) (hx : 1.5 ≤ x) :
    -1 ≤ Real.log (1-1/x^2) ∧ Real.log (1-1/x^2) ≤ 0 := by
  have hp : 0 < x^2 := by nlinarith
  have hu : 1/x^2 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  constructor
  · have hl := Real.log_le_log (by norm_num : (0:ℝ) < 1/2)
      (show 1/2 ≤ 1-1/x^2 by linarith)
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at hl
    linarith [Real.log_two_lt_d9]
  · exact Real.log_nonpos (by linarith) (by linarith [one_div_pos.mpr hp])
end Sampling
open Sampling


set_option maxHeartbeats 1200000 in
theorem Conjectures.Cuts.Refuted522e377bfee9f2e84efa8d1 : ¬ (by
  classical
  exact
    let zeros := fun (T : ℝ) (S : Finset ℂ) => ∀ r : ℂ,
     (r ∈ S ↔ 0 < r.re ∧ r.re < 1 ∧ |r.im| ≤ T ∧ riemannZeta r = 0)
    let W := fun (S : Finset ℂ) (x : ℝ) =>
     x - (∑ r ∈ S, (analyticOrderNatAt riemannZeta r : ℂ)*(x : ℂ)^r/r).re -
     Real.log (2*Real.pi) - Real.log (1-1/x^2)/2
    let J := fun (S : Finset ℂ) (n : ℕ) => W S (n+1/2) - W S ((n : ℝ)-1/2)
    let L := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let C := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, L n
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let T := (N : ℝ)
    ∃ S : Finset ℂ, zeros T S ∧ ∀ n : ℕ, 2 ≤ n → n ≤ N → |J S n - L n| ≤ 1/8) := by
  intro h
  dsimp only at h
  obtain ⟨N₀,h⟩ := h
  obtain ⟨m,hm,hm0⟩ : ∃ m : ℕ, 300 ≤ m ∧ N₀ ≤ m := ⟨N₀+300, by omega, by omega⟩
  have hg := grows m hm
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^m) (by positivity)
  let N := p + 2*m
  have hn : N₀ ≤ N := by
    unfold N
    omega
  obtain ⟨S,hs,hj⟩ := h N hn
  let a : ℝ := (p:ℝ) - 2*m - 1/2
  have hpm : 100*(m:ℝ)+100 ≤ p := by exact_mod_cast hg.trans hlo.le
  have ha : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) m]
  have ht : (N:ℝ) + ↑(4*m : ℕ) + 2 ≤ 1.2*a := by
    unfold a N
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hT : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by unfold N; omega)
  have hu : (N:ℝ) ≤ 3*2^m := by exact_mod_cast (show N ≤ 3*2^m by unfold N; omega)
  have boundZ := upper (4*m) a N ha ht S (fun z hz => (hs z).mp hz)
  have hcount := count N hT S hs
  have hsmall := small m hm N (by positivity) hu
  have hub := boundZ.trans_lt ((mul_le_mul_of_nonneg_right hcount (by positivity :
    (0:ℝ) ≤ 1.2^(4*m))).trans_lt hsmall)
  rw [Function.iterate_succ_apply] at hub
  apply (not_le.mpr hub)
  refine lower m p hm hlo hp (by omega) _ _ ?_
  intro i hi
  let n := p-2*m+i
  have h2 : 2 ≤ n := by unfold n; omega
  have hh := hj n h2 (by unfold N n; omega)
  have hreal : (2:ℝ) ≤ n := by exact_mod_cast h2
  have he : a + i = (n:ℝ)-1/2 := by
    unfold a n
    rw [Nat.cast_add,Nat.cast_sub (by omega)]
    push_cast
    ring
  have eq (x : ℝ) : Z S x = ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℂ)*(x : ℂ)^z/z := by
    rw [Z,Finset.sum_apply]; rfl
  rw [he,fwdDiff,show (n:ℝ)-1/2+1 = n+1/2 by ring,Complex.sub_re,eq,eq]
  change |-_ - vonMangoldt n| ≤ _
  have h1 := corr ((n:ℝ)+1/2) (by linarith)
  have h0 := corr ((n:ℝ)-1/2) (by linarith)
  rw [abs_le] at hh ⊢
  constructor <;> linarith
