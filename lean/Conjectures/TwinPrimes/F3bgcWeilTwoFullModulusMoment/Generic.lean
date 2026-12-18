import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Taylor
import Mathlib.RingTheory.PowerSeries.Derivative

namespace FullMoment.Affine
open Polynomial Finset Filter Dwork
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace HVar
open GermExpansion
variable {f g : S} {a : K}

def ex (a : K) : S := PowerSeries.mk (expCoeff a)

lemma coeff_ex (a : K) (n : ℕ) : PowerSeries.coeff n (ex a) = expCoeff a n :=
  PowerSeries.coeff_mk _ _

lemma ex_ne_zero (a : K) : ex a ≠ 0 := by
  intro h
  have hh := coeff_ex a 0
  simp [h,expCoeff] at hh

lemma deriv_ex (a : K) :
    PowerSeries.derivative (ex a) = PowerSeries.C (-a) * ex a := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,coeff_ex,coeff_ex,expCoeff_succ,
    ← Nat.cast_add_one,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]

lemma zero_ofDigits (L : List ℕ) (h : L.sum = 0) : Nat.ofDigits 3 L = 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.sum_cons] at h
    rw [Nat.ofDigits_cons, show x = 0 by omega,ih (by omega)]

lemma tiny_ofDigits (L : List ℕ) (h : L.sum ≤ 1) :
    Nat.ofDigits 3 L = 0 ∨ ∃ m : ℕ, Nat.ofDigits 3 L = 3^m := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.sum_cons] at h
    rw [Nat.ofDigits_cons]
    rcases ih (by omega) with hh | ⟨m,hm⟩
    · rw [hh,mul_zero,add_zero]
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ⟨0,by rw [pow_zero];omega⟩
    · have hx : x = 0 := by
        by_contra hn
        rw [zero_ofDigits L (by omega)] at hm
        exact (pow_ne_zero m (by decide : (3:ℕ) ≠ 0)) hm.symm
      exact Or.inr ⟨m+1, by rw [hx,hm,pow_succ',zero_add]⟩

lemma ex_square (ha : ‖a‖^2 = (3:ℝ)⁻¹) (n : ℕ) :
    ‖PowerSeries.coeff n (ex a)‖^2 = ((3:ℝ) ^ (Nat.digits 3 n).sum)⁻¹ := by
  have hm : n - 2 * multiplicity 3 n.factorial = (Nat.digits 3 n).sum := by
    have := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) (by decide : Nat.Prime 3)
    have := Nat.digit_sum_le 3 n
    omega
  rw [coeff_ex,← hm,← expCoeff_inv_sq ha,norm_inv,inv_pow,inv_inv]

lemma ex_peak (ha : ‖a‖^2 = (3:ℝ)⁻¹) (m : ℕ) :
    1 / 2 < ‖PowerSeries.coeff (3^m) (ex a)‖ := by
  have h : (Nat.digits 3 (3^m)).sum = 1 := by
    have he := Nat.digits_base_pow_mul (k := m) (by decide : 1 < 3) (by decide : 0 < 1)
    rw [mul_one,Nat.digits_of_lt 3 1 (by decide) (by decide)] at he
    rw [he]
    simp [List.sum_replicate]
  have hh := ex_square ha (3^m)
  rw [h,pow_one] at hh
  nlinarith [norm_nonneg (PowerSeries.coeff (3^m) (ex a))]

lemma ex_small (ha : ‖a‖^2 = (3:ℝ)⁻¹) {n : ℕ}
    (hn : 0 < n) (h : ∀ m : ℕ, n ≠ 3^m) :
    ‖PowerSeries.coeff n (ex a)‖ ≤ 1 / 3 := by
  have hd : 2 ≤ (Nat.digits 3 n).sum := by
    by_contra hl
    have hx := tiny_ofDigits (Nat.digits 3 n) (by omega)
    rw [Nat.ofDigits_digits] at hx
    exact hx.elim (Nat.ne_of_gt hn) (fun ⟨m,hm⟩ => h m hm)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [ex_square ha]
  rw [one_div, inv_pow]
  exact inv_anti₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) hd)

def Leads (f : S) (n : ℕ) := PowerSeries.coeff n f ≠ 0 ∧ ∀ j < n, PowerSeries.coeff j f = 0

lemma leading_exists (hf : f ≠ 0) : ∃ n, Leads f n := by
  have hx : ∃ n, PowerSeries.coeff n f ≠ 0 := by
    by_contra! h
    exact hf (PowerSeries.ext fun n => (h n).trans (map_zero _).symm)
  exact ⟨Nat.find hx,Nat.find_spec hx,fun j hj => not_ne_iff.mp (Nat.find_min hx hj)⟩

def euler (f : S) : S := PowerSeries.X * PowerSeries.derivative f

lemma euler_coeff (f : S) (n : ℕ) :
    PowerSeries.coeff n (euler f) = PowerSeries.coeff n f * (n:K) := by
  cases n with
  | zero => simp [euler]
  | succ n =>
    rw [euler,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,Nat.cast_add_one]

lemma euler_prod {m n : ℕ} (hf : Leads f m) (hg : Leads g n) :
    PowerSeries.coeff (m+n) (euler f * g) =
      PowerSeries.coeff m f * (m:K) * PowerSeries.coeff n g := by
  rw [PowerSeries.coeff_mul,sum_eq_single_of_mem (m,n) (by simp)]
  · rw [euler_coeff]
  · intro p hp hne
    have := mem_antidiagonal.mp hp
    by_cases h : p.1 < m
    · rw [euler_coeff,hf.2 _ h,zero_mul,zero_mul]
    have hn : p.2 < n := by
      by_contra hh
      exact hne (Prod.ext (by simp;omega) (by simp;omega))
    rw [hg.2 _ hn,mul_zero]

lemma leading_eq {m n : ℕ} (hf : Leads f m) (hg : Leads g n)
    (h : PowerSeries.derivative f * g = PowerSeries.derivative g * f) : m = n := by
  have he : euler f * g = euler g * f := by
    rw [euler,euler,mul_assoc,mul_assoc,h]
  have hx := congrArg (PowerSeries.coeff (m+n)) he
  rw [euler_prod hf hg,add_comm m n,euler_prod hg hf] at hx
  have ht : (m:K) = (n:K) := by
    apply mul_right_cancel₀ hg.1
    apply mul_left_cancel₀ hf.1
    rw [← mul_assoc, hx]
    ring
  exact_mod_cast ht

lemma proportional (hf : f ≠ 0) (hg : g ≠ 0)
    (h : PowerSeries.derivative f * g = PowerSeries.derivative g * f) :
    ∃ c : K, g = PowerSeries.C c * f := by
  obtain ⟨n,hn⟩ := leading_exists hf
  obtain ⟨m,hm⟩ := leading_exists hg
  obtain rfl := leading_eq hn hm h
  let c := PowerSeries.coeff n g / PowerSeries.coeff n f
  refine ⟨c,?_⟩
  by_contra he
  obtain ⟨k,hk⟩ := leading_exists (sub_ne_zero.mpr he)
  have hh : PowerSeries.derivative f * (g - PowerSeries.C c * f) =
      PowerSeries.derivative (g - PowerSeries.C c * f) * f := by
    rw [map_sub,Derivation.leibniz,PowerSeries.derivative_C,smul_eq_mul,smul_eq_mul,
      mul_sub,h]
    ring
  obtain rfl := leading_eq hn hk hh
  apply hk.1
  unfold c
  rw [map_sub, PowerSeries.coeff_C_mul,div_mul_cancel₀ _ hn.1,sub_self]

lemma proportional_exp (hf : f ≠ 0) (hg : g ≠ 0)
    (h : PowerSeries.derivative f * g - PowerSeries.derivative g * f +
      PowerSeries.C a * f * g = 0) :
    ∃ c : K, ex a * g = PowerSeries.C c * f := by
  apply proportional hf (mul_ne_zero (ex_ne_zero a) hg)
  rw [Derivation.leibniz,deriv_ex,map_neg,smul_eq_mul,smul_eq_mul]
  linear_combination ex a * h


end HVar
end
end FullMoment.Affine

namespace FullMoment.Affine
open Polynomial Finset Filter Dwork
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace HVar
open GermExpansion
variable {f g : S} {a : K}

lemma hnorm_add {a b : K} {u : ℝ} (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ u) : ‖a+b‖ ≤ u :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

def H : S := 1 + PowerSeries.X

lemma H_unit : IsUnit H := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [H]

lemma H_bound : Bounded H 1 := by
  intro n
  rw [H,map_add]
  apply hnorm_add
  · rw [PowerSeries.coeff_one]
    split <;> simp
  · rw [PowerSeries.coeff_X]
    split <;> simp

lemma H_unit_bound (n : ℕ) : Bounded (((H_unit.pow n).unit⁻¹ : Sˣ) : S) 1 := by
  apply Bounded.inverse
  · exact H_bound.pow n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [H]

def Tail (f : S) (N : ℕ) (u : ℝ) := ∀ n ≥ N, ‖PowerSeries.coeff n f‖ ≤ u

variable {N M : ℕ} {u v : ℝ}

lemma Tail.step (hf : Tail f N u) : Tail (H*f) (N+1) u := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [H,add_mul,one_mul,map_add,PowerSeries.coeff_succ_X_mul]
    exact hnorm_add (hf _ (by omega)) (hf _ (by omega))

lemma Tail.shift (hf : Tail f N u) (m : ℕ) : Tail (H^m*f) (N+m) u := by
  induction m with
  | zero => rwa [pow_zero,one_mul,add_zero]
  | succ m ih =>
    rw [pow_succ',mul_assoc, ← Nat.add_assoc]
    exact ih.step

lemma Tail.neg (hf : Tail f N u) : Tail (-f) N u := by
  intro n hn
  rw [map_neg,norm_neg]
  exact hf _ hn

lemma Tail.add (hf : Tail f N u) (hg : Tail g M u) : Tail (f+g) (N+M) u := by
  intro n hn
  rw [map_add]
  exact hnorm_add (hf _ (by omega)) (hg _ (by omega))

lemma Tail.derivative (hf : Tail f N u) : Tail (PowerSeries.derivative f) N u := by
  intro n hn
  rw [PowerSeries.coeff_derivative,norm_mul,← Nat.cast_add_one]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one K _)).trans (hf _ (by omega))

lemma Tail.nat_mul (hf : Tail f N u) (m : ℕ) : Tail ((m:S)*f) N u := by
  rw [← map_natCast (PowerSeries.C (R := K))]
  intro n hn
  rw [PowerSeries.coeff_C_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one K _)).trans (hf _ hn)

lemma Tail.mul {L : ℝ} (hu : 0 ≤ u) (hf : Tail f N u) (hg : Tail g M u)
    (hfb : Bounded f L) (hgb : Bounded g L) : Tail (f*g) (N+M) (u*L) := by
  have hl := (norm_nonneg _).trans (hfb 0)
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hu hl)
  intro p hp
  rw [norm_mul]
  have := mem_antidiagonal.mp hp
  by_cases h : N ≤ p.1
  · exact mul_le_mul (hf _ h) (hgb _) (norm_nonneg _) hu
  · rw [mul_comm]
    exact mul_le_mul (hg _ (by omega)) (hfb _) (norm_nonneg _) hu

lemma Tail.maximal (hf : Tail f N u) :
    ∃ j : ℕ, j ≤ N ∧ Bounded f (max u ‖PowerSeries.coeff j f‖) := by
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image (range (N+1))
    (fun j => ‖PowerSeries.coeff j f‖) ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),fun n => ?_⟩
  by_cases hle : N ≤ n
  · exact (hf n hle).trans (le_max_left _ _)
  · exact (h n (mem_range.mpr (by omega))).trans (le_max_right _ _)

lemma H_cancel_bound (M : ℕ) (hf : Bounded (H^M*f) u) : Bounded f u := by
  have h := (H_unit_bound M).mul hf
  rw [← mul_assoc,show (((H_unit.pow M).unit⁻¹:Sˣ):S) * H^M = 1 from
    (H_unit.pow M).unit.inv_mul,one_mul] at h
  exact h

def Approx (f : S) : Prop := ∀ u : ℝ, 0 < u → ∃ m n : ℕ, Tail (H^m*f) n u

lemma Approx.bounded (hf : Approx f) : ∃ L : ℝ, 0 < L ∧ Bounded f L := by
  obtain ⟨m,n,h⟩ := hf 1 zero_lt_one
  obtain ⟨j,_,hb⟩ := h.maximal
  exact ⟨_,zero_lt_one.trans_le (le_max_left _ _),H_cancel_bound m hb⟩

lemma Approx.of_tail (hf : Tail f N 0) : Approx f := by
  intro u hu
  exact ⟨0,N,by rw [pow_zero,one_mul]; exact fun n hn => (hf n hn).trans hu.le⟩

lemma Approx.const (a : K) : Approx (PowerSeries.C a) := by
  apply Approx.of_tail (N := 1)
  intro n hn
  rw [PowerSeries.coeff_C,ite_eq_right (show n ≠ 0 by omega),norm_zero]

lemma Approx.h : Approx H := by
  apply Approx.of_tail (N := 2)
  intro n hn
  rw [H,map_add,PowerSeries.coeff_one,PowerSeries.coeff_X,
    ite_eq_right (show n ≠ 0 by omega),ite_eq_right (show n ≠ 1 by omega),add_zero,norm_zero]

lemma Approx.neg (hf : Approx f) : Approx (-f) := by
  intro u hu
  obtain ⟨m,n,h⟩ := hf u hu
  exact ⟨m,n,by rw [mul_neg];exact h.neg⟩

lemma common (hf : Approx f) (hg : Approx g) (hu : 0 < u) :
    ∃ m n : ℕ, Tail (H^m*f) n u ∧ Tail (H^m*g) n u := by
  obtain ⟨a,b,h1⟩ := hf u hu
  obtain ⟨s,t,h2⟩ := hg u hu
  have h := h1.shift s
  have h' := h2.shift a
  rw [← mul_assoc,← pow_add,add_comm s a] at h
  rw [← mul_assoc,← pow_add] at h'
  exact ⟨a+s,b+s+t+a,fun n hn => h n (by omega),fun n hn => h' n (by omega)⟩

lemma Approx.add (hf : Approx f) (hg : Approx g) : Approx (f+g) := by
  intro u hu
  obtain ⟨m,n,h1,h2⟩ := common hf hg hu
  exact ⟨m,n+n,by rw [mul_add];exact h1.add h2⟩

lemma Approx.mul (hf : Approx f) (hg : Approx g) : Approx (f*g) := by
  intro u hu
  obtain ⟨A,hA,hf'⟩ := hf.bounded
  obtain ⟨B,hB,hg'⟩ := hg.bounded
  let L := max A B
  have hL : 0 < L := hA.trans_le (le_max_left _ _)
  have hu' : 0 < u/L := div_pos hu hL
  obtain ⟨m,n,h1,h2⟩ := common hf hg hu'
  have h := Tail.mul (L := L) hu'.le h1 h2
    ((H_bound.pow m).mul (fun i => (hf' i).trans (le_max_left _ _)))
    ((H_bound.pow m).mul (fun i => (hg' i).trans (le_max_right _ _)))
  rw [div_mul_cancel₀ _ hL.ne'] at h
  exact ⟨m+m,n+n,by rw [pow_add,mul_mul_mul_comm];exact h⟩

lemma H_der : PowerSeries.derivative H = 1 := by simp [H]

lemma H_pow_der (m : ℕ) :
    H * PowerSeries.derivative (H^m) = (m:S) * H^m := by
  rw [Derivation.leibniz_pow,H_der,smul_eq_mul,mul_one,nsmul_eq_mul]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel,pow_succ']
    ring

lemma Approx.derivative (hf : Approx f) : Approx (PowerSeries.derivative f) := by
  intro u hu
  obtain ⟨m,n,h⟩ := hf u hu
  have he : H^(m+1) * PowerSeries.derivative f =
      H * PowerSeries.derivative (H^m * f) + -((m:S)*(H^m*f)) := by
    rw [pow_succ',Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      mul_add,← mul_assoc (m:S),← H_pow_der]
    ring
  exact ⟨m+1,n+1+n,by rw [he]; exact h.derivative.step.add (h.nat_mul m).neg⟩

def R : Subring S where
  carrier := {f | Approx f}; add_mem' := Approx.add
  zero_mem' := by simpa using Approx.const 0
  one_mem' := by simpa using Approx.const 1
  neg_mem' := Approx.neg
  mul_mem' := Approx.mul


end HVar
end
end FullMoment.Affine

namespace FullMoment.Affine
open Polynomial Finset Filter Dwork
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace HVar
open GermExpansion
variable {f g : S} {a : K}

lemma near_peak {N k j t : ℕ} (hk : k ≤ N) (hj : j ≤ N)
    (ht : t + k = 3^(N+1) + j) (hne : k ≠ j) :
    0 < t ∧ ∀ m : ℕ, t ≠ 3^m := by
  have h : N < 3^N :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) N)
  rw [pow_succ] at ht
  refine ⟨by omega,fun m hm => ?_⟩
  rcases lt_trichotomy m (N+1) with hl | he | hg
  · have := Nat.pow_le_pow_right (by decide : 0 < 3) (show m ≤ N by omega)
    omega
  · rw [he,pow_succ] at hm
    omega
  · have hb := Nat.pow_le_pow_right (by decide : 0 < 3) (show N+1+1 ≤ m by omega)
    rw [pow_succ,pow_succ] at hb
    omega

lemma peak_obstruction {N j : ℕ} {u : ℝ} (ha : ‖a‖^2 = (3:ℝ)⁻¹) (hj : j ≤ N)
    (hu : 0 < u) (hju : 3*u ≤ ‖PowerSeries.coeff j g‖)
    (hb : Bounded g ‖PowerSeries.coeff j g‖)
    (ht : Tail g N u) (he : Tail (ex a * g) N u) : False := by
  let L := ‖PowerSeries.coeff j g‖
  have hL : 0 < L := by unfold L; linarith
  let n := 3^(N+1)+j
  let m := 3^(N+1)
  let b : ℕ × ℕ := (m,j)
  let s := Finset.HasAntidiagonal.antidiagonal n
  let F (p : ℕ × ℕ) := PowerSeries.coeff p.1 (ex a) * PowerSeries.coeff p.2 g
  have hs : b ∈ s := mem_antidiagonal.mpr rfl
  have ht' : u ≤ L / 3 := by unfold L;linarith
  have hoff : ‖∑ p ∈ s.erase b, F p‖ ≤ L / 3 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro p hp
    obtain ⟨hp,hps⟩ := Finset.mem_erase.mp hp
    have hpt : p.1+p.2 = 3^(N+1)+j := mem_antidiagonal.mp hps
    unfold F
    rw [norm_mul]
    by_cases hl : N ≤ p.2
    · rw [coeff_ex]
      exact (mul_le_of_le_one_left (norm_nonneg _) (expCoeff_norm_le ha _)).trans
        ((ht _ hl).trans ht')
    have hne : p.2 ≠ j := by
      intro heq
      exact hp (Prod.ext (by change p.1 = 3^(N+1);omega) heq)
    obtain ⟨hpos,hno⟩ := near_peak (by omega) hj hpt hne
    exact (mul_le_mul (ex_small ha hpos hno) (hb _) (norm_nonneg _) (by norm_num)).trans
      (show (1/3)*L ≤ L/3 by linarith)
  have hn : N ≤ n := by
    have h := (Nat.lt_two_pow_self (n := N+1)).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
    unfold n
    omega
  have hall : ‖∑ p ∈ s, F p‖ ≤ L / 3 := by
    have hx := (he _ hn).trans ht'
    rwa [PowerSeries.coeff_mul] at hx
  have hf : ‖F b‖ ≤ L / 3 := by
    rw [← sum_erase_add s F hs] at hall
    have hh := hnorm_add hall (show ‖-(∑ p ∈ s.erase b, F p)‖ ≤ L / 3 by
      rw [norm_neg];exact hoff)
    rwa [add_comm _ (F b),add_assoc,add_neg_cancel,add_zero] at hh
  change ‖PowerSeries.coeff (3^(N+1)) (ex a) * PowerSeries.coeff j g‖ ≤ L / 3 at hf
  rw [norm_mul] at hf
  exact (not_lt.mpr hf) ((show L/3 < (1/2)*L by linarith).trans
    (mul_lt_mul_of_pos_right (ex_peak ha (N+1)) hL))

theorem not_approx_exp (ha : ‖a‖^2 = (3:ℝ)⁻¹) (hg : Approx g) (hg0 : g ≠ 0) :
    ¬ Approx (ex a * g) := by
  intro he
  obtain ⟨i,hi,_⟩ := leading_exists hg0
  let u := ‖PowerSeries.coeff i g‖ / 4
  have hu : 0 < u := div_pos (norm_pos_iff.mpr hi) (by norm_num)
  obtain ⟨m,n,h,h'⟩ := common hg he hu
  obtain ⟨j,hj,hb⟩ := h.maximal
  have hj' : 3*u ≤ ‖PowerSeries.coeff j (H^m*g)‖ := by
    have hn := H_cancel_bound m hb i
    rcases le_max_iff.mp hn with h1 | h2 <;> unfold u at * <;> linarith
  rw [max_eq_right (show u ≤ ‖PowerSeries.coeff j (H^m*g)‖ by linarith)] at hb
  rw [mul_left_comm] at h'
  exact peak_obstruction ha hj hu hj' hb h h'

theorem no_wronskian (ha : ‖a‖^2 = (3:ℝ)⁻¹) (hf : Approx f) (hg : Approx g)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    PowerSeries.derivative f * g - PowerSeries.derivative g * f +
      PowerSeries.C a * f * g ≠ 0 := by
  intro h
  obtain ⟨c,he⟩ := proportional_exp hf0 hg0 h
  exact not_approx_exp ha hg hg0 (he.symm ▸ (Approx.const c).mul hf)


end HVar
end
end FullMoment.Affine

namespace FullMoment.Affine
open Polynomial Finset Filter Dwork
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace HVar
open GermExpansion
variable {f g : S} {a : K}

variable {I J : Type} [Fintype I] {π : K} {c : J → K} {B : I → I → S}
    {v : J → I → S} {w : J → S} {s : Finset J}

def Twist (B : I → I → S) (a : K) (v : I → S) : Prop :=
  ∀ i, H * PowerSeries.derivative (v i) + (∑ l, B i l * v l) + PowerSeries.C a * H * v i = 0

def rel (s : Finset J) (w : J → S) (v : J → I → S) : Prop :=
  ∀ i, ∑ j ∈ s, w j * v j i = 0

def hChange (a : K) (f : S) : S := H * PowerSeries.derivative f - PowerSeries.C a * H * f

lemma Approx.hChange (a : K) (hf : Approx f) : Approx (hChange a f) := by
  rw [HVar.hChange,sub_eq_add_neg]
  exact (Approx.h.mul hf.derivative).add (((Approx.const a).mul Approx.h).mul hf).neg

lemma twist_rule (v : I → S) (hv : Twist B a v) (w : S) (i : I) :
    hChange a w * v i = H * PowerSeries.derivative (w * v i) +
      ∑ l, B i l * (w * v l) := by
  rw [hChange,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  have he : ∑ l, B i l * (w*v l) = w * ∑ l, B i l * v l := by
    rw [mul_sum]
    exact sum_congr rfl (fun l _ => by ring)
  rw [he]
  linear_combination -w * hv i

lemma rel.twist (h : rel s w v) (hv : ∀ j, Twist B (π*c j) (v j)) :
    rel s (fun j => hChange (π*c j) (w j)) v := by
  intro i
  simp only [twist_rule _ (hv _) _ i]
  rw [sum_add_distrib, ← mul_sum, ← map_sum, h i,map_zero,mul_zero,zero_add,sum_comm]
  exact sum_eq_zero (fun l _ => by rw [← mul_sum,h l,mul_zero])

def eliminate (π : K) (c : J → K) (w : J → S) (j k : J) : S :=
  hChange (π*c k) (w k) * w j - hChange (π*c j) (w j) * w k

lemma rel.cut (h : rel s w v) (hv : ∀ j, Twist B (π*c j) (v j)) (j : J) :
    rel s (eliminate π c w j) v := by
  intro i
  change ∑ k ∈ s, eliminate π c w j k * v k i = 0
  simp only [HVar.eliminate,sub_mul,sum_sub_distrib,mul_assoc]
  have h1 : ∑ k ∈ s, hChange (π*c k) (w k) * (w j * v k i) =
      w j * ∑ k ∈ s, hChange (π*c k) (w k) * v k i := by
    rw [mul_sum]
    exact sum_congr rfl (fun k _ => by ring)
  rw [h1,h.twist hv i,← mul_sum,h i,mul_zero,mul_zero,sub_zero]

lemma Approx.eliminate (π : K) (c : J → K) (hw : ∀ j, Approx (w j)) (j k : J) :
    Approx (eliminate π c w j k) := by
  rw [HVar.eliminate,sub_eq_add_neg]
  exact (((hw k).hChange (π*c k)).mul (hw j)).add (((hw j).hChange (π*c j)).mul (hw k)).neg

lemma eliminate_zero (π : K) (c : J → K) (w : J → S) (j : J) :
    eliminate π c w j j = 0 := sub_self _

lemma eliminate_nonzero (hπ : ‖π‖^2 = (3:ℝ)⁻¹) (hc : ∀ i j, i ≠ j → ‖c i-c j‖ = 1)
    (hw : ∀ j, Approx (w j)) {j k : J} (hjk : j ≠ k) (hj : w j ≠ 0) (hk : w k ≠ 0) :
    eliminate π c w j k ≠ 0 := by
  have ha : ‖π * (c j - c k)‖^2 = (3:ℝ)⁻¹ := by rw [norm_mul,hc j k hjk,mul_one,hπ]
  have h := no_wronskian ha (hw k) (hw j) hk hj
  have h' := mul_ne_zero H_unit.ne_zero h
  refine ne_of_eq_of_ne ?_ h'
  rw [eliminate,hChange,hChange,mul_sub π,map_sub,map_mul,map_mul]
  ring

omit [Fintype I] in
lemma rel.drop {j : J} (hj : j ∉ s) (h : rel (insert j s) w v) (hw : w j = 0) :
    rel s w v := by
  intro i
  have hi := h i
  rwa [sum_insert hj,hw,zero_mul,zero_add] at hi

lemma rel.trivial (hπ : ‖π‖^2 = (3:ℝ)⁻¹) (hc : ∀ i j, i ≠ j → ‖c i-c j‖ = 1)
    (hv : ∀ j, Twist B (π*c j) (v j)) (hn : ∀ j, v j ≠ 0)
    (s : Finset J) (w : J → S) (hw : ∀ j, Approx (w j)) (h : rel s w v) :
    ∀ j ∈ s, w j = 0 := by
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert j s hj ih =>
    have hz : w j = 0 := by
      by_contra hne
      have hh := ih (eliminate π c w j) (Approx.eliminate π c hw j)
        ((h.cut hv j).drop hj (eliminate_zero _ _ _ _))
      have hz (k : J) (hk : k ∈ s) : w k = 0 := by
        by_contra hn'
        exact eliminate_nonzero hπ hc hw (show j ≠ k from fun e => hj (e ▸ hk)) hne hn' (hh k hk)
      apply hn j
      funext i
      have hi := h i
      rw [sum_insert hj, sum_eq_zero (fun k hk => by rw [hz k hk,zero_mul]),add_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left hne
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact hz
    · exact ih w hw (h.drop hj hz) k hk

theorem generic_twist [Fintype J] (hπ : ‖π‖^2 = (3:ℝ)⁻¹) (c : J → K)
    (hc : ∀ i j, i ≠ j → ‖c i-c j‖ = 1) (hcard : Fintype.card I < Fintype.card J)
    (B : I → I → S) :
    ∃ j : J, ∀ v : I → S, (∀ i, Approx (v i)) →
      (∀ i, H * PowerSeries.derivative (v i) + (∑ l, B i l * v l) +
        PowerSeries.C (π * c j) * H * v i = 0) → v = 0 := by
  by_contra! he
  choose v hv ht hn using he
  let V (j : J) (i : I) : ↥R := ⟨v j i,hv j i⟩
  have hl : LinearIndependent (↥R) V := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have hrel : rel univ (fun j => (w j : S)) v := by
      intro i
      have hi := congrArg R.subtype (congrFun hw i)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,Pi.zero_apply,map_zero] at hi
      exact hi
    exact fun j => Subtype.ext (rel.trivial hπ hc (B := B) ht hn _ _ (fun j => (w j).property)
      hrel j (mem_univ _))
  have hh := hl.fintype_card_le_finrank
  rw [Module.finrank_pi] at hh
  exact (not_le.mpr hcard) hh

open TgfqtLongProof TgfqtLongProof.EvalSum

theorem generic_lift (hπ : ‖π‖^2 = (3:ℝ)⁻¹) (B : I → I → S) :
    ∃ (d : ℕ) (c : FF 3 d 1), 0 < d ∧ ∀ v : I → S, (∀ i, Approx (v i)) →
      (∀ i, H * PowerSeries.derivative (v i) + (∑ l, B i l * v l) +
        PowerSeries.C (π * lift 3 d 1 c) * H * v i = 0) → v = 0 := by
  let d := Fintype.card I + 1
  have hd : 0 < d := Nat.succ_pos _
  have hcard : Fintype.card I < Fintype.card (FF 3 d 1) := by
    rw [card_fqSubfield 3 d 1 hd (by decide),mul_one]
    exact lt_trans (Nat.lt_succ_self _) ((Nat.lt_two_pow_self (n := d)).trans_le
      (Nat.pow_le_pow_left (by decide) _))
  have hsep : ∀ i j : FF 3 d 1, i ≠ j → ‖lift 3 d 1 i - lift 3 d 1 j‖ = 1 :=
    fun _ _ h => FullMoment.Kummer.teich_sep (fun he => h (Subtype.ext he))
  obtain ⟨c,hc⟩ := generic_twist hπ _ hsep hcard B
  exact ⟨d,c,hd,hc⟩


end HVar
end
end FullMoment.Affine

namespace FullMoment.Affine.HVar
open Polynomial Finset Filter Dwork GermExpansion Topology
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

variable {v w : ℤ → K}

def oneCenter : Center (X : Polynomial K) := ⟨1,by simp,by simp⟩

lemma monoX : Mono (X : Polynomial K) :=
  ⟨by simp,monic_X,FullMoment.Kummer.Bound.var⟩

lemma centerX : expandAt oneCenter X = (1 + PowerSeries.X : S) := by
  rw [expandAt,taylor_X]
  simp [oneCenter,add_comm]

def laurent (v : ℤ → K) : S := ∑' z : ℤ, v z • zterm oneCenter z

lemma laurent_sum (hv : Tendsto v cofinite (𝓝 0)) :
    HasSum (fun z : ℤ => v z • zterm oneCenter z) (laurent v) := by
  refine Summable.hasSum ?_
  apply (PowerSeries.WithPiTopology.summable_iff_summable_coeff K).mpr
  intro n
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp hv)
  simp only [PowerSeries.coeff_smul,smul_eq_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (zterm_norm oneCenter monoX z n)

lemma laurent_add (hv : Tendsto v cofinite (𝓝 0)) (hw : Tendsto w cofinite (𝓝 0)) :
    laurent (v+w) = laurent v + laurent w := by
  refine HasSum.tsum_eq ?_
  simp only [Pi.add_apply,add_smul]
  exact (laurent_sum hv).add (laurent_sum hw)

lemma laurent_smul (a : K) (v : ℤ → K) : laurent (a • v) = a • laurent v := by
  simp only [laurent,Pi.smul_apply,smul_eq_mul,mul_smul]
  rw [tsum_const_smul'']

lemma laurent_zero : laurent 0 = 0 := by simp [laurent]

lemma laurent_slide (hv : Tendsto v cofinite (𝓝 0)) (k : ℤ) :
    laurent (fun z => v (z-k)) = zterm oneCenter k * laurent v := by
  refine HasSum.tsum_eq ?_
  rw [← (Equiv.addRight k).hasSum_iff]
  simpa only [Equiv.coe_addRight,Function.comp_def,add_sub_cancel_right,zterm_add,mul_smul_comm,
    smul_mul_assoc,mul_comm (zterm oneCenter k)] using
      (laurent_sum hv).mul_left (zterm oneCenter k)

lemma laurent_shift (hv : Tendsto v cofinite (𝓝 0)) :
    laurent (fun z => v (z-1)) = (1+PowerSeries.X) * laurent v := by
  rw [laurent_slide hv,zterm_one,centerX]

lemma laurent_euler (hv : Tendsto v cofinite (𝓝 0)) :
    laurent (fun z => (z:K)*v z) = (1+PowerSeries.X) * PowerSeries.derivative (laurent v) := by
  have h : HasSum (fun z : ℤ => PowerSeries.derivative (v z • zterm oneCenter z))
      (PowerSeries.derivative (laurent v)) := by
    apply (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff K).mpr
    intro n
    simpa only [PowerSeries.coeff_derivative] using
      ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff K).mp
        (laurent_sum hv) (n+1)).mul_right ((n:K)+1)
  refine HasSum.tsum_eq ?_
  rw [← centerX]
  refine (h.mul_left (expandAt oneCenter X)).congr_fun (fun z => ?_)
  have h1 : expandAt oneCenter (derivative X) = 1 := by simp [expandAt]
  rw [Derivation.map_smul,zterm_deriv,h1,mul_one,smul_smul,mul_comm (v z),
    mul_smul_comm,← zterm_succ,sub_add_cancel]


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Polynomial Finset Filter Dwork GermExpansion Topology
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

variable {v w : ℤ → K}

variable {u : ℝ}

lemma finite_large (hv : Tendsto v cofinite (𝓝 0)) (hu : 0 < u) :
    ∃ s : Finset ℤ, ∀ z, z ∈ s ↔ u < ‖v z‖ := by
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mp hv).eventually (gt_mem_nhds hu)
  have hf : Set.Finite {z | u < ‖v z‖} :=
    (eventually_cofinite.mp ht).subset (fun z hz => not_lt_of_ge (le_of_lt hz))
  exact ⟨hf.toFinset,fun z => hf.mem_toFinset⟩

lemma h_coeff_hi (m n : ℕ) (h : m ≤ n) :
    PowerSeries.coeff n (H^m) = if m=n then 1 else 0 := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero,PowerSeries.coeff_one]
    simp [eq_comm]
  | succ m ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ',show H = 1 + PowerSeries.X from rfl,add_mul,one_mul,map_add,
      PowerSeries.coeff_succ_X_mul]
    rw [show (1 + PowerSeries.X : S) = H from rfl,ih n.succ (by omega),ih n (by omega)]
    simp [show m ≠ n+1 by omega]

lemma shifted_coeff (hv : Tendsto v cofinite (𝓝 0)) (m n : ℕ) :
    HasSum (fun z : ℤ => v z * PowerSeries.coeff n (zterm oneCenter (m+z)))
      (PowerSeries.coeff n (H^m * laurent v)) := by
  have ht := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff K).mp
    ((laurent_sum hv).mul_left (H^m)) n
  refine ht.congr_fun (fun z => ?_)
  rw [zterm_add,zterm_nat,centerX,mul_smul_comm,PowerSeries.coeff_smul,smul_eq_mul]
  rfl

lemma laurent_approx (hv : Tendsto v cofinite (𝓝 0)) : Approx (laurent v) := by
  intro u hu
  obtain ⟨s,hs⟩ := finite_large hv hu
  let m := ∑ z ∈ s, z.natAbs
  refine ⟨m,2*m+1,?_⟩
  intro n hn
  rw [← (shifted_coeff hv m n).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hu.le fun z => ?_
  by_cases hz : z ∈ s
  · have hm : z.natAbs ≤ m := single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hz
    let k := ((m:ℤ)+z).toNat
    have hk : (m:ℤ)+z = (k:ℤ) := by unfold k; omega
    have hk' : k < n := by omega
    rw [hk,zterm_nat,centerX,show (1 + PowerSeries.X : S) = H from rfl,
      h_coeff_hi k n hk'.le,ite_eq_right hk'.ne,mul_zero,norm_zero]
    exact hu.le
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (zterm_norm oneCenter monoX _ n)).trans
      (not_lt.mp (mt (hs z).mpr hz))

lemma laurent_inj (hv : Tendsto v cofinite (𝓝 0)) (he : laurent v = 0) : v = 0 := by
  funext z
  change v z = 0
  by_contra hz
  let u := ‖v z‖/2
  have ht := norm_pos_iff.mpr hz
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨s,hs⟩ := finite_large hv hu
  have hn : s.Nonempty := ⟨z,(hs z).mpr (half_lt_self ht)⟩
  let j := s.max' hn
  have hj : j ∈ s := max'_mem s hn
  let m := ∑ i ∈ s, i.natAbs
  have hm (i) (hi : i ∈ s) : i.natAbs ≤ m :=
    single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hi
  let n := ((m:ℤ)+j).toNat
  have hk : (m:ℤ)+j = (n:ℤ) := by have := hm _ hj; unfold n; omega
  have hsub := (shifted_coeff hv m n).sub (hasSum_ite_eq j (v j))
  rw [he,mul_zero,map_zero,zero_sub] at hsub
  apply ((hs j).mp hj).not_ge
  rw [← norm_neg,← hsub.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hu.le fun i => ?_
  by_cases hi : i = j
  · subst i
    simp [hk,zterm_nat,centerX,show (1 + PowerSeries.X : S) = H from rfl,
      h_coeff_hi n n le_rfl,hu.le]
  rw [ite_eq_right hi,sub_zero]
  by_cases his : i ∈ s
  · have hi' : i < j := lt_of_le_of_ne (le_max' s i his) hi
    have him := hm i his
    let k := ((m:ℤ)+i).toNat
    have hi₁ : (m:ℤ)+i = (k:ℤ) := by unfold k; omega
    have hi₂ : k < n := by omega
    rw [hi₁,zterm_nat,centerX,show (1 + PowerSeries.X : S) = H from rfl,
      h_coeff_hi k n hi₂.le,ite_eq_right hi₂.ne,mul_zero,norm_zero]
    exact hu.le
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (zterm_norm oneCenter monoX _ n)).trans
      (not_lt.mp (mt (hs i).mpr his))


end
end FullMoment.Affine.HVar
