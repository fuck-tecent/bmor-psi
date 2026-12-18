import Mathlib

open MeasureTheory
noncomputable section
namespace Pair104

def E (u : ℝ) := Complex.exp (Complex.I * (u:ℂ))
def J (T s : ℝ) := (∫ t in T..(2*T), E (t*s))/(T:ℂ)
def phase (j : ℕ) := if Even j then Real.pi/4 else 3*Real.pi/4
def packet (j : ℕ) (s : ℝ) :=
  E (phase j) * (∫ t in (2:ℝ)^j..(2*(2:ℝ)^j), E (t*s))/(↑((2:ℝ)^j):ℂ)

lemma packet_eq (j : ℕ) (s : ℝ) : packet j s = E (phase j) * J (2^j) s := by
  rw [packet,J,mul_div_assoc]

lemma unit (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

lemma jzero (T : ℝ) (ht : 0 < T) : J T 0 = 1 := by
  unfold J
  simp only [mul_zero,E, Complex.ofReal_zero, Complex.exp_zero,
    intervalIntegral.integral_const, Complex.real_smul,mul_one]
  rw [show 2*T-T=T by ring,div_self (Complex.ofReal_ne_zero.mpr ht.ne')]

lemma bounds (T s : ℝ) (ht : 0 < T) :
    ‖J T s‖ ≤ 1 ∧ ‖J T s - 1‖ ≤ 2*(T*|s|) ∧ (T*|s|)*‖J T s‖ ≤ 2 := by
  have hyp : |2*T-T|=T := by rw [show 2*T-T=T by ring, abs_of_pos ht]
  refine ⟨?_,?_,?_⟩
  · rw [J,norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_iff₀ ht]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t : ℝ => E (t*s)) (a:=T) (b:=2*T) (C:=1)
      (fun _ _ => (unit _).le)
    simpa only [hyp] using h
  · have hc : Continuous (fun t : ℝ => E (t*s)) := by unfold E; fun_prop
    have eq : J T s - 1 = (∫ t in T..2*T, E (t*s) - 1)/(T:ℂ) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
        intervalIntegrable_const,intervalIntegral.integral_const,Complex.real_smul,
        show 2*T-T=T by ring,mul_one,sub_div,div_self (Complex.ofReal_ne_zero.mpr ht.ne')]
      rfl
    rw [eq,norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_iff₀ ht]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=2*(T*|s|)) ?_).trans_eq ?_
    all_goals try rw [hyp]
    intro t hmem
    rw [Set.uIoc_of_le (show T ≤ 2*T by linarith)] at hmem
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (ht.trans hmem.1)]
    exact (mul_le_mul_of_nonneg_right hmem.2 (abs_nonneg s)).trans_eq (by ring)
  · by_cases hs : s = 0
    · simp [hs]
    have hn : Complex.I * (s:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr hs)
    have hb : ‖∫ t in T..2*T, E (t*s)‖ ≤ 2/|s| := by
      unfold E
      simp_rw [mul_comm _ s,Complex.ofReal_mul,← mul_assoc]
      rw [integral_exp_mul_complex hn,norm_div,norm_mul,Complex.norm_I,
        Complex.norm_real,Real.norm_eq_abs,one_mul]
      apply div_le_div_of_nonneg_right _ (abs_nonneg s)
      refine (norm_sub_le _ _).trans ?_
      simp only [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
      norm_num
    rw [J,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    calc
      _ ≤ (T*|s|)*(2/|s|/T) := by gcongr
      _ = 2 := by have := abs_pos.mpr hs; field_simp

lemma rotate (j : ℕ) : E (phase (j+1))^2 = -(E (phase j)^2) := by
  have hi : E (3*Real.pi/4)^2 = -(E (Real.pi/4)^2) := by
    unfold E
    rw [pow_two,pow_two,← Complex.exp_add,← Complex.exp_add,← neg_one_mul,
      ← Complex.exp_pi_mul_I,← Complex.exp_add]
    congr 1
    push_cast
    ring
  by_cases hh : Even j
  · simpa only [phase,Nat.even_add_one,hh,not_true_eq_false,ite_false,ite_true] using hi
  · simp [phase,Nat.even_add_one,hh,hi]

def pot (a : ℝ) := a/(1+a)

lemma increment (a : ℝ) (ha : 0 ≤ a) : pot (2*a) - pot a = a/((1+a)*(1+2*a)) := by
  unfold pot
  field_simp
  ring

lemma adjacent (j : ℕ) (s : ℝ) :
    ‖packet j s ^ 2 + packet (j+1) s ^ 2‖ ≤
      36 * (pot (2^(j+1)*|s|) - pot (2^j * |s|)) := by
  let t := (2:ℝ)^j
  let a := t * |s|
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  let z := J t s
  let w := J (2*t) s
  obtain ⟨hz, huz, htz⟩ := bounds t s ht
  obtain ⟨hw, huw, htw⟩ := bounds (2*t) s (by positivity)
  rw [mul_assoc 2 t |s|] at huw htw
  have hadd : ‖z+w‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    change ‖J t s‖ + ‖J (2*t) s‖ ≤ _
    linarith
  have hsub : ‖z-w‖ ≤ ‖z‖+‖w‖ := norm_sub_le z w
  have hsub' : ‖z-w‖ ≤ 6*a := by
    rw [← sub_sub_sub_cancel_right z w 1]
    refine (norm_sub_le _ _).trans ?_
    unfold z w a
    linarith
  let x := ‖z^2-w^2‖
  have xup : x ≤ 2*‖z-w‖ := by
    rw [show x=‖(z+w)*(z-w)‖ by rw [← sq_sub_sq]]
    rw [norm_mul]
    gcongr
  have x1 : x ≤ 12*a := by linarith
  have x2 : x ≤ 4 := by
    change ‖z‖ ≤ 1 at hz
    change ‖w‖ ≤ 1 at hw
    linarith
  have x3 : a*x ≤ 6 := by
    change a*‖z‖ ≤ 2 at htz
    change 2*a*‖w‖ ≤ 2 at htw
    nlinarith [mul_le_mul_of_nonneg_left xup ha, mul_le_mul_of_nonneg_left hsub ha]
  rw [packet_eq,packet_eq,mul_pow,mul_pow (E (phase (j+1))),rotate, neg_mul,
    ← sub_eq_add_neg,← mul_sub,norm_mul,norm_pow,unit,one_pow,one_mul,pow_succ' (2:ℝ) j,mul_assoc 2 ((2:ℝ)^j)]
  change x ≤ 36 * (pot (2*a) - pot a)
  rw [increment a ha, ← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left x3 ha, mul_le_mul_of_nonneg_left x2 ha]

lemma partial_bound (s : ℝ) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, packet j s ^ 2‖ ≤ 1+36*pot (2^n*|s|) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty,norm_zero,pot]
    positivity
  | one =>
    rw [Finset.sum_range_one,packet_eq,norm_pow,norm_mul,unit,one_mul]
    have h : ‖J (2^0) s‖^2 ≤ 1^2 := by
      gcongr
      exact (bounds _ s (by positivity)).1
    rw [one_pow] at h
    apply h.trans
    exact le_add_of_nonneg_right (by unfold pot; positivity)
  | more n ih _ =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,add_assoc]
    refine (norm_add_le _ _).trans ?_
    have h := adjacent n s
    have hstep : 0 ≤ pot (2^(n+2)*|s|) - pot (2^(n+1)*|s|) := by
      rw [pow_succ' 2 (n+1),mul_assoc,increment _ (by positivity)]
      positivity
    linarith

end Pair104
end
open Pair104

theorem Conjectures.TriangleLogSaving.Am104 : open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let B := fun (j : ℕ) (s : ℝ) =>
 let T := (2:ℝ)^j
 let θ := if Even j then Real.pi/4 else 3*Real.pi/4
 e θ * (∫ t in T..(2*T), e (t*s))/(T:ℂ)
∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
 (∑ j ∈ Finset.range n, ‖B j 0‖^2) = n ∧
 ∀ s : ℝ, ‖∑ j ∈ Finset.range n, B j s ^ 2‖ ≤ C := by
  intro e B
  refine ⟨37, by norm_num, fun n => ⟨?_,?_⟩⟩
  · change (∑ j ∈ Finset.range n, ‖packet j 0‖^2) = (n:ℝ)
    have h : ∀ j, ‖packet j 0‖^2 = 1 := by
      intro j
      rw [packet_eq,jzero _ (by positivity),mul_one,unit,one_pow]
    simp [h]
  · intro s
    change ‖∑ j ∈ Finset.range n, packet j s ^ 2‖ ≤ 37
    have h : pot (2^n*|s|) ≤ 1 := by
      rw [pot,div_le_iff₀ (by positivity),one_mul]
      linarith
    linarith [partial_bound s n]
