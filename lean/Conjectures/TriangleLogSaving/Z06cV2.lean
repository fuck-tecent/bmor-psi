import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

namespace Resonance06
open Finset
noncomputable section

def cost (p q u : ℝ) := min 1 (min (Real.sqrt (u/p)) (q/u))
def pot (p u : ℝ) := 1/(1+Real.sqrt (u/p))

theorem jump {x y b : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hy' : 5*y ≤ 4*x)
    (hb : 0 ≤ b) (hb' : b ≤ x) (hb'' : b*x^2 ≤ 16384) :
    b ≤ 327680 * (1/(1+y) - 1/(1+x)) := by
  have hp : 0 < (1+y)*(1+x) := by positivity
  have he : 1/(1+y) - 1/(1+x) = (x-y)/((1+y)*(1+x)) := by field_simp; ring
  rw [he,←mul_div_assoc,le_div_iff₀ hp]
  have hxy : y ≤ x := by linarith
  have hlim : b*((1+y)*(1+x)) ≤ 65536*x := by
    rcases le_total x 1 with h|h
    · have h1 : (1+y)*(1+x) ≤ 4 := by
        calc
          _ ≤ (2:ℝ)*2 := by gcongr <;> linarith
          _ = _ := by norm_num
      linarith [mul_le_mul_of_nonneg_left h1 hb]
    · have h1 : (1+y)*(1+x) ≤ 4*x^2 := by
        calc
          _ ≤ 2*x*(2*x) := by gcongr <;> linarith
          _ = _ := by ring
      linarith [mul_le_mul_of_nonneg_left h1 hb]
  linarith

theorem step {p q u : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 16384*p) (hu : 0 < u) :
    cost p q u ≤ 327680 * (pot p (u/2)-pot p u) := by
  have h0 := hp.trans_le hpq
  have hxy : 5*Real.sqrt (u/2/p) ≤ 4*Real.sqrt (u/p) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    rw [div_right_comm u]
    linarith [div_pos hu hp]
  apply jump (by positivity) (by positivity) hxy (by positivity)
    ((min_le_right _ _).trans (min_le_left _ _))
  have h1 : cost p q u ≤ q/u := (min_le_right _ _).trans (min_le_right _ _)
  rw [Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ u/p)).trans ?_
  rw [show q/u*(u/p)=q/p by field_simp]
  exact (div_le_iff₀ hp).mpr hq

theorem layer {p q Y : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 16384*p)
    (hy : 0 < Y) (I : ℕ) :
    (∑ i ∈ range I, cost p q (Y/2^i)) ≤ 327680 := by
  let F := fun i : ℕ => pot p (Y/2^i)
  calc
    _ ≤ ∑ i ∈ range I, 327680 * (F (i+1)-F i) := by
      refine sum_le_sum fun i _ => ?_
      unfold F
      rw [pow_succ,div_mul_eq_div_div]
      exact step hp hpq hq (by positivity)
    _ = 327680 * (F I-F 0) := by rw [←mul_sum,sum_range_sub]
    _ ≤ _ := by
      have a : 0 ≤ F 0 := by unfold F pot;positivity
      have b : F I ≤ 1 := by
        unfold F pot
        exact div_le_one_of_le₀ (by linarith [Real.sqrt_nonneg (Y/2^I/p)]) (by positivity)
      linarith
end
end Resonance06

namespace Resonance06
open Finset
noncomputable section

def base (X : ℝ) (m : ℕ) :=
  2*Real.pi*Real.exp (-(1/2:ℝ)-(3/10:ℝ)/(m:ℝ))*X^(1/(m:ℝ))/4
def high (X : ℝ) (m : ℕ) :=
  2*(512*Real.pi*Real.exp ((Real.log 2+3/10)/(m:ℝ))*(2*X)^(1/(m:ℝ)))

theorem bounds {X : ℝ} {m : ℕ} (hx : 1 ≤ X) (hm : 2 ≤ m) :
    0 < base X m ∧ base X m ≤ high X m ∧ high X m ≤ 16384*base X m := by
  have hx0 : 0 < X := by linarith
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  let D : ℝ := 1/2+(2*Real.log 2 + 3/5)/m
  have hd : 0 ≤ D := by
    have h : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold D;positivity
  have hd' : D ≤ 2 := by
    unfold D
    rw [← le_sub_iff_add_le',div_le_iff₀ hm0]
    linarith [Real.log_two_lt_d9]
  have he : Real.exp D ≤ 8 := by
    calc
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hd'
      _ = Real.exp 1*Real.exp 1 := by rw [←Real.exp_add];norm_num
      _ ≤ 2.8 * 2.8 := by gcongr <;> linarith [Real.exp_one_lt_d9]
      _ ≤ 8 := by norm_num
  have hr : high X m = 2048 * Real.exp D * base X m := by
    have e : D + (-(1/2:ℝ)-(3/10:ℝ)/(m:ℝ)) =
        (Real.log 2+3/10)/(m:ℝ) + Real.log 2*(1/(m:ℝ)) := by
      unfold D;ring
    rw [high,Real.mul_rpow (by norm_num) hx0.le,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ = 1024 * Real.pi * Real.exp ((Real.log 2+3/10)/(m:ℝ) + Real.log 2*(1/(m:ℝ))) *
        X^(1/(m:ℝ)) := by rw [Real.exp_add];ring
      _ = _ := by rw [←e,Real.exp_add,base];ring
  have hp : 0 < base X m := by unfold base;positivity
  rw [hr]
  exact ⟨hp,le_mul_of_one_le_left hp.le (by linarith [Real.one_le_exp_iff.mpr hd]),
    mul_le_mul_of_nonneg_right (by linarith) hp.le⟩
end
end Resonance06

namespace Resonance06
open Finset
noncomputable section

theorem squares (M : ℕ) : (∑ m ∈ Ico 2 M, 1/(m:ℝ)^2) ≤ 1 := by
  by_cases h : 2 ≤ M
  · let f : ℕ → ℝ := fun j => -(1/((j:ℝ)-1))
    have hm : (2:ℝ) ≤ M := by exact_mod_cast h
    calc
      _ ≤ ∑ m ∈ Ico 2 M, (f (m+1)-f m) := by
        apply sum_le_sum
        intro m hm'
        have h2 : (2:ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp hm').1
        have h0 : 0 < (m:ℝ) := by linarith
        have h1 : 0 < (m:ℝ)-1 := by linarith
        unfold f
        rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
        field_simp
        linarith
      _ = f M - f 2 := by rw [sum_Ico_eq_sub _ h,sum_range_sub,sum_range_sub];ring
      _ ≤ 1 := by
        have h1 : 0 < (M:ℝ)-1 := by linarith
        have hz : 0 ≤ 1/((M:ℝ)-1) := by positivity
        unfold f
        norm_num
        linarith
  · rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty]
    exact zero_le_one

theorem series (K : ℕ) : (∑ j ∈ range K, 1/(2:ℝ)^j) ≤ 2 := by
  let f := fun j : ℕ => -(2/(2:ℝ)^j)
  calc
    _ = ∑ j ∈ range K, (f (j+1)-f j) := by
      apply sum_congr rfl
      intro j _
      unfold f
      rw [pow_succ]
      field_simp
      ring
    _ = f K - f 0 := sum_range_sub _ _
    _ ≤ 2 := by
      unfold f
      rw [pow_zero,div_one]
      linarith [show 0 ≤ 2/(2:ℝ)^K by positivity]

theorem shell {X : ℝ} {m : ℕ} (hx : 1 ≤ X) (hm : 2 ≤ m) (I K : ℕ) :
    (∑ j ∈ range K, 2/(2:ℝ)^j * ∑ i ∈ range I,
      cost (base X m) (high X m) ((2:ℝ)^(j+1)*X/(2:ℝ)^i)) ≤ 1310720 := by
  obtain ⟨hp,hb,hq⟩ := bounds hx hm
  have h0 : 0 < X := by linarith
  calc
    _ ≤ ∑ j ∈ range K, (1/(2:ℝ)^j)*655360 := by
      refine sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (layer hp hb hq (Y:=(2:ℝ)^(j+1)*X)
        (by positivity) I) (by positivity : 0 ≤ 2/(2:ℝ)^j)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ 1310720 := by rw [←sum_mul]; linarith [series K]

theorem block {X N : ℝ} (hx : 1 ≤ X) (hn : X ≤ N) (I K M : ℕ) :
    (∑ m ∈ Ico 2 M, X*(Real.log (2*X)/(m:ℝ))^2 *
      ∑ j ∈ range K, 2/(2:ℝ)^j * ∑ i ∈ range I,
        cost (base X m) (high X m) ((2:ℝ)^(j+1)*X/(2:ℝ)^i)) ≤
      X*Real.log (2*N)^2*1310720 := by
  have h0 : 0 < X := by linarith
  have hL : 0 ≤ Real.log (2*X) := Real.log_nonneg (by linarith)
  have hL' : Real.log (2*X) ≤ Real.log (2*N) := Real.log_le_log (by positivity) (by linarith)
  calc
    _ ≤ ∑ m ∈ Ico 2 M, (X*Real.log (2*N)^2*1310720) * (1/(m:ℝ)^2) := by
      refine sum_le_sum fun m hm => ?_
      refine (mul_le_mul_of_nonneg_left (shell hx (mem_Ico.mp hm).1 I K)
        (by positivity : 0 ≤ X*(Real.log (2*X)/(m:ℝ))^2)).trans ?_
      rw [div_pow]
      calc
        _ ≤ X*(Real.log (2*N)^2/(m:ℝ)^2) * 1310720 := by gcongr
        _ = _ := by ring
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_of_le_one_right (by positivity) (squares M)
end
end Resonance06

open Resonance06 Finset in
theorem Conjectures.TriangleLogSaving.Z06cV2 : (
let lo : ℝ → ℕ → ℝ := fun Y m =>
  2*Real.pi*Real.exp (-(1/2:ℝ)-(3/10:ℝ)/(m:ℝ))*Y^(1/(m:ℝ))
let hi : ℝ → ℕ → ℝ := fun Y m =>
  512*Real.pi*Real.exp ((Real.log 2+3/10)/(m:ℝ))*Y^(1/(m:ℝ))
let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y/6)⌉₊
let p : ℝ → ℕ → ℝ := fun X m => lo X m/4
let q : ℝ → ℕ → ℝ := fun X m => 2*hi (2*X) m
let β : ℝ → ℕ → ℝ → ℝ := fun X m u => min 1 (min (Real.sqrt (u/p X m)) (q X m/u))
(∀ (X : ℝ) (m : ℕ), 1 ≤ X → 2 ≤ m →
 0 < p X m ∧ p X m ≤ q X m ∧ q X m ≤ 16384*p X m) ∧
∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (R I K : ℕ), 2 ≤ N →
 (∑ r ∈ (Finset.range R).filter (fun r => (2:ℝ)^r ≤ N),
  let X := N/(2:ℝ)^r
  ∑ m ∈ idx (2*X), X*(Real.log (2*X)/(m:ℝ))^2 *
   ∑ j ∈ Finset.range K, 2/(2:ℝ)^j *
    ∑ i ∈ Finset.range I, β X m ((2:ℝ)^(j+1)*X/(2:ℝ)^i)) ≤ C*N*Real.log (2*N)^2) := by
  intro lo hi idx p q β
  refine ⟨fun X m hx hm => bounds hx hm,2621440,by norm_num,?_⟩
  intro N R I K hn
  have h0 : 0 < N := by linarith
  let d : ℕ → ℝ := fun r => 1/(2:ℝ)^r
  let c := N*Real.log (2*N)^2*1310720
  have hc : 0 ≤ c := by unfold c; positivity
  let S := (range R).filter (fun r => (2:ℝ)^r ≤ N)
  have hs : (∑ r ∈ S, d r) ≤ 2 := by
    refine le_trans ?_ (series R)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)
  refine le_trans (b:=∑ r ∈ S, c*d r) ?_ ?_
  · apply sum_le_sum
    intro r hr
    have h1 : 1 ≤ N/(2:ℝ)^r := by
      rw [one_le_div (by positivity)]
      exact (mem_filter.mp hr).2
    have h2 : N/(2:ℝ)^r ≤ N := div_le_self h0.le (one_le_pow₀ (by norm_num))
    refine (block h1 h2 I K ⌈Real.sqrt (Real.log (2*(N/(2:ℝ)^r))/6)⌉₊).trans ?_
    unfold c d
    exact le_of_eq (by ring)
  · rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left hs hc).trans ?_
    unfold c
    exact le_of_eq (by ring)
