import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.P023 : (∀ (h : ℕ → ℝ) (σ B : ℝ),
  0 < σ → σ < 1 → 0 ≤ B →
  Summable (fun n : ℕ => |h (n + 1)| * Real.rpow ((n + 1 : ℕ) : ℝ) (-σ)) →
  (∑' n : ℕ, |h (n + 1)| * Real.rpow ((n + 1 : ℕ) : ℝ) (-σ)) ≤ B →
  (∑' n : ℕ, h (n + 1) / ((n + 1 : ℕ) : ℝ)) = 1 →
  let dP : ℕ → ℝ := fun n => ∑ d ∈ Nat.divisors n, h d
  let NP : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, dP n
  ∀ x : ℝ, 1 ≤ x →
    NP x = (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, h d * ((⌊x⌋₊ / d : ℕ) : ℝ)) ∧
    |NP x - x| ≤ 2 * B * Real.rpow x σ) := by
  intro h σ B hσ hs hb sm bd hm dP NP x hx
  let N := ⌊x⌋₊
  let I := Icc 1 N
  have eq : NP x = ∑ d ∈ I, h d * (↑(N/d):ℝ) := by
    have e (n : ℕ) (hn : n ∈ I) : dP n = ∑ d ∈ I, if d ∣ n then h d else 0 := by
      obtain ⟨l,r⟩ := mem_Icc.mp hn
      unfold dP
      rw [← sum_filter]
      have ed : n.divisors = I.filter fun d => d ∣ n := by
        ext d
        simp only [Nat.mem_divisors,mem_filter,I,mem_Icc]
        exact ⟨fun t => ⟨⟨Nat.pos_of_dvd_of_pos t.1 l,(Nat.le_of_dvd l t.1).trans r⟩,t.1⟩,
          fun t => ⟨t.2,by omega⟩⟩
      rw [ed]
    change (∑ n ∈ I, dP n) = _
    rw [sum_congr rfl e,sum_comm]
    apply sum_congr rfl
    intro d hd
    have dp : 0 < d := (mem_Icc.mp hd).1
    have ed : I.filter (fun n => d ∣ n) = (Icc 1 (N/d)).image (fun k => k*d) := by
      ext n
      simp only [mem_filter,I,mem_Icc,mem_image,Nat.le_div_iff_mul_le dp]
      constructor
      · rintro ⟨⟨l,r⟩,⟨k,rfl⟩⟩
        refine ⟨k,⟨?_,by rwa [mul_comm]⟩,mul_comm _ _⟩
        by_contra! h
        simp [show k = 0 by omega] at l
      · rintro ⟨k,⟨l,r⟩,rfl⟩
        exact ⟨⟨Nat.mul_pos l dp,r⟩,dvd_mul_left _ _⟩
    rw [← sum_filter,ed,sum_image (fun j _ k _ eq => Nat.eq_of_mul_eq_mul_right dp eq)]
    simp [Nat.card_Icc,mul_comm]
  refine ⟨eq,?_⟩
  let f := fun n : ℕ => h (n+1) * (↑(N/(n+1)):ℝ)
  have ef : ∑' n, f n = NP x := by
    rw [tsum_eq_sum (s:=range N),eq]
    · refine sum_bij' (fun i _ => i+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ ?_
      all_goals simp [I,f] <;> intros <;> omega
    · intro n hn
      simp [f,Nat.div_eq_of_lt (show N < n+1 by simp at hn;omega)]
  have px : 0 < x := by linarith
  have err (y : ℝ) (hy : 0 < y) : |(⌊y⌋₊:ℝ)-y| ≤ y^σ := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hy.le))]
    rcases le_total y 1 with h|h
    · exact (sub_le_self _ (by positivity)).trans
        (by simpa using Real.rpow_le_rpow_of_exponent_ge hy h hs.le)
    · exact (show y-(⌊y⌋₊:ℝ) ≤ 1 by linarith [Nat.lt_floor_add_one y]).trans
        (Real.one_le_rpow h hσ.le)
  let g := fun n : ℕ => h (n+1) / ((n+1:ℕ):ℝ)
  have sg : Summable g := by
    by_contra hns
    have t : ∑' n, g n = 1 := hm
    rw [tsum_eq_zero_of_not_summable hns] at t
    exact zero_ne_one t
  have sf : Summable f := summable_of_ne_finset_zero (s:=range N) fun n hn => by
    simp [f,Nat.div_eq_of_lt (show N < n+1 by simp at hn;omega)]
  have point (n : ℕ) : ‖f n - g n*x‖ ≤ |h (n+1)| * ((n+1:ℕ):ℝ)^(-σ) * x^σ := by
    let d := n+1
    have dp : 0 < (d:ℝ) := by unfold d;positivity
    change ‖h d * (↑(⌊x⌋₊/d):ℝ) - h d / (d:ℝ) * x‖ ≤ |h d| * (d:ℝ)^(-σ) * x^σ
    rw [← Nat.floor_div_natCast,Real.norm_eq_abs,show h d / (d:ℝ) * x = h d * (x/d) by ring,
      ← mul_sub,abs_mul]
    refine (mul_le_mul_of_nonneg_left (err (x/d) (by positivity)) (abs_nonneg _)).trans_eq ?_
    rw [Real.div_rpow px.le dp.le,Real.rpow_neg dp.le]
    ring
  have sn := (sm.mul_right (x^σ)).of_nonneg_of_le (fun i => norm_nonneg _) point
  have et : ∑' n, (f n - g n*x) = NP x - x := by
    rw [sf.tsum_sub (sg.mul_right x),ef,tsum_mul_right,show ∑' n, g n = 1 from hm,one_mul]
  rw [← et,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum point
    (sm.mul_right (x^σ))).trans ?_)
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (bd.trans (by linarith only [hb])) (by positivity)
