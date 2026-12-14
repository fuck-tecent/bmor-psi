import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace SplitFive
open Finset Filter Real

def W (n : ℕ) := ∑ p ∈ (Ioc (n^2) (n^2+2*n)).filter
    (fun p => p.Prime ∧ (p % 5 = 1 ∨ p % 5 = 4)), log p
def cost (p : ℕ) := if p.Prime ∧ (p % 5 = 1 ∨ p % 5 = 4) then log p else 0
def total (N : ℕ) := ∑ p ∈ Ioc 0 N, cost p

lemma next (n : ℕ) : W n = total ((n+1)^2) - total (n^2) := by
  have hs : cost ((n+1)^2) = 0 := by
    have h : ¬ Nat.Prime ((n+1)^2) := by
      intro hp
      have h1 := (Nat.dvd_prime hp).mp (dvd_pow_self (n+1) (by decide : (2:ℕ) ≠ 0))
      have h2 := hp.one_lt
      rcases h1 with h|h <;> nlinarith
    simp [cost,h]
  have he : Ioc 0 ((n+1)^2) = insert ((n+1)^2) (Ioc 0 (n^2) ∪ Ioc (n^2) (n^2+2*n)) := by
    ext p
    simp only [mem_insert,mem_union,mem_Ioc]
    have : (n+1)^2 = n^2+2*n+1 := by ring
    omega
  have hn : (n+1)^2 ∉ Ioc 0 (n^2) ∪ Ioc (n^2) (n^2+2*n) := by
    simp only [mem_union,mem_Ioc]
    have : (n+1)^2 = n^2+2*n+1 := by ring
    omega
  have hd : Disjoint (Ioc 0 (n^2)) (Ioc (n^2) (n^2+2*n)) :=
    disjoint_left.mpr fun _ h h' => (mem_Ioc.mp h').1.not_ge (mem_Ioc.mp h).2
  rw [total,total,he,sum_insert hn,hs,zero_add,sum_union hd,add_sub_cancel_left,W,sum_filter]
  rfl

lemma block (M : ℕ) :
    (∑ n ∈ Ico M (2*M), W n) = total ((2*M)^2) - total (M^2) := by
  simp_rw [next]
  exact sum_Ico_sub (fun n => total (n^2)) (by omega : M ≤ 2*M)

def part (a N : ℕ) :=
  ∑ p ∈ (Ioc 0 N).filter (fun p => p.Prime ∧ Nat.ModEq 5 p a), log p

lemma both (N : ℕ) : total N = part 1 N + part 4 N := by
  rw [total,part,part,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold cost Nat.ModEq
  norm_num
  by_cases h : p.Prime
  · simp only [h, true_and]
    split_ifs <;> first | omega | ring
  · simp [h]

lemma partLimit {a : ℕ} (ha : a.Coprime 5) :
    Tendsto (fun N : ℕ => part a N / N) atTop (nhds ((1:ℝ)/4)) := by
  have ht := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hφ : Nat.totient 5 = 4 := by decide
  simpa [part,Function.comp_def,hφ, one_div] using ht

lemma totalLimit :
    Tendsto (fun N : ℕ => total N / N) atTop (nhds ((1:ℝ)/2)) := by
  have ht := (partLimit (a := 1) (by decide)).add (partLimit (a := 4) (by decide))
  simp_rw [both,add_div]
  rw [show (1:ℝ)/2 = 1/4+1/4 by norm_num]
  exact ht

theorem mean :
    Tendsto (fun M : ℕ => (∑ n ∈ Ico M (2*M), W n) / (M:ℝ)^2)
      atTop (nhds (3/2)) := by
  have h1 : Tendsto (fun M : ℕ => M^2) atTop atTop :=
    tendsto_atTop_mono (fun M => Nat.le_self_pow (by decide : 2 ≠ 0) M) tendsto_id
  have h2 : Tendsto (fun M : ℕ => (2*M)^2) atTop atTop :=
    tendsto_atTop_mono (fun M => Nat.pow_le_pow_left (by omega : M ≤ 2*M) 2) h1
  have ht := ((totalLimit.comp h2).const_mul 4).sub (totalLimit.comp h1)
  rw [show (3:ℝ)/2 = 4*(1/2)-1/2 by norm_num]
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hm
  simp only [Function.comp_apply,block,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  have h : 0 < (M:ℝ) := by exact_mod_cast hm
  field_simp
  ring

end SplitFive
