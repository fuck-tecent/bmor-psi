import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace QuadraticFejer
open Finset Real Filter

def theta (N : ℕ) : ℝ :=
  ∑ p ∈ (Ioc 0 N).filter (fun p => p.Prime ∧ Nat.ModEq 4 p 1), log p

lemma theta_limit : Tendsto (fun N : ℕ => theta N / N) atTop (nhds ((1:ℝ)/2)) := by
  have ht := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
    (by decide : Nat.Coprime 1 4)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hφ : Nat.totient 4 = 2 := by decide
  simpa [theta,Function.comp_def,hφ, one_div] using ht

lemma theta_diff (P : ℕ) :
    theta (2*P) - theta P =
    ∑ p ∈ (Ioc P (2*P)).filter Nat.Prime, if Nat.ModEq 4 p 1 then log p else 0 := by
  have hh : Ioc 0 (2*P) = Ioc 0 P ∪ Ioc P (2*P) := by
    ext p
    simp only [mem_Ioc,mem_union]
    omega
  have hd : Disjoint (Ioc 0 P) (Ioc P (2*P)) :=
    disjoint_left.mpr fun _ h h' => (mem_Ioc.mp h').1.not_ge (mem_Ioc.mp h).2
  rw [theta,theta,hh,filter_union,sum_union (hd.mono (filter_subset _ _) (filter_subset _ _)),add_sub_cancel_left]
  rw [← sum_filter,filter_filter]

lemma block_limit :
    Tendsto (fun P : ℕ => (2*(theta (2*P)-theta P))/(P:ℝ)) atTop (nhds 1) := by
  have h2 : Tendsto (fun P : ℕ => 2*P) atTop atTop :=
    tendsto_atTop_mono (fun P => show P ≤ 2*P by omega) tendsto_id
  have h := (((theta_limit.comp h2).const_mul 2).sub theta_limit).const_mul 2
  rw [show (1:ℝ) = 2*(2*(1/2)-1/2) by norm_num]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hp
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  have : 0 < (P:ℝ) := by exact_mod_cast hp
  field_simp

end QuadraticFejer
