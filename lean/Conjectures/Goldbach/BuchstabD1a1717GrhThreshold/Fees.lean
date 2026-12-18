import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Mass
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Entries
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccResult
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.Wide

open Filter OC Finset
namespace Wedge717.Pack

theorem raw_eq (d n : ℕ) (v : List ℕ) : raw d n v = packed n (slot d v) := by
  simp only [raw,fixed_eq,packed,slot,Fin.val_castSucc,Fin.val_last]
  rw [Fin.prod_univ_eq_prod_range (fun i => block d n ((slots v)[i]?.getD 0))]
  rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range]

theorem price_lt (d : ℕ) (v : List ℕ) (hc : coeff v ≠ 0) :
    (coeff v:ℝ) * mass (slot d v) / ((v.map Nat.factorial).prod:ℝ) <
      (fee d v:ℝ) / S := by
  have hs : 0 < S := by unfold S; norm_num
  have hf : 0 < (v.map Nat.factorial).prod := by
    refine List.prod_pos fun a ha => ?_
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.factorial_pos n
  have hm := grid_bound (n:=mesh d) (by unfold mesh; split <;> norm_num)
    (by unfold mesh; split <;> norm_num) (slot_le (d:=d) v)
  rw [← raw_eq] at hm
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_
  rw [← mul_div_assoc,div_div,div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := Nat.lt_mul_div_succ (coeff v * extract d (mesh d) (raw d (mesh d) v) * S)
    (show 0 < S^(d+1) * (v.map Nat.factorial).prod by positivity)
  rw [mul_comm (fee d v:ℝ),fee,ite_eq_right hc]
  exact_mod_cast h

theorem per_pattern {d : ℕ} (hd : 2 ≤ d) (hr : d+1 ≤ 11) (v : List ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (coeff v:ℝ) * (targets d v N).card / WangSieve.H N ≤
      6.78273257 * ((fee d v:ℝ) / S) := by
  by_cases hc : coeff v = 0
  · simp [fee,hc]
  have hp : (0:ℝ) < coeff v := by exact_mod_cast Nat.pos_of_ne_zero hc
  let c := (678273257 / 100000000 : ℝ) * mass (slot d v) / ((v.map Nat.factorial).prod:ℝ)
  have h : c < 6.78273257 * ((fee d v:ℝ) / S) / (coeff v:ℝ) := by
    apply (lt_div_iff₀ hp).mpr
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (price_lt d v hc)
      (by norm_num : (0:ℝ) < 6.78273257))
    dsimp [c]; ring
  obtain ⟨n,hn⟩ := normalized_bound
    (EXBrick.brick_ready (EXBrick.High.ready EXBrick.Star.feasible)) hd hr v _ (sub_pos.mpr h)
  filter_upwards [eventually_ge_atTop n] with N hN hev
  rw [mul_div_assoc,mul_comm]
  apply (le_div_iff₀ hp).mp
  exact (hn N hN hev).trans_eq (add_sub_cancel ..)

end Wedge717.Pack
