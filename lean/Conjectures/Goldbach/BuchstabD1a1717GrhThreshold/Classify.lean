import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Rank

open Finset OC ChenMass
namespace Wedge717

variable {N m : ℕ}

theorem count_band (hm : 0 < m) (hs : Squarefree m) (i : Fin 5) (a b : ℝ)
    (h : ∀ q ∈ m.primeFactorsList, factorClass N q = i ↔
        (N:ℝ)^a ≤ (q:ℝ) ∧ (q:ℝ) < (N:ℝ)^b) :
    (m.primeFactorsList.map (factorClass N)).count i = (interval N m a b).card := by
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (((Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp hs).filter _)]
  congr 1
  ext q
  rw [List.mem_toFinset,List.mem_filter,interval,mem_filter,← Nat.toFinset_factors,List.mem_toFinset]
  exact and_congr_right fun hq => (beq_iff_eq.trans (h q hq))

set_option maxHeartbeats 1000000 in
theorem classes (hn : 1 < N) (hm : 0 < m) (hs : Squarefree m)
    (hr : ∀ q ∈ m.primeFactorsList, (N:ℝ)^(9/100:ℝ) ≤ (q:ℝ)) :
    ∃ e : ℕ, occupation N m = [(A N m).card,(B N m).card,(C N m).card,(D N m).card,e] := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn.le
  have h₁ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (31:ℝ)/200 ≤ 25/128)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (25:ℝ)/128 ≤ 29/125)
  have h₃ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (29:ℝ)/125 ≤ 1/3)
  refine ⟨(m.primeFactorsList.map (factorClass N)).count 4,?_⟩
  simp only [occupation,A,B,C,D,List.cons.injEq]
  refine ⟨count_band hm hs 0 _ _ ?_,count_band hm hs 1 _ _ ?_,
    count_band hm hs 2 _ _ ?_,count_band hm hs 3 _ _ ?_,by simp⟩
  all_goals
    intro q hq
    have := hr q hq
    unfold factorClass
    split_ifs <;> norm_num <;> grind

theorem high_score (hn : 1 < N) (hm : 0 < m) (hu : m ≤ N)
    (hr : ∀ q ∈ m.primeFactorsList, (N:ℝ)^(9/100:ℝ) ≤ (q:ℝ)) : score N m ≤ 300 := by
  have ha : m.primeFactors.card ≤ 11 :=
    (Nat.toFinset_factors m ▸ List.toFinset_card_le m.primeFactorsList).trans (rank_bound hn hm hu hr)
  apply poly_high
  · rw [← u_eq]
    exact (card_filter_le ..).trans ha
  · exact (card_filter_le ..).trans ha

end Wedge717
