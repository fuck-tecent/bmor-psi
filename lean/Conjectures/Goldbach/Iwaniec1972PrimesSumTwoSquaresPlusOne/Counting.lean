import Mathlib

namespace IwaniecShift

open Finset Filter

noncomputable section

def represented (p : ℕ) : Prop := ∃ a b : ℕ, a ^ 2 + b ^ 2 + 1 = p

def targetSet (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 N).filter (fun p => p.Prime ∧ represented p)

def survivors (N z : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 N).filter fun p => p.Prime ∧ p % 8 = 3 ∧
    ∀ q ∈ ((p - 1) / 2).primeFactors, q % 4 = 3 → z ≤ q

def weighted (s : Finset ℕ) : ℝ := ∑ p ∈ s, Real.log p

def exceptions (N z : ℕ) : Finset ℕ := by
  classical
  exact (survivors N z).filter fun p => ¬ represented p

private theorem survivor_weight_le (N z : ℕ) (hN : 4 ≤ N) :
    weighted (survivors N z) ≤
      ((targetSet N).card : ℝ) * Real.log N +
        weighted (exceptions N z) := by
  classical
  let S := survivors N z
  let G := S.filter represented
  let T := targetSet N
  have hsub : G ⊆ T := by
    intro p hp
    rcases mem_filter.mp hp with ⟨h,pRep⟩
    change p ∈ survivors N z at h
    simp only [survivors, mem_filter] at h
    obtain ⟨hI,hp'⟩ := h
    simpa only [T, targetSet, mem_filter] using And.intro hI (And.intro hp'.1 pRep)
  have hW : weighted G ≤ (G.card : ℝ) * Real.log N := by
    calc weighted G ≤ ∑ _p ∈ G, Real.log N := by
          apply sum_le_sum
          intro p hp
          obtain ⟨h2,hn⟩ := mem_Icc.mp (mem_filter.mp (hsub hp)).1
          exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hn)
         _ = _ := by simp
  have hcount : (G.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card hsub
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have he : weighted G + weighted (exceptions N z) = weighted S :=
    sum_filter_add_sum_filter_not S represented (fun p => Real.log (p : ℝ))
  rw [← he]
  exact add_le_add (hW.trans (mul_le_mul_of_nonneg_right hcount hlog)) le_rfl

/-- It suffices to bound the weighted sifted set and its exceptional part
uniformly in the choice of a small fixed exponent. -/
theorem of_sieve_estimates (cut : ℝ → ℕ → ℕ) (lower upper : ℝ)
    (hlower : 0 < lower) (hupper : 0 < upper)
    (hS : ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      lower * Real.sqrt ε * N / Real.sqrt (Real.log N) ≤ weighted (survivors N (cut ε N)))
    (hE : ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      weighted (exceptions N (cut ε N)) ≤
        upper * ε * Real.sqrt ε * N / Real.sqrt (Real.log N)) :
    letI := Classical.propDecidable
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, 4 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      c * (N : ℝ) / ((Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)) ≤
      (((Finset.Icc 2 N).filter (fun p : ℕ =>
        Nat.Prime p ∧ ∃ a b : ℕ, a ^ 2 + b ^ 2 + 1 = p)).card : ℝ) := by
  classical
  let ε := min (1/12 : ℝ) (lower / (2*upper))
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he' : ε < 1/6 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  have hpay := (le_div_iff₀ (by positivity : 0 < 2*upper)).mp
    (show ε ≤ lower / (2*upper) from min_le_right ..)
  have hhalf : upper * ε ≤ lower / 2 := by linarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((hS ε he he').and (hE ε he he'))
  refine ⟨lower / 2 * Real.sqrt ε, by positivity, max 4 K, le_max_left .., ?_⟩
  intro N hN
  have hn := (le_max_left 4 K).trans hN
  obtain ⟨hL,hU⟩ := hK N ((le_max_right 4 K).trans hN)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let count : ℝ := (targetSet N).card
  have hc : weighted (survivors N (cut ε N)) ≤ count * Real.log N + weighted (exceptions N (cut ε N)) :=
    survivor_weight_le N (cut ε N) hn
  have hhalf' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (Real.sqrt_nonneg ε)) (Nat.cast_nonneg N))
    (Real.sqrt_nonneg (Real.log N))
  have hmain : lower / 2 * Real.sqrt ε * N / Real.sqrt (Real.log N) ≤ count * Real.log N := by
    have hid : lower * Real.sqrt ε * N / Real.sqrt (Real.log N) =
        2 * (lower / 2 * Real.sqrt ε * N / Real.sqrt (Real.log N)) := by ring
    rw [hid] at hL
    linarith only [hL.trans hc, hU.trans hhalf']
  have hpow : (Real.log N) ^ ((3:ℝ)/2) = Real.log N * Real.sqrt (Real.log N) := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hlog, Real.rpow_one, Real.sqrt_eq_rpow]
  have hresult : lower / 2 * Real.sqrt ε * N / (Real.log N) ^ ((3:ℝ)/2) ≤ count := by
    rw [hpow, div_le_iff₀ (mul_pos hlog (Real.sqrt_pos.2 hlog))]
    simpa only [mul_assoc] using (div_le_iff₀ (Real.sqrt_pos.2 hlog)).mp hmain
  refine hresult.trans_eq ?_
  dsimp only [count]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext p
  simp only [targetSet, represented, mem_filter]
  exact @Finset.mem_filter _ _ _ _ _

end

end IwaniecShift
