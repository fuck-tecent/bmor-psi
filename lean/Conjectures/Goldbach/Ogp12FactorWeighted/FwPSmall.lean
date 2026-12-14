import Conjectures.Goldbach.Ogp12FactorWeighted.FwPInduct

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Finset PDisp
noncomputable section

lemma fw_extract_small {m : ℕ} (hm : Squarefree m) (P : ℝ) (hP : 2 ≤ P) :
    ∃ u s k : ℕ, u*s=m ∧ (u:ℝ) ≤ P^k ∧ (2:ℝ)^k ≤ T m ∧
      ∀ p : ℕ, p.Prime → p ∣ s → P < (p:ℝ) := by
  have hP₀ : 0 ≤ P := by linarith
  induction m, hm using sf_induction with
  | h1 =>
    refine ⟨1,1,0,rfl,by simp,by simp [T],?_⟩
    exact fun p hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | step p d hp hd hpd ih _ =>
    obtain ⟨u,s,k,he,hu,hk,hs⟩ := ih
    rw [T_mul hpd,T_prime hp]
    by_cases h : (p:ℝ) ≤ P
    · refine ⟨p*u,s,k+1,by rw [mul_assoc,he],?_,?_,hs⟩
      · rw [Nat.cast_mul,pow_succ',mul_comm P]
        exact (mul_le_mul h hu (by positivity) hP₀).trans_eq (mul_comm _ _)
      · rw [pow_succ']
        exact mul_le_mul_of_nonneg_left hk (by norm_num)
    · refine ⟨u,p*s,k,by rw [mul_left_comm,he],hu,?_,?_⟩
      · exact hk.trans (le_mul_of_one_le_left (T_nonneg _) (by norm_num))
      intro x hx hx'
      rcases hx.dvd_mul.mp hx' with hx'|hx'
      · rw [(Nat.prime_dvd_prime_iff_eq hx hp).mp hx']
        exact lt_of_not_ge h
      exact hs _ hx hx'

lemma fw_count_small {P G : ℝ} {q k : ℕ} (hP : 2 ≤ P) (hG : 2 ≤ G)
    (hk : (2:ℝ)^k ≤ T q) (ht : T q ≤ G^4) :
    P^k ≤ P^(4*Real.log G / Real.log 2) := by
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  have h := Real.log_le_log (by positivity) (hk.trans ht)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact h

lemma fw_T_mono {a q : ℕ} (hq : 1 ≤ q) (ha : a ∣ q) : T a ≤ T q := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans ha, Nat.ne_of_gt hq⟩

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
