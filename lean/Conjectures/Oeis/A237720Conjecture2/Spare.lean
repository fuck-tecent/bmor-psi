import Mathlib

/- The psi/theta decomposition is adapted from @zhilizeng6648,
A237720Conjecture1/FejerWindow.lean (Apache-2.0). -/

open ArithmeticFunction

namespace Fish237

/-- The composite prime powers at most x can absorb the weight of any one
prime at most 2x. Use the divisors of the largest power of 2 at most x,
replacing 2 itself by 11². -/
private lemma prime_le_reserve {x p : ℕ} (hx : 121 ≤ x) (hp : p.Prime) (hpx : p ≤ 2 * x) :
    Λ p ≤ ∑ n ∈ (Finset.Ioc 0 x).filter (fun n => ¬ n.Prime), Λ n := by
  let d := 2 ^ Nat.log 2 x
  have hd : 0 < d := by unfold d; positivity
  have hdx : d ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hxd : x < d * 2 := by
    simpa only [pow_succ, d] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have h11 : Nat.Prime 11 := by decide
  have h121 : 121 ∉ d.divisors := by
    intro hm
    have hdvd : 11 ∣ d := dvd_trans (by decide : 11 ∣ 121) (Nat.dvd_of_mem_divisors hm)
    exact (by decide : ¬ 11 ∣ 2) (h11.dvd_of_dvd_pow hdvd)
  let s := (Finset.Ioc 0 x).filter (fun n => ¬ n.Prime)
  have h2 : 2 ∉ s := fun hm => (Finset.mem_filter.mp hm).2 Nat.prime_two
  have hsub : insert 121 d.divisors ⊆ insert 2 s := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by decide, hx⟩, by decide⟩)
    by_cases hn' : n.Prime
    · exact Finset.mem_insert.mpr (.inl
        (Nat.prime_eq_prime_of_dvd_pow hn' Nat.prime_two (Nat.dvd_of_mem_divisors hn)))
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hn,
        (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hn)).trans hdx⟩, hn'⟩)
  have hsum : ∑ n ∈ insert 121 d.divisors, Λ n ≤ ∑ n ∈ insert 2 s, Λ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
  have hv : Λ 121 = Real.log (11 : ℕ) := by
    rw [show 121 = (11 : ℕ) ^ 2 by decide, vonMangoldt_apply_pow (by decide),
      vonMangoldt_apply_prime h11]
  rw [Finset.sum_insert h121, Finset.sum_insert h2, hv, vonMangoldt_sum,
    vonMangoldt_apply_prime Nat.prime_two] at hsum
  have hpd : (2 : ℕ) * p ≤ 11 * d := by omega
  have hlog : Real.log (((2 : ℕ) : ℝ) * p) ≤ Real.log (((11 : ℕ) : ℝ) * d) :=
    Real.log_le_log (by have := hp.pos; positivity) (by exact_mod_cast hpd)
  rw [Real.log_mul (by norm_num) (by have := hp.pos; positivity),
      Real.log_mul (by norm_num) (by positivity)] at hlog
  rw [vonMangoldt_apply_prime hp]
  exact le_of_add_le_add_left (hlog.trans hsum)

/-- The same psi minus theta bound holds for a window with at most one prime. -/
lemma sparse_lambda {x h z : ℕ} (hx : 6602 ≤ x) (hx2 : 2 * h ≤ x)
    (hno : ∀ p : ℕ, x < p → p < x + 2 * h → p.Prime → p = z) :
    ∑ n ∈ Finset.Ioo x (x + 2 * h), (Λ n : ℝ) ≤
      Chebyshev.psi ((x : ℝ) + 2 * (h : ℝ)) - Chebyshev.theta ((x : ℝ) + 2 * (h : ℝ)) := by
  have hcast : ((x + 2 * h : ℕ) : ℝ) = (x : ℝ) + 2 * (h : ℝ) := by push_cast; rfl
  rw [← hcast]
  have htheta : Chebyshev.theta ((x + 2 * h : ℕ) : ℝ) =
      ∑ n ∈ (Finset.Ioc 0 (x + 2 * h)).filter Nat.Prime, Λ n := by
    rw [Chebyshev.theta, Nat.floor_natCast]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact (vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  rw [Chebyshev.psi, Nat.floor_natCast, htheta,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 (x + 2 * h)) Nat.Prime
      (fun n => Λ n), add_sub_cancel_left]
  let w := Finset.Ioo x (x + 2 * h)
  let s := (Finset.Ioc 0 x).filter (fun n => ¬ n.Prime)
  have hprime : ∑ n ∈ w.filter Nat.Prime, Λ n ≤ ∑ n ∈ s, Λ n := by
    have hu : ∀ n ∈ w.filter Nat.Prime, n = z := by
      intro n hn
      obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hn
      obtain ⟨hl, hr⟩ := Finset.mem_Ioo.mp hmem
      exact hno n hl hr hp
    by_cases hz : z ∈ w.filter Nat.Prime
    · rw [Finset.sum_eq_single_of_mem z hz (fun n hn hne => (hne (hu n hn)).elim)]
      obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hr⟩ := Finset.mem_Ioo.mp hmem
      exact prime_le_reserve (by omega) hp (by omega)
    · have hem : w.filter Nat.Prime = ∅ := Finset.eq_empty_of_forall_notMem
        (fun n hn => hz ((hu n hn) ▸ hn))
      rw [hem, Finset.sum_empty]
      exact Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  let t := w.filter (fun n => ¬ n.Prime)
  have hdis : Disjoint s t := by
    refine Finset.disjoint_left.mpr fun n hs ht => ?_
    exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp ht).1).1.not_ge
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).2
  rw [← Finset.sum_filter_add_sum_filter_not w Nat.Prime (fun n => Λ n)]
  refine (add_le_add hprime (le_refl (∑ n ∈ t, Λ n))).trans ?_
  rw [← Finset.sum_union hdis]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  rcases Finset.mem_union.mp hn with hs | ht
  · obtain ⟨hm, hn'⟩ := Finset.mem_filter.mp hs
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl, by omega⟩, hn'⟩
  · obtain ⟨hm, hn'⟩ := Finset.mem_filter.mp ht
    obtain ⟨hl, hr⟩ := Finset.mem_Ioo.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hr.le⟩, hn'⟩

end Fish237
