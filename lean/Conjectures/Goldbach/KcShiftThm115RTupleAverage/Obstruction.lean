import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Brun

open Finset

namespace KcShiftTuple

/-- A tuple with a local obstruction contributes exactly zero to both the
prime count and the singular series past the obstructing prime (Section 15.4). -/
theorem locally_obstructed {r p : ℕ} (N : ℤ) (a : Fin r → ℕ) (hp : p.Prime)
    (hfull : (roots N a p).card = p - 1) :
    (∏' l : ℕ, if l.Prime then
      (1 - ((roots N a l).card : ℝ) / ((l : ℝ) - 1)) *
        (1 - 1 / (l : ℝ)) ^ (-(r : ℝ)) else 1) = 0 ∧
    ∀ q : ℕ, q.Prime → p < q → (∀ i, (p : ℤ) < (a i : ℤ) * q + N) →
      ¬ ∀ i, Nat.Prime (((a i : ℤ) * q + N).toNat) := by
  classical
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  constructor
  · let f : ℕ → ℝ := fun l => if l.Prime then
        (1 - ((roots N a l).card : ℝ) / ((l : ℝ) - 1)) *
          (1 - 1 / (l : ℝ)) ^ (-(r : ℝ)) else 1
    have hzero : f p = 0 := by simp [f, hp, hfull, Nat.cast_sub hp.one_le, ne_of_gt (sub_pos.mpr hp')]
    have hprod : HasProd f 0 := by
      rw [HasProd]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ({p} : Finset ℕ)] with s hs
      exact (prod_eq_zero (hs (mem_singleton_self p)) hzero).symm
    exact hprod.tprod_eq
  · intro q hq hpq hlarge hall
    let U := (range p).filter (fun n => n.Coprime p)
    have hU : U.card = p - 1 := by
      rw [← Nat.totient_prime hp, Nat.totient_eq_card_coprime]
      congr 1
      apply filter_congr
      intro n _
      exact Nat.coprime_comm
    have heq : roots N a p = U := by
      apply eq_of_subset_of_card_le _ (hU.trans hfull.symm).le
      intro u hu
      simp only [roots, mem_filter, mem_range] at hu
      exact mem_filter.mpr ⟨mem_range.mpr hu.1, hu.2.1⟩
    have hcop := (Nat.coprime_primes hq hp).mpr hpq.ne'
    have hres : q % p ∈ roots N a p := by
      rw [heq]
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_mod, ZMod.isUnit_iff_coprime]
      exact hcop
    have hd := ((mem_roots_mod hp.pos N a).mp hres).2
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.ofNat_dvd_left.mpr hd)
    have : Fact p.Prime := ⟨hp⟩
    push_cast at hzero
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
    have hz : (p : ℤ) ∣ (a i : ℤ) * q + N := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      exact hi
    have hpos : 0 ≤ (a i : ℤ) * q + N := by linarith [hlarge i, (show (0 : ℤ) ≤ p by positivity)]
    have hn : p ∣ ((a i : ℤ) * q + N).toNat := by
      apply Int.natCast_dvd_natCast.mp
      rwa [Int.toNat_of_nonneg hpos]
    rcases (Nat.dvd_prime (hall i)).mp hn with h | h
    · exact hp.ne_one h
    · have hle : (p : ℤ) = (a i : ℤ) * q + N := by
        simpa only [Int.toNat_of_nonneg hpos] using congrArg (fun n : ℕ => (n : ℤ)) h
      exact (hlarge i).ne hle

end KcShiftTuple
