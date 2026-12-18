import Conjectures.Oeis.A064413AboveDiagonalDensity.PrimePattern
import Conjectures.Oeis.A064413AboveDiagonalDensity.Greedy
import Conjectures.Oeis.A064413AboveDiagonalDensity.AnalyticBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-
Port to 4.36.0 from Peter Graham, The second-order asymptotic of the EKG sequence,
v7, https://doi.org/10.5281/zenodo.24382514 . New material under Apache-2.0.
https://www.apache.org/licenses/LICENSE-2.0
Changed module boundaries, dependencies, tactic settings and proofs for this port.
The source modules marked H derive from Tomer Haver, Explicit rates for the EKG
sequence, v3, https://doi.org/10.5281/zenodo.23129632 and remain under CC BY 4.0.
https://creativecommons.org/licenses/by/4.0/
Graham v7 includes a replacement finite crossing proof and edits to prime estimates.
-/

-- H  EKG.VerifiedSpans
section
namespace EKG

theorem even_not_tick {m : ℕ} (hm : 2 ∣ m) : ¬ spanTickValue m := by
  rintro ⟨p, hp, hp2, he⟩
  rw [he] at hm
  rcases Nat.prime_two.dvd_mul.mp hm with hthree | hpdiv
  · norm_num at hthree
  · exact hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp hpdiv)

theorem frontier_le_nonTickTop_add_two (s : GreedySeq) {t : ℕ} (ht : 1 ≤ t) :
    frontier s t ≤ nonTickTop s t + 2 := by
  have he := frontier_ge_four s ht
  have hpos : 0 < frontier s t-2 := by omega
  have heven : 2 ∣ frontier s t-2 := by
    obtain ⟨k, hk⟩ := (frontier_spec s t).2.1
    omega
  obtain ⟨i, hi, hv⟩ := smaller_even_used s (t := t) hpos heven (by omega)
  have hnt : ¬ spanTickValue (s.a i) := by rw [hv]; exact even_not_tick heven
  have hbound := nonTick_le_top s (by omega : i ≤ t) hnt
  omega

theorem nonTickTop_quadratic (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) :=
  s.nonTickTop_quadratic_of_prime_pattern t
    (by have := frontier_ge_fourteen s ht; omega) (primeIntroductionPattern s)

theorem eventually_early_count_bound (s : GreedySeq) :
    ∀ᶠ t : ℕ in Filter.atTop,
      ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤ 793 * sqrtLogRate (frontier s t) := by
  have hf : Filter.Tendsto (fun t => (frontier s t : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  filter_upwards [hf.eventually eventually_bootstrap_count_bound] with t ht
  have hc := early_even_bound s t
  have hc' : ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤
      12 * sqrtPrimeCount (frontier s t) + 721 := by
    have hn : ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤
        12 * (Nat.primeCounting (Nat.sqrt (frontier s t)) : ℝ) + 721 := by
      exact_mod_cast (show earlyEvenCount s t+1 ≤
        12*Nat.primeCounting (Nat.sqrt (frontier s t))+721 by omega)
    simpa only [primeCounting_sqrt_nat_eq] using hn
  exact hc'.trans ht

theorem eventually_nonTickTop_log_span (s : GreedySeq) :
    ∀ᶠ t : ℕ in Filter.atTop,
      (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
        (4 * 793^2 + 2 * 793 : ℝ) * logRate (frontier s t) := by
  have hf : Filter.Tendsto (fun t => (frontier s t : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  filter_upwards [eventually_early_count_bound s,
    Filter.eventually_ge_atTop (8 : ℕ),
    (Real.tendsto_log_atTop.comp hf).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))] with t hc ht hl
  have hquad := nonTickTop_quadratic s ht
  exact hquad.trans (span_bound_of_count_bound (by positivity)
    (by positivity) (by norm_num) hl hc)

end EKG
end

-- H  EKG.VerifiedClock
section
namespace EKG

theorem observed_tick_prime_lt_frontier (s : GreedySeq) {t p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hused : UsedBefore s.a (t+1) (3*p)) : p < frontier s t := by
  obtain ⟨i, hi, hv⟩ := hused
  obtain ⟨n, hn, hin, _⟩ := odd_prime_tick_unique s hp hp2 hv
  have hnidx := newPrime_index s hn hp2
  have hle : 2*p ≤ frontier s t := by
    rw [← firstMultiple_frontier s hn hp2]
    exact frontier_monotone s (by omega)
  have hp0 := hp.pos
  omega

theorem tickAbove_card_le_primeCounting (s : GreedySeq) (t : ℕ) :
    (Clock.tickAbove s t spanTickValue).card ≤ Nat.primeCounting (frontier s t) := by
  classical
  let R := (frontier s t+1).primesBelow
  have hcard : R.card = Nat.primeCounting (frontier s t) :=
    Nat.primesBelow_card_eq_primeCounting' _
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun m : ℕ => m/3)
  · intro m hm
    obtain ⟨hodd, p, hp, hp2, hv⟩ := Finset.mem_filter.mp hm
    have hvalues := (Finset.mem_filter.mp hodd).1
    have hused := (Clock.mem_usedValues s t m).mp hvalues
    have hsmall := observed_tick_prime_lt_frontier s hp hp2 (by rwa [hv] at hused)
    apply Nat.mem_primesBelow.mpr
    simpa only [hv, Nat.mul_div_right p (by decide : 0 < 3)] using
      (show p < frontier s t+1 ∧ p.Prime from
      ⟨by omega, hp⟩)
  · intro m hm n hn heq
    obtain ⟨_, p, _, _, hp⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, q, _, _, hq⟩ := Finset.mem_filter.mp hn
    simp [hp, hq] at heq
    omega

theorem clock_abs_le_proved_counts (s : GreedySeq) (t : ℕ) :
    |(frontier s t : ℤ) - ((t+1 : ℕ) : ℤ)| ≤
      1 + 2 * (Nat.primeCounting (frontier s t) : ℤ) +
      ((Clock.holes s t).card : ℤ) + (earlyEvenCount s t : ℤ) +
      ((nonTickTop s t - frontier s t : ℕ) : ℤ) := by
  classical
  apply Clock.clock_abs_le_prime_and_span s t spanTickValue (nonTickTop s t)
    (tickAbove_card_le_primeCounting s t)
  intro m hm
  obtain ⟨hodd, hnt⟩ := Finset.mem_filter.mp hm
  have hvalues := (Finset.mem_filter.mp hodd).1
  obtain ⟨i, hi, hv⟩ := (Clock.mem_usedValues s t m).mp hvalues
  rw [← hv]
  exact nonTick_le_top s (by omega) (by rwa [hv])

end EKG
end

-- H  EKG.MissingComposites
section
namespace EKG
namespace MissingComposites

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
noncomputable def windowUps (s : GreedySeq) (h start stop : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico start stop).filter (fun i => s.a i < h ∧ h ≤ s.a (i+1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
noncomputable def windowDowns (s : GreedySeq) (h start stop : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico start stop).filter (fun i => h ≤ s.a i ∧ s.a (i+1) < h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window_balance (s : GreedySeq) (h start stop : ℕ) (hst : start ≤ stop) :
    (windowDowns s h start stop).card ≤ (windowUps s h start stop).card + 1 := by
  classical
  have hU : (windowUps s h start stop).card =
      upCount (fun n => s.a (start+n)) h (stop-start) := by
    rw [upCount_eq_card]
    symm
    apply Finset.card_bij (fun i _ => start+i)
    · intro i hi
      obtain ⟨hir, hlo, hhi⟩ := Finset.mem_filter.mp hi
      have hil := Finset.mem_range.mp hir
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        hlo, by simpa [Nat.add_assoc] using hhi⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hjr, hlo, hhi⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjl, hju⟩ := Finset.mem_Ico.mp hjr
      refine ⟨j-start, ?_, by omega⟩
      have he : start+(j-start) = j := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [he] using hlo, by simpa [← Nat.add_assoc, he] using hhi⟩
  have hD : (windowDowns s h start stop).card =
      downCount (fun n => s.a (start+n)) h (stop-start) := by
    rw [downCount_eq_card]
    symm
    apply Finset.card_bij (fun i _ => start+i)
    · intro i hi
      obtain ⟨hir, hlo, hhi⟩ := Finset.mem_filter.mp hi
      have hil := Finset.mem_range.mp hir
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        hlo, by simpa [Nat.add_assoc] using hhi⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hjr, hlo, hhi⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjl, hju⟩ := Finset.mem_Ico.mp hjr
      refine ⟨j-start, ?_, by omega⟩
      have he : start+(j-start) = j := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [he] using hlo, by simpa [← Nat.add_assoc, he] using hhi⟩
  rw [hU, hD]
  exact window_down_le_up_add_one s.a h start (stop-start)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem successor_lt_missing (s : GreedySeq) {i t h q : ℕ}
    (hit : i < t) (hh : 0 < h) (hfree : ¬ UsedBefore s.a (t+1) h)
    (hq : q.Prime) (hqa : q ∣ s.a i) (hqh : q ∣ h) : s.a (i+1) < h := by
  have hi : 1 ≤ i := by
    by_contra hn
    have hz : i = 0 := by omega
    rw [hz, s.seed_zero] at hqa
    exact hq.ne_one (Nat.dvd_one.mp hqa)
  have hlocal : ¬ UsedBefore s.a (i+1) h := by
    rintro ⟨j, hj, he⟩
    exact hfree ⟨j, by omega, he⟩
  have hle := s.minimal (i+1) (by omega) h hh hlocal
    (by simpa using (show SharedPrime (s.a i) h from ⟨q, hq, hqa, hqh⟩))
  have hne : s.a (i+1) ≠ h := fun he => hfree ⟨i+1, by omega, he⟩
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
noncomputable def forcedDowns (s : GreedySeq) (h q b t : ℕ) : Finset ℕ := by
  classical
  exact (windowDowns s h (b+1) t).filter (fun i => 2*q ∣ s.a i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem progression_card_le_forced (s : GreedySeq) {h q b t : ℕ}
    (hh : 0 < h) (hq : q.Prime) (hqh : q ∣ h)
    (hfree : ¬ UsedBefore s.a (t+1) h) (hearlier : frontier s b ≤ h) :
    (progressionIndices h (frontier s t) (2*q)).card ≤
      earlyEvenCount s b + (forcedDowns s h q b t).card + 1 := by
  classical
  let A := (((Finset.range (b+1)).image s.a).filter
    (fun w => 2 ∣ w ∧ frontier s b < w))
  let D := (forcedDowns s h q b t).image s.a
  have hc : (progressionIndices h (frontier s t) (2*q)).card ≤
      ((A ∪ D) ∪ {s.a t}).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => (2*q)*j)
    · intro j hj
      obtain ⟨hl, hu⟩ := progressionIndices_bounds (by have := hq.pos; omega) hj
      have hdiv : 2*q ∣ (2*q)*j := Nat.dvd_mul_right _ _
      have heven : 2 ∣ (2*q)*j := dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 q) j
      obtain ⟨i, hi, hval⟩ := smaller_even_used s (by omega) heven hu
      change s.a i = (2*q)*j at hval
      by_cases hib : i ≤ b
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨i, Finset.mem_range.mpr (by omega), hval⟩, heven, by dsimp; omega⟩))))
      · by_cases hit : i < t
        · apply Finset.mem_union.mpr
          left
          apply Finset.mem_union.mpr
          right
          apply Finset.mem_image.mpr
          refine ⟨i, Finset.mem_filter.mpr ⟨?_, by rwa [hval]⟩, hval⟩
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Ico.mpr ⟨by omega, hit⟩, by omega, ?_⟩
          apply successor_lt_missing s hit hh hfree hq _ hqh
          rw [hval]
          exact dvd_mul_of_dvd_left (Nat.dvd_mul_left q 2) j
        · have hieq : i = t := by omega
          subst i
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hval.symm))
    · intro i _ j _ heq
      dsimp at heq
      have := hq.pos
      nlinarith
  have hfirst := Finset.card_union_le (A ∪ D) {s.a t}
  have hsecond := Finset.card_union_le A D
  have himage : D.card ≤ (forcedDowns s h q b t).card := Finset.card_image_le
  have hA : A.card = earlyEvenCount s b := rfl
  have hone : ({s.a t} : Finset ℕ).card = 1 := Finset.card_singleton _
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem minFac_ge_three_of_missing (s : GreedySeq) {h t : ℕ}
    (hh : 1 < h) (hbelow : h < frontier s t)
    (hfree : ¬ UsedBefore s.a (t+1) h) : 3 ≤ h.minFac := by
  have hp := Nat.minFac_prime (by omega : h ≠ 1)
  have hodd : ¬ 2 ∣ h := fun hd => hfree (smaller_even_used s (by omega) hd hbelow)
  have hne : h.minFac ≠ 2 := by
    intro he
    exact hodd (he ▸ Nat.minFac_dvd h)
  have := hp.two_le
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prime_up_block (s : GreedySeq) (hpattern : PrimePatternForCounts s)
    {h i : ℕ} (hh : 15 ≤ h) (hp : (s.a i).Prime)
    (hcross : s.a i < h ∧ h ≤ s.a (i+1)) :
    3 ≤ i ∧ s.a (i-1) = 2*s.a i ∧ s.a (i+1) = 3*s.a i ∧
      frontier s (i-2) = 2*s.a i := by
  have hp2 : s.a i ≠ 2 := by
    intro he
    have hi1 : i = 1 := s.injective (he.trans s.seed_one.symm)
    have hv : s.a 2 = 4 := FiniteBase.first_thirteen s (by omega)
    rw [hi1, hv] at hcross
    omega
  obtain ⟨hi3, hnew⟩ := prime_occurrence_backlink s hp hp2 rfl
  have hfirst := hpattern (i-1) (s.a i) hnew hp2
  have htick := firstMultiple_next_three_of_twice s hnew hp2 hfirst
  have hbefore := firstMultiple_frontier_of_twice s hnew hp2 hfirst
  have he1 : i-1+2 = i+1 := by omega
  have he2 : i-1-1 = i-2 := by omega
  exact ⟨hi3, hfirst, by rwa [he1] at htick, by rwa [he2] at hbefore⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem forced_downs_card_le (s : GreedySeq) (hpattern : PrimePatternForCounts s)
    {h b t : ℕ} (hh : 15 ≤ h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h)
    (hbt : b+1 ≤ t) (hstart : h < frontier s (b+1)) :
    (forcedDowns s h h.minFac b t).card ≤ Nat.primeCounting (Nat.sqrt h) + 2 := by
  classical
  let U := windowUps s h (b+1) t
  let D := windowDowns s h (b+1) t
  let F := forcedDowns s h h.minFac b t
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let P := U.filter (fun i => (s.a i).Prime)
  let T := P.filter (fun i => b+3 ≤ i)
  let Q := P.filter (fun i => ¬ b+3 ≤ i)
  let J := T.image (fun i => i-1)
  have hq := Nat.minFac_prime (by omega : h ≠ 1)
  have hq3 := minFac_ge_three_of_missing s (by omega) hbelow hfree
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < h) hnp
  have hblock : ∀ i ∈ P, 3 ≤ i ∧ s.a (i-1) = 2*s.a i ∧
      s.a (i+1) = 3*s.a i ∧ frontier s (i-2) = 2*s.a i := by
    intro i hi
    obtain ⟨hui, hp⟩ := Finset.mem_filter.mp hi
    exact prime_up_block s hpattern hh hp (Finset.mem_filter.mp hui).2
  have hJD : J ⊆ D := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hip, hib⟩ := Finset.mem_filter.mp hi
    have hb := hblock i hip
    have hir := Finset.mem_Ico.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hip).1).1
    have hhigh := hstart.trans_le (frontier_monotone s (show b+1 ≤ i-2 by omega))
    rw [hb.2.2.2] at hhigh
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [hb.2.1]
      omega
    · have he : i-1+1 = i := by omega
      rw [he]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hip).1).2.1
  have hdis : Disjoint F J := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
    have hip := (Finset.mem_filter.mp hi).1
    have hb := hblock i hip
    have hdiv := (Finset.mem_filter.mp hj).2
    rw [hb.2.1] at hdiv
    have hqp : h.minFac ∣ s.a i := Nat.dvd_of_mul_dvd_mul_left (by omega) hdiv
    have hprime := (Finset.mem_filter.mp hip).2
    have heq : h.minFac = s.a i := ((hprime.dvd_iff_eq hq.ne_one).mp hqp).symm
    have hu := (Finset.mem_filter.mp (Finset.mem_filter.mp hip).1).2.2
    rw [hb.2.2.1, ← heq] at hu
    have hne : h ≠ 3*h.minFac := by
      intro he
      apply hfree
      have hit := (Finset.mem_Ico.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hip).1).1).2
      exact ⟨i+1, by omega, hb.2.2.1.trans (by rw [← heq]; exact he.symm)⟩
    have hlt : h < 3*h.minFac := by omega
    nlinarith
  have hJcard : J.card = T.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    dsimp at he
    have hi3 := (hblock i (Finset.mem_filter.mp hi).1).1
    have hj3 := (hblock j (Finset.mem_filter.mp hj).1).1
    omega
  have hdown : F.card + T.card ≤ D.card := by
    rw [← hJcard, ← Finset.card_union_of_disjoint hdis]
    apply Finset.card_le_card
    exact Finset.union_subset (Finset.filter_subset _ _) hJD
  have hQ : Q.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hip, hib⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjp, hjb⟩ := Finset.mem_filter.mp hj
    have hir := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hip).1).1
    have hjr := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hjp).1).1
    have hnotnext : ∀ k ∈ P, ¬ (s.a (k+1)).Prime := by
      intro k hk hpk
      have hb := hblock k hk
      rw [hb.2.2.1] at hpk
      have hd : 3 ∣ 3*s.a k := Nat.dvd_mul_right _ _
      have he := (hpk.dvd_iff_eq (by omega : 3 ≠ 1)).mp hd
      have hp0 := (Finset.mem_filter.mp hk).2.two_le
      omega
    by_contra hne
    have hcases : j = i+1 ∨ i = j+1 := by omega
    rcases hcases with he | he
    · exact hnotnext i hip (he ▸ (Finset.mem_filter.mp hjp).2)
    · exact hnotnext j hjp (he ▸ (Finset.mem_filter.mp hip).2)
  have hC : C.card ≤ Nat.primeCounting (Nat.sqrt h) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      obtain ⟨hui, hnp'⟩ := Finset.mem_filter.mp hi
      have hi1 : 1 < s.a i := by
        have hp := s.positive i
        have hir := (Finset.mem_Ico.mp (Finset.mem_filter.mp hui).1).1
        have hne : s.a i ≠ 1 := by
          intro he
          have := s.injective (he.trans s.seed_zero.symm)
          omega
        omega
      exact ⟨hi1, hnp'⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hUC : P.card + C.card = U.card := Finset.card_filter_add_card_filter_not _
  have hPT : T.card + Q.card = P.card := Finset.card_filter_add_card_filter_not _
  have hbalance := window_balance s h (b+1) t hbt
  change D.card ≤ U.card + 1 at hbalance
  change F.card ≤ Nat.primeCounting (Nat.sqrt h) + 2
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem hole_span (s : GreedySeq) (hpattern : PrimePatternForCounts s)
    {h b t K : ℕ} (hh : 15 ≤ h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h)
    (hbt : b+1 ≤ t) (hearlier : frontier s b ≤ h)
    (hstart : h < frontier s (b+1)) (hK : earlyEvenCount s b ≤ K) :
    frontier s t - h ≤ 2*h.minFac*(Nat.primeCounting (Nat.sqrt h)+K+4) := by
  have hf := forced_downs_card_le s hpattern hh hnp hbelow hfree hbt hstart
  have hp := Nat.minFac_prime (by omega : h ≠ 1)
  have hc := progression_card_le_forced s (by omega : 0 < h) hp
    (Nat.minFac_dvd h) hfree hearlier
  have hc' : (progressionIndices h (frontier s t) (2*h.minFac)).card ≤
      Nat.primeCounting (Nat.sqrt h)+K+3 := by omega
  have hs : frontier s t ≤ h + 2*h.minFac*(Nat.primeCounting (Nat.sqrt h)+K+4) := by
    simpa only [Nat.add_assoc] using
      (progression_span_le (by have := hp.pos; omega) hc')
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem first_passage (s : GreedySeq) {h t : ℕ} (hh : 15 ≤ h)
    (hbelow : h < frontier s t) :
    ∃ b, b+1 ≤ t ∧ frontier s b ≤ h ∧ h < frontier s (b+1) := by
  classical
  let hex : ∃ r, h < frontier s r := ⟨t, hbelow⟩
  let r := Nat.find hex
  have hr : h < frontier s r := Nat.find_spec hex
  have hrt : r ≤ t := Nat.find_min' hex hbelow
  have hr0 : 0 < r := by
    by_contra hn
    have he : r = 0 := by omega
    have hz : frontier s 0 = 2 := FiniteBase.frontier_eq s (by omega)
    rw [he, hz] at hr
    omega
  have hprev : frontier s (r-1) ≤ h := by
    have hn := Nat.find_min hex (show r-1 < r by omega)
    omega
  exact ⟨r-1, by omega, hprev, by simpa [show r-1+1 = r by omega] using hr⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem geometric_bound_of_pattern_and_bootstrap (s : GreedySeq)
    (hpattern : PrimePatternForCounts s)
    (hEE : ∀ u, earlyEvenCount s u ≤
      12*Nat.primeCounting (Nat.sqrt (frontier s u))+720)
    {h t : ℕ} (hh : 15 ≤ h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h) :
    frontier s t - h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724) := by
  obtain ⟨b, hbt, hearlier, hstart⟩ := first_passage s hh hbelow
  have hmono := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hearlier)
  have hK : earlyEvenCount s b ≤ 12*Nat.primeCounting (Nat.sqrt h)+720 := by
    have hb := hEE b
    omega
  have hs := hole_span s hpattern hh hnp hbelow hfree hbt hearlier hstart hK
  have he : Nat.primeCounting (Nat.sqrt h) +
      (12*Nat.primeCounting (Nat.sqrt h)+720) + 4 =
      13*Nat.primeCounting (Nat.sqrt h)+724 := by omega
  rw [he] at hs
  exact hs

end MissingComposites

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem GreedySeq.missing_composite_bound (s : GreedySeq) {h t : ℕ}
    (hh : 15 ≤ h) (hnp : ¬ h.Prime) (hbelow : h < frontier s t)
    (hfree : ¬ UsedBefore s.a (t+1) h) :
    frontier s t - h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724) :=
  MissingComposites.geometric_bound_of_pattern_and_bootstrap s
    (primeIntroductionPattern s) (early_even_bound s) hh hnp hbelow hfree

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem actualA_missing_composite_bound {h t : ℕ}
    (hh : 15 ≤ h) (hnp : ¬ h.Prime) (hbelow : h < frontier canonical t)
    (hfree : ¬ UsedBefore actualA (t+1) h) :
    frontier canonical t - h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724) :=
  canonical.missing_composite_bound hh hnp hbelow hfree

end EKG
end

-- H  EKG.HoleCounting
section
namespace EKG
namespace HoleCounting

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem odd_multiple_rank_injective {s x y : ℕ} (hs : 0 < s)
    (hx : s ∣ x) (hy : s ∣ y) (hxo : ¬ 2 ∣ x) (hyo : ¬ 2 ∣ y)
    (heq : x/(2*s) = y/(2*s)) : x = y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hko : ¬ 2 ∣ k := by
    intro hd
    apply hxo
    rw [hk]
    exact dvd_mul_of_dvd_right hd s
  have hlo : ¬ 2 ∣ l := by
    intro hd
    apply hyo
    rw [hl]
    exact dvd_mul_of_dvd_right hd s
  have hkm : k % 2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hko
    omega
  have hlm : l % 2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hlo
    omega
  have hkd : (s*k)/(2*s) = k/2 := by
    rw [Nat.mul_comm 2 s, Nat.mul_div_mul_left _ _ hs]
  have hld : (s*l)/(2*s) = l/2 := by
    rw [Nat.mul_comm 2 s, Nat.mul_div_mul_left _ _ hs]
  rw [hk, hl, hkd, hld] at heq
  have hkl : k = l := by omega
  rw [hk, hl, hkl]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem odd_multiple_window_card_le (S : Finset ℕ) {e s M : ℕ} (hs : 0 < s)
    (hS : ∀ x ∈ S, s ∣ x ∧ ¬ 2 ∣ x ∧ x < e ∧ e-x ≤ 2*s*M) :
    S.card ≤ M+1 := by
  classical
  let d := 2*s
  have hd : 0 < d := by dsimp [d]; omega
  let R := Finset.Icc (e/d-M) (e/d)
  have hc : S.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn (fun x => x/d)
    · intro x hx
      obtain ⟨_, _, hxe, hspan⟩ := hS x hx
      have hupper : x/d ≤ e/d := Nat.div_le_div_right hxe.le
      have hspan' : e ≤ x+d*M := by dsimp [d]; omega
      have hlo : e/d ≤ x/d+M := by
        have hdiv : e/d ≤ (x+d*M)/d := Nat.div_le_div_right hspan'
        simpa [Nat.add_mul_div_left _ _ hd] using hdiv
      exact Finset.mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr hlo, hupper⟩
    · intro x hx y hy heq
      have hx' := hS x hx
      have hy' := hS y hy
      exact odd_multiple_rank_injective hs hx'.1 hy'.1 hx'.2.1 hy'.2.1 heq
  have hR : R.card ≤ M+1 := by
    simp only [R, Nat.card_Icc]
    omega
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem card_le_primeCounting_mul (S : Finset ℕ) {e M : ℕ}
    (hS : ∀ h ∈ S, 1 < h ∧ ¬ h.Prime ∧ ¬ 2 ∣ h ∧ h < e ∧
      e-h ≤ 2*h.minFac*M) :
    S.card ≤ Nat.primeCounting (Nat.sqrt e)*(M+1) := by
  classical
  let P := (Nat.sqrt e+1).primesBelow
  have hlabels : ∀ h ∈ S, h.minFac ∈ P := by
    intro h hh
    have hspec := hS h hh
    have hp := Nat.minFac_prime (by omega : h ≠ 1)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < h) hspec.2.1
    have hroot : h.minFac ≤ Nat.sqrt e := Nat.le_sqrt'.mpr (by omega)
    exact Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
  have hfiber : ∀ s ∈ P, (S.filter (fun h => h.minFac = s)).card ≤ M+1 := by
    intro s hs
    have hp := (Nat.mem_primesBelow.mp hs).2
    apply odd_multiple_window_card_le _ hp.pos
    intro h hh
    obtain ⟨hmem, hfac⟩ := Finset.mem_filter.mp hh
    have hspec := hS h hmem
    refine ⟨by rw [← hfac]; exact Nat.minFac_dvd h,
      hspec.2.2.1, hspec.2.2.2.1, ?_⟩
    simpa [hfac] using hspec.2.2.2.2
  have hcard : S.card = ∑ s ∈ P, (S.filter (fun h => h.minFac = s)).card :=
    Finset.card_eq_sum_card_fiberwise hlabels
  have hsum : (∑ s ∈ P, (S.filter (fun h => h.minFac = s)).card) ≤
      P.card*(M+1) := by
    calc
      _ ≤ ∑ _s ∈ P, (M+1) := Finset.sum_le_sum hfiber
      _ = _ := by simp
  have hP : P.card = Nat.primeCounting (Nat.sqrt e) :=
    Nat.primesBelow_card_eq_primeCounting' _
  rw [hcard, ← hP]
  exact hsum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
noncomputable def holesBelow (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 (frontier s t)).filter
    (fun h => ¬ h.Prime ∧ ¬ UsedBefore s.a (t+1) h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem holesBelow_spec (s : GreedySeq) {h t : ℕ} (hh : h ∈ holesBelow s t) :
    1 < h ∧ ¬ h.Prime ∧ ¬ 2 ∣ h ∧ h < frontier s t ∧
      ¬ UsedBefore s.a (t+1) h := by
  classical
  obtain ⟨hinterval, hnp, hfree⟩ := Finset.mem_filter.mp hh
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hinterval
  have hne1 : h ≠ 1 := by
    intro he
    exact hfree ⟨0, by omega, s.seed_zero.trans he.symm⟩
  exact ⟨by omega, hnp, fun hd => hfree (smaller_even_used s (by omega) hd hu), hu, hfree⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem missing_composite_ge_fifteen (s : GreedySeq) {h t : ℕ}
    (ht : 8 ≤ t) (hh : 1 < h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h) : 15 ≤ h := by
  have hodd : ¬ 2 ∣ h := fun hd => hfree (smaller_even_used s (by omega) hd hbelow)
  by_contra hn
  have hsmall : h ≤ 14 := by omega
  have hchecked : ∀ k : Fin 15, 1 < k.val → ¬ k.val.Prime → ¬ 2 ∣ k.val → k.val = 9 := by
    decide
  have h9 : h = 9 := hchecked ⟨h, by omega⟩ hh hnp hodd
  subst h
  exact hfree ⟨5, by omega, FiniteBase.first_thirteen s (n := 5) (by omega)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem holesBelow_card_of_geometric_bound (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t)
    (hgeom : ∀ h, 15 ≤ h → ¬ h.Prime → h < frontier s t →
      ¬ UsedBefore s.a (t+1) h → frontier s t-h ≤
        2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724)) :
    (holesBelow s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier s t))+725) := by
  apply card_le_primeCounting_mul (M := 13*Nat.primeCounting (Nat.sqrt (frontier s t))+724)
  intro h hh
  have hspec := holesBelow_spec s hh
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, ?_⟩
  have h15 := missing_composite_ge_fifteen s ht hspec.1 hspec.2.1
    hspec.2.2.2.1 hspec.2.2.2.2
  have hs := hgeom h h15 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2
  have hm := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hspec.2.2.2.1.le)
  exact hs.trans (Nat.mul_le_mul_left (2*h.minFac) (by omega))

end HoleCounting

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem GreedySeq.missing_composites_card_bound (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    (HoleCounting.holesBelow s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier s t))+725) :=
  HoleCounting.holesBelow_card_of_geometric_bound s ht
    (fun _ hh hnp hbelow hfree => s.missing_composite_bound hh hnp hbelow hfree)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem HoleCounting.holesBelow_eq_clock_holes (s : GreedySeq) (t : ℕ) :
    HoleCounting.holesBelow s t = Clock.holes s t := by
  classical
  ext h
  simp only [HoleCounting.holesBelow, Clock.holes, Clock.missingBelow,
    Finset.mem_filter, Finset.mem_sdiff, Clock.mem_usedValues]
  tauto

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem Clock.holes_card_bound (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    (Clock.holes s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier s t))+725) := by
  rw [← HoleCounting.holesBelow_eq_clock_holes]
  exact s.missing_composites_card_bound ht

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem actualA_holes_card_bound {t : ℕ} (ht : 8 ≤ t) :
    (Clock.holes canonical t).card ≤ Nat.primeCounting (Nat.sqrt (frontier canonical t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier canonical t))+725) :=
  Clock.holes_card_bound canonical ht

end EKG
end

-- H  EKG.ClockRates
section
namespace EKG

open Real Filter Asymptotics
open scoped Topology

theorem sqrtLogRate_le_logRate {x : ℝ} (hx : 1 < x) :
    sqrtLogRate x ≤ logRate x := by
  unfold sqrtLogRate logRate
  apply div_le_div_of_nonneg_right ?_ (Real.log_pos hx).le
  apply Real.sqrt_le_left (by linarith) |>.mpr
  nlinarith

theorem nat_sub_cast_le_of_difference_bound {a b : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (h : (a : ℝ) - (b : ℝ) ≤ D) :
    ((a-b : ℕ) : ℝ) ≤ D := by
  by_cases hab : b ≤ a
  · rwa [Nat.cast_sub hab]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    exact hD

theorem frontier_error_isBigO_of_count_bounds (s : GreedySeq)
    (hClock : ∀ᶠ t : ℕ in atTop,
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
        1 + 2 * (Nat.primeCounting (frontier s t) : ℝ) +
        ((Clock.holes s t).card : ℝ) + (earlyEvenCount s t : ℝ) +
        ((nonTickTop s t-frontier s t : ℕ) : ℝ))
    (hHole : ∀ᶠ t : ℕ in atTop,
      (Clock.holes s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) *
        (13 * Nat.primeCounting (Nat.sqrt (frontier s t)) + 725))
    (hEarly : ∀ᶠ t : ℕ in atTop,
      ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤ 793 * sqrtLogRate (frontier s t))
    (hTop : ∀ᶠ t : ℕ in atTop,
      (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
        (4 * 793^2 + 2 * 793 : ℝ) * logRate (frontier s t)) :
    (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t)) := by
  have hf : Tendsto (fun t => (frontier s t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  apply IsBigO.of_bound (2522600 : ℝ)
  filter_upwards [hClock, hHole, hEarly, hTop,
    hf.eventually eventually_realPrimeCount_le,
    hf.eventually eventually_holes_majorant_le,
    hf.eventually eventually_one_le_sqrtLogRate,
    hf.eventually (eventually_gt_atTop (1 : ℝ)),
    (Real.tendsto_log_atTop.comp hf).eventually (eventually_ge_atTop (1 : ℝ))]
    with t hclock hhole hearly htop hprime hholes hunit hx hlog
  change 1 ≤ Real.log (frontier s t : ℝ) at hlog
  have hr := logRate_nonneg hx
  have hs := sqrtLogRate_le_logRate hx
  have h1 : 1 ≤ logRate (frontier s t) := hunit.trans hs
  have hpi : (Nat.primeCounting (frontier s t) : ℝ) ≤
      3 * logRate (frontier s t) := by
    simpa only [realPrimeCount, Nat.floor_natCast] using hprime
  have hhole' : ((Clock.holes s t).card : ℝ) ≤
      4818 * logRate (frontier s t) := by
    have hc : ((Clock.holes s t).card : ℝ) ≤
        sqrtPrimeCount (frontier s t) * (13 * sqrtPrimeCount (frontier s t) + 725) := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr hhole
      push_cast at hcast
      simpa only [primeCounting_sqrt_nat_eq] using hcast
    have hsmall := logSqRate_le_logRate (show 0 ≤ (frontier s t : ℝ) by positivity) hlog
    exact hc.trans (hholes.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num)))
  have hearly' : (earlyEvenCount s t : ℝ) ≤ 793 * logRate (frontier s t) := by
    have hle : (earlyEvenCount s t : ℝ) ≤ ((earlyEvenCount s t+1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_add_right (earlyEvenCount s t) 1)
    exact (hle.trans hearly).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hspan : ((nonTickTop s t-frontier s t : ℕ) : ℝ) ≤
      (4 * 793^2 + 2 * 793 : ℝ) * logRate (frontier s t) :=
    nat_sub_cast_le_of_difference_bound (mul_nonneg (by norm_num) hr) htop
  have hb : |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
      2522600 * logRate (frontier s t) := by
    calc
      _ ≤ _ := hclock
      _ ≤ _ := by nlinarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hb

theorem frontier_clock_rate_of_frontier_error (s : GreedySeq)
    (herr : (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
        C * ((t+1 : ℕ) : ℝ) / Real.log ((t+1 : ℕ) : ℝ) := by
  have hf : Tendsto (fun t => (frontier s t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  have h := (logRate_error_transfer hf herr).2
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb.bound, eventually_ge_atTop (1 : ℕ)] with t ht ht1
  have htime : (1 : ℝ) < ((t+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < t+1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (logRate_nonneg htime)] at ht
  simpa only [logRate, mul_div_assoc] using ht

theorem frontier_clock_finite_bound_of_frontier_error (s : GreedySeq)
    (herr : (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤ C * logRate ((t+1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, hb⟩ := frontier_clock_rate_of_frontier_error s herr
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  refine ⟨C, hC, N, fun t ht => ?_⟩
  simpa only [logRate, mul_div_assoc] using hN t ht

theorem eventually_frontier_comparable_of_frontier_error (s : GreedySeq)
    (herr : (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t))) :
    ∀ᶠ t : ℕ in atTop, ((t+1 : ℕ) : ℝ) / 2 ≤ (frontier s t : ℝ) ∧
      (frontier s t : ℝ) ≤ 2 * ((t+1 : ℕ) : ℝ) :=
  eventually_comparable_of_logRate_error
    (tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)) herr

theorem frontier_error_isBigO_of_hole_bound (s : GreedySeq)
    (hHole : ∀ᶠ t : ℕ in atTop,
      (Clock.holes s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) *
        (13 * Nat.primeCounting (Nat.sqrt (frontier s t)) + 725)) :
    (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t)) := by
  apply frontier_error_isBigO_of_count_bounds s ?_ hHole
    (eventually_early_count_bound s) (eventually_nonTickTop_log_span s)
  exact Filter.Eventually.of_forall (fun t => by
    exact_mod_cast clock_abs_le_proved_counts s t)

theorem frontier_error_isBigO (s : GreedySeq) :
    (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t)) := by
  apply frontier_error_isBigO_of_hole_bound s
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with t ht
  exact Clock.holes_card_bound s ht

theorem frontier_clock_rate (s : GreedySeq) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤ C * logRate ((t+1 : ℕ) : ℝ) :=
  frontier_clock_finite_bound_of_frontier_error s (frontier_error_isBigO s)

theorem eventually_frontier_clock_rate (s : GreedySeq) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
        C * ((t+1 : ℕ) : ℝ) / Real.log ((t+1 : ℕ) : ℝ) :=
  frontier_clock_rate_of_frontier_error s (frontier_error_isBigO s)

theorem eventually_frontier_comparable (s : GreedySeq) :
    ∀ᶠ t : ℕ in atTop, ((t+1 : ℕ) : ℝ) / 2 ≤ (frontier s t : ℝ) ∧
      (frontier s t : ℝ) ≤ 2 * ((t+1 : ℕ) : ℝ) :=
  eventually_frontier_comparable_of_frontier_error s (frontier_error_isBigO s)

theorem actual_frontier_clock_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      |(frontier canonical t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
        C * logRate ((t+1 : ℕ) : ℝ) := frontier_clock_rate canonical

end EKG
end

-- H  EKG.SmoothedPositions
section
namespace EKG

theorem smoothValue_of_prime {p : ℕ} (hp : p.Prime) : smoothValue p = 2*p := by
  simp only [smoothValue, ite_eq_left hp]

theorem smoothValue_of_three_mul_prime {p : ℕ} (hp : p.Prime) :
    smoothValue (3*p) = 2*p := by
  have hp2 := hp.two_le
  have hnot : ¬ (3*p).Prime := Nat.not_prime_of_dvd_of_lt
    (Nat.dvd_mul_right 3 p) (by omega : 2 ≤ 3) (by omega : 3 < 3*p)
  have hdiv : 3*p/3 = p := Nat.mul_div_cancel_left p (by omega)
  simp only [smoothValue, ite_eq_right hnot, hdiv, hp, and_self, if_true]

theorem smoothValue_of_ordinary {m : ℕ} (hprime : ¬ m.Prime)
    (htick : ¬ spanTickValue m) (hsix : m ≠ 6) : smoothValue m = m := by
  have htriple : ¬ ((m/3).Prime ∧ m = 3*(m/3)) := by
    rintro ⟨hp, he⟩
    have hp2 : m/3 ≠ 2 := by
      intro htwo
      rw [htwo] at he
      exact hsix he
    exact htick ⟨m/3, hp, hp2, he⟩
  simp only [smoothValue, ite_eq_right hprime, ite_eq_right htriple]

theorem GreedySeq.smoothed_odd_prime_frontier (s : GreedySeq) {n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hvalue : s.a n = p) :
    3 ≤ n ∧ smoothValue (s.a n) = 2*p ∧ frontier s (n-2) = 2*p := by
  have hb := prime_occurrence_block s hp hp2 hvalue
  exact ⟨hb.1, by rw [hvalue]; exact smoothValue_of_prime hp, hb.2.2.2⟩

theorem GreedySeq.smoothed_tick_frontier (s : GreedySeq) {n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hvalue : s.a n = 3*p) :
    4 ≤ n ∧ smoothValue (s.a n) = 2*p ∧ frontier s (n-3) = 2*p := by
  obtain ⟨i, hnew, hn, _⟩ := odd_prime_tick_unique s hp hp2 hvalue
  have hi := newPrime_index s hnew hp2
  have hindex : n-3 = i-1 := by omega
  have hf := firstMultiple_frontier s hnew hp2
  rw [← hindex] at hf
  exact ⟨by omega, by rw [hvalue]; exact smoothValue_of_three_mul_prime hp, hf⟩

theorem GreedySeq.smoothed_small_prefix (s : GreedySeq) {n : ℕ}
    (hn : 1 ≤ n) (hn3 : n ≤ 3) : smoothValue (s.a n) = frontier s 1 := by
  have hf : frontier s 1 = 4 := by
    simpa [FiniteBase.frontierValue] using
      (FiniteBase.frontier_eq s (t := 1) (by omega))
  rw [hf]
  have hvalue := FiniteBase.first_thirteen s (n := n) (by omega)
  have hc : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with hc | hc | hc <;> subst n
  all_goals rw [hvalue]
  all_goals change smoothValue _ = 4
  all_goals decide

theorem GreedySeq.smoothed_two_exception (s : GreedySeq) {n : ℕ}
    (hvalue : s.a n = 2) :
    n = 1 ∧ smoothValue (s.a n) = 4 ∧ smoothValue (s.a n) = frontier s n := by
  have hn : n = 1 := s.injective (hvalue.trans s.seed_one.symm)
  refine ⟨hn, by rw [hvalue]; exact smoothValue_of_prime Nat.prime_two, ?_⟩
  rw [hn]
  exact s.smoothed_small_prefix (by omega) (by omega)

theorem GreedySeq.smoothed_six_exception (s : GreedySeq) {n : ℕ}
    (hvalue : s.a n = 6) :
    n = 3 ∧ smoothValue (s.a n) = 4 ∧
      smoothValue (s.a n) = frontier s (n-2) := by
  have hsix : s.a 3 = 6 := by
    simpa [FiniteBase.value] using (FiniteBase.first_thirteen s (n := 3) (by omega))
  have hn : n = 3 := s.injective (hvalue.trans hsix.symm)
  refine ⟨hn, ?_, ?_⟩
  · rw [hvalue]
    exact smoothValue_of_three_mul_prime Nat.prime_two
  · rw [hn]
    exact s.smoothed_small_prefix (by omega) (by omega)

theorem GreedySeq.smoothed_position_cases (s : GreedySeq) {n : ℕ} (hn : 4 ≤ n) :
    (1 < s.a n ∧ ¬ (s.a n).Prime ∧ ¬ spanTickValue (s.a n) ∧
      smoothValue (s.a n) = s.a n) ∨
    (smoothValue (s.a n) = frontier s (n-2) ∨
      smoothValue (s.a n) = frontier s (n-3)) := by
  by_cases hp : (s.a n).Prime
  · have hp2 : s.a n ≠ 2 := by
      intro htwo
      have hindex := s.injective (htwo.trans s.seed_one.symm)
      omega
    have hb := s.smoothed_odd_prime_frontier hp hp2 rfl
    exact Or.inr (Or.inl (hb.2.1.trans hb.2.2.symm))
  · by_cases htick : spanTickValue (s.a n)
    · obtain ⟨p, hp, hp2, heq⟩ := htick
      have hb := s.smoothed_tick_frontier hp hp2 heq
      exact Or.inr (Or.inr (hb.2.1.trans hb.2.2.symm))
    · have hsix : s.a n ≠ 6 := by
        intro heq
        have hi := (s.smoothed_six_exception heq).1
        omega
      have hone : s.a n ≠ 1 := by
        intro heq
        have hi := s.injective (heq.trans s.seed_zero.symm)
        omega
      exact Or.inl ⟨by have := s.positive n; omega, hp, htick,
        smoothValue_of_ordinary hp htick hsix⟩

theorem GreedySeq.smoothed_nearby_position (s : GreedySeq) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ n-k ≤ 3 ∧
      ((k = n ∧ 1 < s.a n ∧ ¬ (s.a n).Prime ∧ ¬ spanTickValue (s.a n) ∧
        smoothValue (s.a n) = s.a n) ∨ smoothValue (s.a n) = frontier s k) := by
  by_cases hn4 : 4 ≤ n
  · rcases s.smoothed_position_cases hn4 with hordinary | hfrontier
    · exact ⟨n, le_rfl, by omega, Or.inl ⟨rfl, hordinary⟩⟩
    · rcases hfrontier with htwo | hthree
      · exact ⟨n-2, by omega, by omega, Or.inr htwo⟩
      · exact ⟨n-3, by omega, by omega, Or.inr hthree⟩
  · exact ⟨1, hn, by omega, Or.inr (s.smoothed_small_prefix hn (by omega))⟩

theorem actualA_smoothed_position_cases {n : ℕ} (hn : 4 ≤ n) :
    (1 < actualA n ∧ ¬ (actualA n).Prime ∧ ¬ spanTickValue (actualA n) ∧
      smoothValue (actualA n) = actualA n) ∨
    (smoothValue (actualA n) = frontier canonical (n-2) ∨
      smoothValue (actualA n) = frontier canonical (n-3)) :=
  canonical.smoothed_position_cases hn

theorem actualA_smoothed_nearby_position {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ n-k ≤ 3 ∧
      ((k = n ∧ 1 < actualA n ∧ ¬ (actualA n).Prime ∧ ¬ spanTickValue (actualA n) ∧
        smoothValue (actualA n) = actualA n) ∨
        smoothValue (actualA n) = frontier canonical k) :=
  canonical.smoothed_nearby_position hn

theorem actualA_smoothed_zero : smoothValue (actualA 0) = 1 := by
  rw [actualA_zero]
  decide

end EKG
end

-- H  EKG.RateAssembly
section
namespace EKG

theorem smoothed_error_of_local_bounds (s : GreedySeq) {n : ℕ} (hn : 4 ≤ n)
    {R A B C : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hclock : ∀ k, k ≤ n → n-k ≤ 3 →
      |(frontier s k : ℝ) - ((k+1 : ℕ) : ℝ)| ≤ C*R)
    (hupper : (nonTickTop s n : ℝ) - (frontier s n : ℝ) ≤ A*R)
    (hlower : 1 < s.a n → ¬ (s.a n).Prime →
      (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤ B*R) :
    |(smoothValue (s.a n) : ℝ) - ((n+1 : ℕ) : ℝ)| ≤ (A+B+C+3)*R := by
  have hAR := mul_nonneg hA (show 0 ≤ R by linarith)
  have hBR := mul_nonneg hB (show 0 ≤ R by linarith)
  have hCR := mul_nonneg hC (show 0 ≤ R by linarith)
  rcases s.smoothed_position_cases hn with hordinary | hfrontier
  · obtain ⟨hbig, hcomp, hnt, hsmooth⟩ := hordinary
    rw [hsmooth]
    have hup := abs_le.mp (hclock n le_rfl (by omega))
    have hlo := abs_le.mp (hclock (n-1) (by omega) (by omega))
    have hr : n-1+1 = n := by omega
    rw [hr] at hlo
    have hlow := hlower hbig hcomp
    have htop : (s.a n : ℝ) ≤ (nonTickTop s n : ℝ) := by
      exact_mod_cast nonTick_le_top s (i := n) le_rfl hnt
    have hsucc : ((n+1 : ℕ) : ℝ) = (n : ℝ)+1 := by simp
    apply abs_le.mpr
    constructor <;> nlinarith
  · have hfront : ∃ k, k ≤ n ∧ n-k ≤ 3 ∧ smoothValue (s.a n) = frontier s k := by
      rcases hfrontier with htwo | hthree
      · exact ⟨n-2, by omega, by omega, htwo⟩
      · exact ⟨n-3, by omega, by omega, hthree⟩
    obtain ⟨k, hkn, hdist, heq⟩ := hfront
    have hc := abs_le.mp (hclock k hkn hdist)
    have hdistNat : n ≤ k+3 := by omega
    have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hdist' : (n : ℝ) ≤ (k : ℝ)+3 := by exact_mod_cast hdistNat
    rw [heq]
    have hn' : ((n+1 : ℕ) : ℝ) = (n : ℝ)+1 := by simp
    have hk' : ((k+1 : ℕ) : ℝ) = (k : ℝ)+1 := by simp
    rw [hk'] at hc
    apply abs_le.mpr
    constructor <;> nlinarith

theorem logRate_le_of_quarter_comparable {e t : ℝ} (ht : 0 < t)
    (he : t/4 ≤ e) (he' : e ≤ 2*t)
    (hl : 2*Real.log 4 ≤ Real.log t) : logRate e ≤ 4*logRate t := by
  have he0 : 0 < e := by linarith
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlt : 0 < Real.log t := by linarith
  have hle : Real.log t/2 ≤ Real.log e := by
    have h := Real.log_le_log (show 0 < t/4 by positivity) he
    rw [Real.log_div (ne_of_gt ht) (by norm_num)] at h
    linarith
  unfold logRate
  calc
    _ ≤ (2*t)/Real.log e := div_le_div_of_nonneg_right he' (by linarith)
    _ ≤ (2*t)/(Real.log t/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    _ = 4*(t/Real.log t) := by ring

end EKG
end

-- H  EKG.OrdinaryPositions
section
namespace EKG

theorem composite_lower_of_geometric_hole_bound {h e : ℕ}
    (hh : 1 < h) (hnp : ¬ h.Prime) (hbelow : h < e)
    (hgap : e-h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724)) :
    e ≤ h + 2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724) := by
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < h) hnp
  have hfac : h.minFac ≤ Nat.sqrt e := Nat.le_sqrt'.mpr (hsq.trans hbelow.le)
  have hpi := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hbelow.le)
  have hcoefficient : 13*Nat.primeCounting (Nat.sqrt h)+724 ≤
      13*Nat.primeCounting (Nat.sqrt e)+724 := by omega
  have hproduct := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hfac) hcoefficient
  have hgap' := hgap.trans hproduct
  omega

theorem real_lower_of_nat_position_bound {h e : ℕ}
    (hbound : e ≤ h + 2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724)) :
    (e : ℝ) - (h : ℝ) ≤ positionHoleMajorant (e : ℝ) := by
  have hcast : (e : ℝ) ≤ (h : ℝ) +
      ((2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724) : ℕ) : ℝ) := by
    exact_mod_cast hbound
  have hmajorant := positionHoleMajorant_nat_le e
  linarith

theorem truncated_lower_of_nat_position_bound {h e : ℕ}
    (hbound : e ≤ h + 2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724)) :
    ((e-h : ℕ) : ℝ) ≤ positionHoleMajorant (e : ℝ) := by
  have hgap : e-h ≤ 2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724) := by omega
  have hcast : ((e-h : ℕ) : ℝ) ≤
      ((2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724) : ℕ) : ℝ) := by
    exact_mod_cast hgap
  exact hcast.trans (positionHoleMajorant_nat_le e)

theorem GreedySeq.composite_position_lower (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime) :
    frontier s (n-1) ≤ s.a n +
      2*Nat.sqrt (frontier s (n-1))*
        (13*Nat.primeCounting (Nat.sqrt (frontier s (n-1)))+724) := by
  by_cases hlarge : frontier s (n-1) ≤ s.a n
  · omega
  have hbelow : s.a n < frontier s (n-1) := lt_of_not_ge hlarge
  have hfree : ¬ UsedBefore s.a (n-1+1) (s.a n) := by
    rw [show n-1+1 = n by omega]
    exact term_unused s n
  have h15 := HoleCounting.missing_composite_ge_fifteen s
    (t := n-1) (by omega) hcomp.1 hcomp.2 hbelow hfree
  have hgap := s.missing_composite_bound h15 hcomp.2 hbelow hfree
  exact composite_lower_of_geometric_hole_bound hcomp.1 hcomp.2 hbelow hgap

theorem GreedySeq.composite_position_lower_real (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime) :
    (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤
      positionHoleMajorant (frontier s (n-1) : ℝ) :=
  real_lower_of_nat_position_bound (s.composite_position_lower hn hcomp)

theorem GreedySeq.composite_position_lower_truncated (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime) :
    ((frontier s (n-1) - s.a n : ℕ) : ℝ) ≤
      positionHoleMajorant (frontier s (n-1) : ℝ) :=
  truncated_lower_of_nat_position_bound (s.composite_position_lower hn hcomp)

theorem actualA_composite_position_lower {n : ℕ} (hn : 9 ≤ n)
    (hcomp : 1 < actualA n ∧ ¬ (actualA n).Prime) :
    frontier canonical (n-1) ≤ actualA n +
      2*Nat.sqrt (frontier canonical (n-1))*
        (13*Nat.primeCounting (Nat.sqrt (frontier canonical (n-1)))+724) :=
  canonical.composite_position_lower hn hcomp

theorem actualA_composite_position_lower_real {n : ℕ} (hn : 9 ≤ n)
    (hcomp : 1 < actualA n ∧ ¬ (actualA n).Prime) :
    (frontier canonical (n-1) : ℝ) - (actualA n : ℝ) ≤
      positionHoleMajorant (frontier canonical (n-1) : ℝ) :=
  canonical.composite_position_lower_real hn hcomp

theorem GreedySeq.composite_position_lower_of_majorant_bound (s : GreedySeq)
    {n : ℕ} {B : ℝ} (hn : 9 ≤ n)
    (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime)
    (hmajorant : positionHoleMajorant (frontier s (n-1) : ℝ) ≤ B) :
    (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤ B :=
  (s.composite_position_lower_real hn hcomp).trans hmajorant

theorem GreedySeq.composite_position_time_lower_of_clock_error (s : GreedySeq)
    {n : ℕ} {C : ℝ} (hn : 9 ≤ n)
    (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime)
    (hclock : |(frontier s (n-1) : ℝ) - (n : ℝ)| ≤ C) :
    (n : ℝ) - (s.a n : ℝ) ≤
      C + positionHoleMajorant (frontier s (n-1) : ℝ) := by
  have hclocklower := neg_le_of_abs_le hclock
  have hlower := s.composite_position_lower_real hn hcomp
  linarith

end EKG
end

-- H  EKG.CompositePositions
section
namespace EKG

theorem GreedySeq.selected_term_missing_from_previous_prefix (s : GreedySeq)
    {n : ℕ} (hn : 1 ≤ n) : ¬ UsedBefore s.a (n-1+1) (s.a n) := by
  rw [show n-1+1 = n by omega]
  exact term_unused s n

theorem GreedySeq.composite_positions_lower_nat (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hh : 1 < s.a n) (hnp : ¬ (s.a n).Prime) :
    frontier s (n-1) ≤ s.a n +
      2*Nat.sqrt (frontier s (n-1))*
        (13*Nat.primeCounting (Nat.sqrt (frontier s (n-1)))+724) := by
  by_cases hlarge : frontier s (n-1) ≤ s.a n
  · omega
  have hbelow : s.a n < frontier s (n-1) := lt_of_not_ge hlarge
  have hfree := s.selected_term_missing_from_previous_prefix (by omega : 1 ≤ n)
  have h15 := HoleCounting.missing_composite_ge_fifteen s
    (t := n-1) (by omega) hh hnp hbelow hfree
  have hhole := s.missing_composite_bound h15 hnp hbelow hfree
  exact composite_lower_of_geometric_hole_bound hh hnp hbelow hhole

theorem GreedySeq.composite_positions_lower_real (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hh : 1 < s.a n) (hnp : ¬ (s.a n).Prime) :
    (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤
      positionHoleMajorant (frontier s (n-1) : ℝ) :=
  real_lower_of_nat_position_bound (s.composite_positions_lower_nat hn hh hnp)

theorem actualA_composite_positions_lower_real {n : ℕ} (hn : 9 ≤ n)
    (hh : 1 < actualA n) (hnp : ¬ (actualA n).Prime) :
    (frontier canonical (n-1) : ℝ) - (actualA n : ℝ) ≤
      positionHoleMajorant (frontier canonical (n-1) : ℝ) :=
  canonical.composite_positions_lower_real hn hh hnp

theorem composite_position_lower (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hbig : 1 < s.a n) (hnp : ¬ (s.a n).Prime) :
    (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤
      positionHoleMajorant (frontier s (n-1) : ℝ) :=
  s.composite_positions_lower_real hn hbig hnp

theorem GreedySeq.composite_positions_time_lower (s : GreedySeq)
    {n : ℕ} {B : ℝ} (hn : 9 ≤ n) (hh : 1 < s.a n)
    (hnp : ¬ (s.a n).Prime)
    (hclock : |(frontier s (n-1) : ℝ) - (n : ℝ)| ≤ B) :
    (n : ℝ) - (s.a n : ℝ) ≤
      B + positionHoleMajorant (frontier s (n-1) : ℝ) := by
  have hclocklower := neg_le_of_abs_le hclock
  have hposition := s.composite_positions_lower_real hn hh hnp
  linarith

end EKG
end

-- H  EKG.MainRate
section
namespace EKG

open Real Filter

theorem smoothed_rate (s : GreedySeq) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(smoothValue (s.a n) : ℝ) - ((n+1 : ℕ) : ℝ)| ≤
        C * logRate ((n+1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, Nc, hc⟩ := frontier_clock_rate s
  obtain ⟨Nm, hm⟩ := eventually_atTop.mp (eventually_frontier_comparable s)
  obtain ⟨Nu, hu⟩ := eventually_atTop.mp (eventually_nonTickTop_log_span s)
  have hf : Tendsto (fun t => (frontier s t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  obtain ⟨Nh, hh⟩ := eventually_atTop.mp
    (hf.eventually eventually_positionHoleMajorant_le)
  have htime : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Nl, hl⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp htime).eventually
      (eventually_ge_atTop (2*Real.log 4)))
  let D : ℝ := 4*793^2+2*793
  refine ⟨4*D+6416+4*C+3, by dsimp [D]; nlinarith,
    Nc+Nm+Nu+Nh+Nl+20, ?_⟩
  intro n hn
  let T : ℝ := ((n+1 : ℕ) : ℝ)
  let R : ℝ := logRate T
  have hn20 : 20 ≤ n := by omega
  have hT1 : 1 < T := by
    dsimp [T]
    exact_mod_cast (show 1 < n+1 by omega)
  have hT : 0 < T := by linarith
  have hlog : 2*Real.log 4 ≤ Real.log T := hl n (by omega)
  have hlog2 : 2*Real.log 2 ≤ Real.log T := by
    have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hR : 1 ≤ R := by
    dsimp [R, logRate]
    apply (le_div_iff₀ (Real.log_pos hT1)).mpr
    have h := Real.log_le_sub_one_of_pos hT
    linarith
  have hD : 0 ≤ D := by dsimp [D]; norm_num
  have hnearTime : ∀ k : ℕ, k ≤ n → n-k ≤ 3 →
      T/2 ≤ ((k+1 : ℕ) : ℝ) ∧ ((k+1 : ℕ) : ℝ) ≤ T := by
    intro k hkn hdist
    have hlo : n+1 ≤ 2*(k+1) := by omega
    have hhi : k+1 ≤ n+1 := by omega
    have hlo' : T ≤ 2*((k+1 : ℕ) : ℝ) := by
      dsimp [T]
      exact_mod_cast hlo
    have hhi' : ((k+1 : ℕ) : ℝ) ≤ T := by
      dsimp [T]
      exact_mod_cast hhi
    constructor <;> linarith
  have hnearFrontier : ∀ k : ℕ, k ≤ n → n-k ≤ 3 →
      logRate (frontier s k) ≤ 4*R := by
    intro k hkn hdist
    have hkt := hnearTime k hkn hdist
    have hcomp := hm k (by omega)
    exact logRate_le_of_quarter_comparable hT (by linarith [hcomp.1])
      (by linarith [hcomp.2]) hlog
  have hclock : ∀ k : ℕ, k ≤ n → n-k ≤ 3 →
      |(frontier s k : ℝ) - ((k+1 : ℕ) : ℝ)| ≤ (4*C)*R := by
    intro k hkn hdist
    have hkt := hnearTime k hkn hdist
    have hrate : logRate ((k+1 : ℕ) : ℝ) ≤ 4*R :=
      logRate_le_of_comparable hT hkt.1 (by linarith [hkt.2]) hlog2
    calc
      _ ≤ C*logRate ((k+1 : ℕ) : ℝ) := hc k (by omega)
      _ ≤ C*(4*R) := mul_le_mul_of_nonneg_left hrate hC.le
      _ = (4*C)*R := by ring
  have hupper : (nonTickTop s n : ℝ) - (frontier s n : ℝ) ≤ (4*D)*R := by
    have hup := hu n (by omega)
    have hfront := hnearFrontier n le_rfl (by omega)
    calc
      _ ≤ D*logRate (frontier s n) := hup
      _ ≤ D*(4*R) := mul_le_mul_of_nonneg_left hfront hD
      _ = (4*D)*R := by ring
  have hlower : 1 < s.a n → ¬ (s.a n).Prime →
      (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤ (6416 : ℝ)*R := by
    intro hbig hnp
    have hfront := hnearFrontier (n-1) (by omega) (by omega)
    calc
      _ ≤ positionHoleMajorant (frontier s (n-1)) :=
        composite_position_lower s (by omega) hbig hnp
      _ ≤ 1604*logRate (frontier s (n-1)) := hh (n-1) (by omega)
      _ ≤ 1604*(4*R) := mul_le_mul_of_nonneg_left hfront (by norm_num)
      _ = 6416*R := by ring
  exact smoothed_error_of_local_bounds s (by omega) hR
    (mul_nonneg (by norm_num) hD) (by norm_num) (mul_nonneg (by norm_num) hC.le)
    hclock hupper hlower

theorem mainRate : MainRateTarget := by
  obtain ⟨C, hC, N, hN⟩ := smoothed_rate canonical
  refine ⟨C, hC, N, ?_⟩
  intro n hn
  simpa only [canonical, logRate, mul_div_assoc] using hN n hn

end EKG
end
