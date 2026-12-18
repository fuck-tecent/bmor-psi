import Conjectures.Oeis.A064413AboveDiagonalDensity.Greedy
import Conjectures.Oeis.A064413AboveDiagonalDensity.PrimePattern

/-
Port to 4.36.0 from Peter Graham, The second-order asymptotic of the EKG sequence,
v7, https://doi.org/10.5281/zenodo.24382514 . New material under Apache-2.0.
https://www.apache.org/licenses/LICENSE-2.0
Changed module boundaries, dependencies, tactic settings and proofs for this port.
G marks source modules by Peter Graham.
-/

-- G  EKG.CountingDefinitions
section
namespace EKG.CanonicalCounting

noncomputable def e (u : ℕ) : ℕ := frontier canonical u

noncomputable def H (u : ℕ) : ℕ := (Clock.holes canonical u).card

noncomputable def K (u : ℕ) : ℕ := earlyEvenCount canonical u

noncomputable def O (u : ℕ) : ℕ :=
  (Clock.nonTickOddAbove canonical u spanTickValue).card

noncomputable def P1 (u : ℕ) : Finset ℕ := by
  classical
  exact ((e u).primesBelow).filter (fun p => e u ≤ 2 * p)

noncomputable def P2 (u : ℕ) : Finset ℕ := by
  classical
  exact ((e u).primesBelow).filter (fun p => e u < 3 * p ∧ 2 * p < e u)

noncomputable def theta1 (u : ℕ) : ℕ := by
  classical
  exact if ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * p < e u ∧
    NewPrimeAt canonical u p then 1 else 0

noncomputable def lateTickPrimes (u : ℕ) : Finset ℕ := by
  classical
  exact (P2 u).filter (fun p =>
    NewPrimeAt canonical (u - 1) p ∨ NewPrimeAt canonical u p)

noncomputable def theta2 (u : ℕ) : ℕ := (lateTickPrimes u).card

noncomputable def theta (u : ℕ) : ℕ := theta1 u + theta2 u

noncomputable def halfPrimeIndicator (u : ℕ) : ℕ :=
  if (e u / 2).Prime then 1 else 0

noncomputable def correction (u : ℕ) : ℕ :=
  1 + theta u + 2 * halfPrimeIndicator u

end EKG.CanonicalCounting
end

-- G  EKG.CountingOccurrences
section
namespace EKG.CanonicalCounting

theorem introduction_unique {n m p : ℕ}
    (hn : NewPrimeAt canonical n p) (hm : NewPrimeAt canonical m p) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · exact hm.2.2 n hnm hn.2.1
  · exact hn.2.2 m hmn hm.2.1

theorem introduction_prime_unique {n p q : ℕ}
    (hp : NewPrimeAt canonical n p) (hp2 : p ≠ 2)
    (hq : NewPrimeAt canonical n q) (hq2 : q ≠ 2) : p = q := by
  have hpp := firstMultiple_eq_twice canonical hp hp2
  have hqq := firstMultiple_eq_twice canonical hq hq2
  omega

theorem introduction_block {n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    canonical.a n = 2 * p ∧ canonical.a (n + 1) = p ∧
      canonical.a (n + 2) = 3 * p :=
  firstMultiple_triple canonical hnew hp2

theorem odd_prime_introduction {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃! n : ℕ, NewPrimeAt canonical n p ∧ canonical.a n = 2 * p ∧
      canonical.a (n + 1) = p ∧ canonical.a (n + 2) = 3 * p := by
  obtain ⟨n, hn, hfirst, hprime, htick⟩ := odd_prime_triple_exists canonical hp hp2
  refine ⟨n, ⟨hn, hfirst, hprime, htick⟩, ?_⟩
  intro m hm
  exact introduction_unique hm.1 hn

theorem used_iff_occurrence_le {u k m : ℕ} (hocc : canonical.a k = m) :
    UsedBefore canonical.a (u + 1) m ↔ k ≤ u := by
  constructor
  · rintro ⟨i, hi, hval⟩
    have hik : i = k := canonical.injective (hval.trans hocc.symm)
    omega
  · intro hk
    exact ⟨k, by omega, hocc⟩

theorem twice_used_iff {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    UsedBefore canonical.a (u + 1) (2 * p) ↔ n ≤ u :=
  used_iff_occurrence_le (introduction_block hnew hp2).1

theorem prime_used_iff {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    UsedBefore canonical.a (u + 1) p ↔ n + 1 ≤ u :=
  used_iff_occurrence_le (introduction_block hnew hp2).2.1

theorem tick_used_iff {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    UsedBefore canonical.a (u + 1) (3 * p) ↔ n + 2 ≤ u :=
  used_iff_occurrence_le (introduction_block hnew hp2).2.2

theorem introduction_before_frontier {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) (hnu : n ≤ u) :
    2 * p < frontier canonical u :=
  prime_introduction_before_frontier canonical hnew hp2 hnu

theorem introduction_le_iff_twice_lt_frontier {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    n ≤ u ↔ 2 * p < frontier canonical u := by
  constructor
  · exact introduction_before_frontier hnew hp2
  · intro hsmall
    apply (twice_used_iff hnew hp2).mp
    exact smaller_even_used canonical
      (Nat.mul_pos (by decide : 0 < 2) hnew.1.pos)
      (Nat.dvd_mul_right 2 p) hsmall

theorem introduction_separated {n m p q : ℕ}
    (hp : NewPrimeAt canonical n p) (hp2 : p ≠ 2)
    (hq : NewPrimeAt canonical m q) (hq2 : q ≠ 2) (hnm : n < m) :
    n + 4 ≤ m :=
  prime_introductions_separated canonical hp hp2 hq hq2 hnm

end EKG.CanonicalCounting
end

-- G  EKG.CountingPrimeIntervals
section
namespace EKG.CanonicalCounting

open Finset

theorem counting_frontier_even (u : ℕ) : 2 ∣ e u :=
  (frontier_spec canonical u).2.1

theorem counting_frontier_half_twice (u : ℕ) : 2 * (e u / 2) = e u :=
  Nat.mul_div_cancel' (counting_frontier_even u)

theorem counting_frontier_ge_fourteen {u : ℕ} (hu : 8 ≤ u) : 14 ≤ e u :=
  frontier_ge_fourteen canonical hu

theorem counting_frontier_not_prime {u : ℕ} (hu : 8 ≤ u) : ¬ (e u).Prime := by
  intro hp
  have heq : 2 = e u :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (counting_frontier_even u)
  have hge := counting_frontier_ge_fourteen hu
  omega

theorem primesBelow_card_add_indicator (n : ℕ) :
    n.primesBelow.card + (if n.Prime then 1 else 0) = Nat.primeCounting n := by
  classical
  rw [Nat.primesBelow_card_eq_primeCounting']
  exact (Nat.count_succ Nat.Prime n).symm

theorem primesBelow_succ_card (n : ℕ) :
    (n + 1).primesBelow.card = Nat.primeCounting n :=
  Nat.primesBelow_card_eq_primeCounting' (n + 1)

theorem P1_card_primeCounting {u : ℕ} (hu : 8 ≤ u) :
    (P1 u).card + Nat.primeCounting (e u / 2) =
      Nat.primeCounting (e u) + halfPrimeIndicator u := by
  classical
  have he := counting_frontier_ge_fourteen hu
  have htwice := counting_frontier_half_twice u
  have hcomplement :
      ((e u).primesBelow.filter (fun p => ¬ e u ≤ 2 * p)) =
        (e u / 2).primesBelow := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hpe, hp⟩, hcut⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hph, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (e u).primesBelow) (fun p => e u ≤ 2 * p)
  rw [hcomplement] at hpartition
  change (P1 u).card + (e u / 2).primesBelow.card = (e u).primesBelow.card
    at hpartition
  have htotal : (e u).primesBelow.card = Nat.primeCounting (e u) := by
    have h := primesBelow_card_add_indicator (e u)
    simpa only [ite_eq_right (counting_frontier_not_prime hu), Nat.add_zero] using h
  have hhalf := primesBelow_card_add_indicator (e u / 2)
  change (e u / 2).primesBelow.card + halfPrimeIndicator u =
    Nat.primeCounting (e u / 2) at hhalf
  omega

theorem P2_card_primeCounting {u : ℕ} (hu : 8 ≤ u) :
    (P2 u).card + Nat.primeCounting (e u / 3) + halfPrimeIndicator u =
      Nat.primeCounting (e u / 2) := by
  classical
  have he := counting_frontier_ge_fourteen hu
  have htwice := counting_frontier_half_twice u
  have hinterval :
      ((e u / 2).primesBelow.filter (fun p => e u < 3 * p)) = P2 u := by
    ext p
    simp only [P2, mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hph, hp⟩, hthird⟩
      exact ⟨⟨by omega, hp⟩, hthird, by omega⟩
    · rintro ⟨⟨hpe, hp⟩, hthird, hhalf⟩
      exact ⟨⟨by omega, hp⟩, hthird⟩
  have hcomplement :
      ((e u / 2).primesBelow.filter (fun p => ¬ e u < 3 * p)) =
        (e u / 3 + 1).primesBelow := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hph, hp⟩, hthird⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hpthird, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (e u / 2).primesBelow) (fun p => e u < 3 * p)
  rw [hinterval, hcomplement, primesBelow_succ_card] at hpartition
  have hhalf := primesBelow_card_add_indicator (e u / 2)
  change (e u / 2).primesBelow.card + halfPrimeIndicator u =
    Nat.primeCounting (e u / 2) at hhalf
  omega

end EKG.CanonicalCounting
end

-- G  EKG.CountingMissing
section
namespace EKG.CanonicalCounting

noncomputable def finalIntroductionPrimes (u : ℕ) : Finset ℕ := by
  classical
  exact ((e u).primesBelow).filter (fun p =>
    p ≠ 2 ∧ 2*p < e u ∧ NewPrimeAt canonical u p)

theorem missingPrimes_mem_iff {u p : ℕ} :
    p ∈ Clock.missingPrimes canonical u ↔
      p.Prime ∧ p < e u ∧ ¬ UsedBefore canonical.a (u+1) p := by
  classical
  simp only [Clock.missingPrimes, Clock.missingBelow, Finset.mem_filter,
    Finset.mem_sdiff, Finset.mem_Ico, Clock.mem_usedValues]
  constructor
  · rintro ⟨⟨⟨_, hlt⟩, hfree⟩, hp⟩
    exact ⟨hp, hlt, hfree⟩
  · rintro ⟨hp, hlt, hfree⟩
    exact ⟨⟨⟨by have := hp.two_le; omega, hlt⟩, hfree⟩, hp⟩

theorem missingPrimes_eq_union (u : ℕ) (hu : 8 ≤ u) :
    Clock.missingPrimes canonical u = P1 u ∪ finalIntroductionPrimes u := by
  classical
  ext p
  rw [missingPrimes_mem_iff, Finset.mem_union]
  constructor
  · rintro ⟨hp, hbelow, hfree⟩
    have hp2 : p ≠ 2 := by
      intro h
      apply hfree
      exact ⟨1, by omega, canonical.seed_one.trans h.symm⟩
    by_cases hhalf : e u ≤ 2*p
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨hbelow, hp⟩, hhalf⟩)
    · obtain ⟨n, hn⟩ := every_prime_introduced canonical hp
      have hnu : n ≤ u :=
        (introduction_le_iff_twice_lt_frontier hn hp2).mpr
          (show 2*p < e u by omega)
      have hnfinal : n = u := by
        have hnot : ¬ n+1 ≤ u := by
          intro h
          exact hfree ((prime_used_iff hn hp2).mpr h)
        omega
      exact Or.inr (Finset.mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨hbelow, hp⟩,
          hp2, by omega, hnfinal ▸ hn⟩)
  · intro h
    rcases h with hp1 | hfinal
    · obtain ⟨hmem, hhalf⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hbelow, hp⟩ := Nat.mem_primesBelow.mp hmem
      have he := counting_frontier_ge_fourteen hu
      have hp2 : p ≠ 2 := by intro h; subst p; omega
      refine ⟨hp, hbelow, ?_⟩
      intro hused
      obtain ⟨n, hn⟩ := every_prime_introduced canonical hp
      have hnused := (prime_used_iff hn hp2).mp hused
      have hsmall : 2*p < e u :=
        introduction_before_frontier hn hp2 (show n ≤ u by omega)
      omega
    · obtain ⟨hmem, hp2, hhalf, hnew⟩ := Finset.mem_filter.mp hfinal
      obtain ⟨hbelow, hp⟩ := Nat.mem_primesBelow.mp hmem
      refine ⟨hp, hbelow, ?_⟩
      rw [prime_used_iff hnew hp2]
      omega

theorem finalIntroductionPrimes_card (u : ℕ) :
    (finalIntroductionPrimes u).card = theta1 u := by
  classical
  unfold theta1
  split_ifs with hex
  · obtain ⟨p, hp, hp2, hhalf, hnew⟩ := hex
    have hmem : p ∈ finalIntroductionPrimes u := Finset.mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨by have := hp.pos; omega, hp⟩, hp2, hhalf, hnew⟩
    apply Finset.card_eq_one.mpr
    refine ⟨p, Finset.ext fun q => ?_⟩
    constructor
    · intro hq
      obtain ⟨_, hq2, _, hqnew⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_singleton.mpr (introduction_prime_unique hqnew hq2 hnew hp2)
    · intro hq
      simpa only [Finset.mem_singleton.mp hq] using hmem
  · have hempty : finalIntroductionPrimes u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hmem
      obtain ⟨hp, hp2, hhalf, hnew⟩ := Finset.mem_filter.mp hmem
      exact hex ⟨p, (Nat.mem_primesBelow.mp hp).2, hp2, hhalf, hnew⟩
    rw [hempty, Finset.card_empty]

theorem missingPrimes_card (u : ℕ) (hu : 8 ≤ u) :
    (Clock.missingPrimes canonical u).card = (P1 u).card + theta1 u := by
  classical
  rw [missingPrimes_eq_union u hu, Finset.card_union_of_disjoint,
    finalIntroductionPrimes_card]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hge := (Finset.mem_filter.mp hp).2
  have hlt := (Finset.mem_filter.mp hq).2.2.1
  omega

end EKG.CanonicalCounting
end

-- G  EKG.CountingTicks
section
namespace EKG.CanonicalCounting

open Classical

noncomputable def completedTickPrimes (u : ℕ) : Finset ℕ := by
  classical
  exact (P2 u).filter (fun p => UsedBefore canonical.a (u+1) (3*p))

theorem mem_P2_odd {u p : ℕ} (hu : 8 ≤ u) (hp : p ∈ P2 u) :
    p.Prime ∧ p ≠ 2 := by
  classical
  obtain ⟨hbelow, hlo, hhi⟩ := Finset.mem_filter.mp hp
  have hprime := (Nat.mem_primesBelow.mp hbelow).2
  have he : 14 ≤ e u := frontier_ge_fourteen canonical hu
  exact ⟨hprime, by intro h; subst p; omega⟩

theorem tickAbove_eq_image_completed (u : ℕ) (hu : 8 ≤ u) :
    Clock.tickAbove canonical u spanTickValue =
      (completedTickPrimes u).image (fun p => 3*p) := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨hoddAbove, htick⟩ := Finset.mem_filter.mp hw
    obtain ⟨hused, hodd, habove⟩ := Finset.mem_filter.mp hoddAbove
    obtain ⟨p, hp, hp2, rfl⟩ := htick
    have hused' := (Clock.mem_usedValues canonical u (3*p)).mp hused
    obtain ⟨i, hi, hval⟩ := hused'
    have hhalf : 2*p < e u :=
      used_tick_prime_below_frontier canonical hp hp2 hval (by omega)
    have hpP2 : p ∈ P2 u := by
      apply Finset.mem_filter.mpr
      exact ⟨Nat.mem_primesBelow.mpr ⟨by omega, hp⟩, habove, hhalf⟩
    apply Finset.mem_image.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨hpP2, ⟨i, hi, hval⟩⟩, rfl⟩
  · intro hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hpP2, hused⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hp2⟩ := mem_P2_odd hu hpP2
    have habove := (Finset.mem_filter.mp hpP2).2.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_, habove⟩, ?_⟩
    · exact (Clock.mem_usedValues canonical u (3*p)).mpr hused
    · exact primeStructure_tick_not_two_dvd hprime hp2
    · exact ⟨p, hprime, hp2, rfl⟩

theorem tickAbove_card_eq_completed (u : ℕ) (hu : 8 ≤ u) :
    (Clock.tickAbove canonical u spanTickValue).card =
      (completedTickPrimes u).card := by
  classical
  rw [tickAbove_eq_image_completed u hu]
  apply Finset.card_image_of_injective
  intro p q hpq
  dsimp at hpq
  omega

theorem P2_tick_missing_iff_late {u p : ℕ} (hu : 8 ≤ u)
    (hpP2 : p ∈ P2 u) :
    (¬ UsedBefore canonical.a (u+1) (3*p)) ↔
      NewPrimeAt canonical (u-1) p ∨ NewPrimeAt canonical u p := by
  classical
  obtain ⟨hp, hp2⟩ := mem_P2_odd hu hpP2
  obtain ⟨n, hn⟩ := every_prime_introduced canonical hp
  have hhalf : 2*p < frontier canonical u :=
    (Finset.mem_filter.mp hpP2).2.2
  have hnu : n ≤ u := (introduction_le_iff_twice_lt_frontier hn hp2).mpr hhalf
  rw [tick_used_iff hn hp2]
  constructor
  · intro hlate
    have hcases : n = u-1 ∨ n = u := by omega
    rcases hcases with h | h
    · exact Or.inl (h ▸ hn)
    · exact Or.inr (h ▸ hn)
  · intro hlate
    rcases hlate with h | h
    · have hindex : n = u-1 := introduction_unique hn h
      omega
    · have hindex : n = u := introduction_unique hn h
      omega

theorem lateTickPrimes_eq_missing (u : ℕ) (hu : 8 ≤ u) :
    lateTickPrimes u =
      (P2 u).filter (fun p => ¬ UsedBefore canonical.a (u+1) (3*p)) := by
  classical
  ext p
  simp only [lateTickPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hlate⟩
    exact ⟨hp, (P2_tick_missing_iff_late hu hp).mpr hlate⟩
  · rintro ⟨hp, hmissing⟩
    exact ⟨hp, (P2_tick_missing_iff_late hu hp).mp hmissing⟩

theorem tickAbove_card_add_theta2 (u : ℕ) (hu : 8 ≤ u) :
    (Clock.tickAbove canonical u spanTickValue).card + theta2 u =
      (P2 u).card := by
  classical
  rw [tickAbove_card_eq_completed u hu, theta2,
    lateTickPrimes_eq_missing u hu, completedTickPrimes]
  exact Finset.card_filter_add_card_filter_not (fun p => UsedBefore canonical.a (u+1) (3*p))

theorem theta2_le_one (u : ℕ) (hu : 8 ≤ u) : theta2 u ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpP2, hplate⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP2, hqlate⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpprime, hp2⟩ := mem_P2_odd hu hpP2
  obtain ⟨hqprime, hq2⟩ := mem_P2_odd hu hqP2
  have hsame : ∀ n m : ℕ, (n = u-1 ∨ n = u) →
      (m = u-1 ∨ m = u) → NewPrimeAt canonical n p →
      NewPrimeAt canonical m q → p = q := by
    intro n m hn hm hnp hmq
    have hnm : n = m := by
      rcases lt_trichotomy n m with hlt | heq | hgt
      · have hsep := prime_introductions_separated canonical hnp hp2 hmq hq2 hlt
        rcases hn with hn | hn <;> rcases hm with hm | hm <;> omega
      · exact heq
      · have hsep := prime_introductions_separated canonical hmq hq2 hnp hp2 hgt
        rcases hn with hn | hn <;> rcases hm with hm | hm <;> omega
    have hpval := firstMultiple_eq_twice canonical hnp hp2
    have hqval := firstMultiple_eq_twice canonical hmq hq2
    rw [hnm] at hpval
    omega
  rcases hplate with hpnew | hpnew <;> rcases hqlate with hqnew | hqnew
  · exact hsame (u-1) (u-1) (Or.inl rfl) (Or.inl rfl) hpnew hqnew
  · exact hsame (u-1) u (Or.inl rfl) (Or.inr rfl) hpnew hqnew
  · exact hsame u (u-1) (Or.inr rfl) (Or.inl rfl) hpnew hqnew
  · exact hsame u u (Or.inr rfl) (Or.inr rfl) hpnew hqnew

end EKG.CanonicalCounting
end

-- G  EKG.CountingExact
section
namespace EKG.CanonicalCounting

theorem theta1_le_one (u : ℕ) : theta1 u ≤ 1 := by
  classical
  unfold theta1
  split_ifs <;> omega

theorem halfPrimeIndicator_le_one (u : ℕ) : halfPrimeIndicator u ≤ 1 := by
  classical
  unfold halfPrimeIndicator
  split_ifs <;> omega

theorem theta_le_two (u : ℕ) (hu : 8 ≤ u) : theta u ≤ 2 := by
  have h1 := theta1_le_one u
  have h2 := theta2_le_one u hu
  unfold theta
  omega

theorem correction_bounds (u : ℕ) (hu : 8 ≤ u) :
    1 ≤ correction u ∧ correction u ≤ 5 := by
  have ht := theta_le_two u hu
  have hi := halfPrimeIndicator_le_one u
  unfold correction
  omega

theorem exact_integer_clock (u : ℕ) (hu : 8 ≤ u) :
    (e u : ℤ) - ((u + 1 : ℕ) : ℤ) =
      (Nat.primeCounting (e u) : ℤ) -
        2 * (Nat.primeCounting (e u / 2) : ℤ) +
        (Nat.primeCounting (e u / 3) : ℤ) +
        (H u : ℤ) - (K u : ℤ) - (O u : ℤ) + (correction u : ℤ) := by
  have hclock := Clock.clock_identity_from_interval_counts canonical u spanTickValue
    (P1 u).card (P2 u).card (theta1 u) (theta2 u)
    (missingPrimes_card u hu) (tickAbove_card_add_theta2 u hu)
  have h1 := P1_card_primeCounting hu
  have h2 := P2_card_primeCounting hu
  have h1z : ((P1 u).card : ℤ) + (Nat.primeCounting (e u / 2) : ℤ) =
      (Nat.primeCounting (e u) : ℤ) + (halfPrimeIndicator u : ℤ) := by
    exact_mod_cast h1
  have h2z : ((P2 u).card : ℤ) + (Nat.primeCounting (e u / 3) : ℤ) +
      (halfPrimeIndicator u : ℤ) = (Nat.primeCounting (e u / 2) : ℤ) := by
    exact_mod_cast h2
  change (e u : ℤ) - ((u+1 : ℕ) : ℤ) =
    1 + ((P1 u).card : ℤ) - ((P2 u).card : ℤ) +
      (H u : ℤ) - (K u : ℤ) - (O u : ℤ) +
      ((theta1 u + theta2 u : ℕ) : ℤ) at hclock
  simp only [correction, theta, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  omega

end EKG.CanonicalCounting
end

-- G  SolutionCounting
section
open EKG EKG.CanonicalCounting

theorem ekg_exact_counting :
    ∀ u : ℕ, 8 ≤ u →
      (Clock.missingPrimes canonical u).card = (P1 u).card + theta1 u ∧
      (Clock.tickAbove canonical u spanTickValue).card + theta2 u = (P2 u).card ∧
      (P1 u).card + Nat.primeCounting (e u / 2) =
        Nat.primeCounting (e u) + halfPrimeIndicator u ∧
      (P2 u).card + Nat.primeCounting (e u / 3) + halfPrimeIndicator u =
        Nat.primeCounting (e u / 2) ∧
      theta u ≤ 2 ∧ 1 ≤ correction u ∧ correction u ≤ 5 ∧
      (e u : ℤ) - ((u + 1 : ℕ) : ℤ) =
        (Nat.primeCounting (e u) : ℤ) -
          2 * (Nat.primeCounting (e u / 2) : ℤ) +
          (Nat.primeCounting (e u / 3) : ℤ) +
          (H u : ℤ) - (K u : ℤ) - (O u : ℤ) + (correction u : ℤ) := by
  intro u hu
  exact ⟨missingPrimes_card u hu, tickAbove_card_add_theta2 u hu,
    P1_card_primeCounting hu, P2_card_primeCounting hu, theta_le_two u hu,
    (correction_bounds u hu).1, (correction_bounds u hu).2,
    exact_integer_clock u hu⟩
end

-- G  EKG.EndpointDefinitions
section
namespace EKG.CanonicalEndpoint

noncomputable def a (n : ℕ) : ℕ := EKG.canonical.a (n - 1)

def smoothValue (m : ℕ) : ℕ :=
  if m.Prime ∧ m ≠ 2 then 2 * m
  else if (m / 3).Prime ∧ m / 3 ≠ 2 ∧ m = 3 * (m / 3) then
    2 * (m / 3)
  else m

noncomputable def b (n : ℕ) : ℕ := smoothValue (a n)

end EKG.CanonicalEndpoint
end
