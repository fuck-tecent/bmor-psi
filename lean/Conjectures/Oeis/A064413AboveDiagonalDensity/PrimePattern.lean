import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Conjectures.Oeis.A064413AboveDiagonalDensity.Greedy
import Conjectures.Oeis.A064413AboveDiagonalDensity.CrossingCertificate
import Mathlib.Tactic.Tauto
import Mathlib.Analysis.SpecialFunctions.Log.Basic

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

-- H  EKG.Bootstrap
section
namespace EKG

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem totient_210 : Nat.totient 210 = 48 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sieve_210_coprime_bound (start len : ℕ) :
    ((Finset.Ico start (start + len)).filter (fun x => Nat.Coprime 210 x)).card
      ≤ 48 * (len / 210 + 1) := by
  simpa only [totient_210] using
    (Nat.Ico_filter_coprime_le (a := 210) start len (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem small_prime_divisors_210 : ∀ p : Fin 211,
    p.val.Prime → p.val ∣ 210 → p.val ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem prime_interval_sieve (start len : ℕ) :
    ((Finset.Ico start (start + len)).filter Nat.Prime).card
      ≤ 48 * (len / 210 + 1) + 4 := by
  classical
  let C := (Finset.Ico start (start + len)).filter (fun x => Nat.Coprime 210 x)
  let D : Finset ℕ := {2, 3, 5, 7}
  have hsub : (Finset.Ico start (start + len)).filter Nat.Prime ⊆ C ∪ D := by
    intro p hp
    obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
    by_cases hcop : Nat.Coprime 210 p
    · exact Finset.mem_union_left D (Finset.mem_filter.mpr ⟨hi, hcop⟩)
    · have hdiv : p ∣ 210 := hprime.dvd_iff_not_coprime.mpr (by
        intro h; exact hcop h.symm)
      have hle : p ≤ 210 := Nat.le_of_dvd (by decide) hdiv
      exact Finset.mem_union_right C (small_prime_divisors_210 ⟨p, by omega⟩ hprime hdiv)
  have hC : C.card ≤ 48 * (len / 210 + 1) := sieve_210_coprime_bound start len
  have hD : D.card = 4 := by decide
  calc
    _ ≤ (C ∪ D).card := Finset.card_le_card hsub
    _ ≤ C.card + D.card := Finset.card_union_le C D
    _ ≤ 48 * (len / 210 + 1) + 4 := by omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def priorPeak (f : ℕ → ℕ) (t : ℕ) : ℕ := (Finset.range t).sup f

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem bootstrap_step (early primes peak : ℕ)
    (hpeak : peak ≤ 12 * primes + 720)
    (hcount : early ≤ primes + 6 + 48 * ((4 * peak + 3) / 210 + 1)) :
    early ≤ 12 * primes + 720 := by
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem bootstrap_from_counting_recurrence (early primes : ℕ → ℕ)
    (hmono : Monotone primes)
    (hbase : ∀ t, t ≤ 9 → early t ≤ 1)
    (hrec : ∀ t, 10 ≤ t →
      early t ≤ primes t + 6 + 48 * ((4 * priorPeak early t + 3) / 210 + 1)) :
    ∀ t, early t ≤ 12 * primes t + 720 := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t ≤ 9
    · have := hbase t ht
      omega
    · have hpeak : priorPeak early t ≤ 12 * primes t + 720 := by
        apply Finset.sup_le
        intro j hj
        have hjt := Finset.mem_range.mp hj
        have hprev := ih j hjt
        have hprimes := hmono (Nat.le_of_lt hjt)
        omega
      exact bootstrap_step (early t) (primes t) (priorPeak early t) hpeak
        (hrec t (by omega))

end EKG
end

-- H  EKG.PrimeStructureLarge
section
namespace EKG

theorem primeStructure_prime_Ioc_card (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card =
      Nat.primeCounting b - Nat.primeCounting a := by
  classical
  let A := (Finset.range (a+1)).filter Nat.Prime
  let B := (Finset.Ioc a b).filter Nat.Prime
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have ha := Finset.mem_range.mp (Finset.mem_filter.mp hxA).1
    have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxB).1).1
    omega
  have hun : A ∪ B = (Finset.range (b+1)).filter Nat.Prime := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc]
    constructor
    · rintro (⟨hx, hprime⟩ | ⟨⟨ha, hb⟩, hprime⟩)
      · exact ⟨by omega, hprime⟩
      · exact ⟨by omega, hprime⟩
    · rintro ⟨hx, hprime⟩
      by_cases ha : x ≤ a
      · exact Or.inl ⟨by omega, hprime⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hprime⟩
  have hc := Finset.card_union_of_disjoint hdis
  rw [hun] at hc
  have hA : A.card = Nat.primeCounting a := by
    exact (Nat.count_eq_card_filter_range Nat.Prime (a+1)).symm
  have hB : ((Finset.range (b+1)).filter Nat.Prime).card = Nat.primeCounting b := by
    exact (Nat.count_eq_card_filter_range Nat.Prime (b+1)).symm
  rw [hA, hB] at hc
  change B.card = _
  omega

end EKG
end

-- H  EKG.PrimeStructureObstruction
section
namespace EKG

def PrimeIntroductionPattern (s : GreedySeq) : Prop :=
  ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p

theorem primeStructure_term_two (s : GreedySeq) : s.a 2 = 4 := by
  have hfree : ¬ UsedBefore s.a 2 (2*2) := by
    rintro ⟨i, hi, he⟩
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with hc | hc <;> subst i
    · rw [s.seed_zero] at he; omega
    · rw [s.seed_one] at he; omega
  have hsmall : ∀ j, 0 < j → j < 2 → UsedBefore s.a 2 (j*2) := by
    intro j hj hj2
    have : j = 1 := by omega
    subst j
    exact ⟨1, by omega, by simpa using s.seed_one⟩
  exact after_prime_eq_multiple s (t := 1) (by omega) Nat.prime_two
    s.seed_one (by omega : 0 < 2) hfree hsmall

theorem prime_upcrossing_before_introduction (s : GreedySeq) {n p i : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2)
    (ih : ∀ m r, r < p → NewPrimeAt s m r → r ≠ 2 → s.a m = 2*r)
    (hi : i < n) (hprime : (s.a i).Prime)
    (hcross : s.a i < 2*p ∧ 2*p ≤ s.a (i+1)) :
    2*p/3 < s.a i ∧ s.a i < p := by
  have hp3 : 3 ≤ p := by have := h.1.two_le; omega
  have hrp : s.a i < p := prior_prime_lt s h hp2 hi hprime (dvd_refl _)
  have hr2 : s.a i ≠ 2 := by
    intro he
    have hii : i = 1 := s.injective (he.trans s.seed_one.symm)
    have hnext := primeStructure_term_two s
    rw [hii, hnext] at hcross
    omega
  obtain ⟨hi3, hnew⟩ := primeOccurrenceIntro s hprime hr2 rfl
  have heq := ih (i-1) (s.a i) hrp hnew hr2
  have htick := firstMultiple_next_three_of_twice s hnew hr2 heq
  have he : i-1+2 = i+1 := by omega
  rw [he] at htick
  have hlt : 2*p < 3*s.a i := by
    by_cases hii : i+1 < n
    · have hne : s.a (i+1) ≠ 2*p := by
        intro he'
        apply h.2.2 (i+1) hii
        rw [he']
        exact Nat.dvd_mul_left p 2
      rw [htick] at hcross hne
      omega
    · have hii : i+1 = n := by omega
      have hnewdiv := h.2.1
      rw [← hii, htick] at hnewdiv
      rcases h.1.dvd_mul.mp hnewdiv with hpdiv | hpdiv
      · have := Nat.le_of_dvd (by omega : 0 < 3) hpdiv
        have : p = 3 := by omega
        have := hprime.two_le
        omega
      · have := Nat.le_of_dvd (s.positive i) hpdiv
        omega
  exact ⟨by omega, hrp⟩

theorem bad_introduction_count_obstruction (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hbad : s.a n ≠ 2*p)
    (ih : ∀ m r, r < p → NewPrimeAt s m r → r ≠ 2 → s.a m = 2*r) :
    (p-1)/2 - p/3 + 1 ≤ Nat.primeCounting (Nat.sqrt (2*p)) +
      (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) := by
  classical
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  have hn := newPrime_index s h hp2
  have hp0 := h.1.pos
  have hp3 : 3 ≤ p := by have := h.1.two_le; omega
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    by_contra hnot
    have : q = 2 := by omega
    exact hbad (by simpa [this] using heq)
  have hbig : 2*p < s.a n := by rw [heq]; nlinarith
  let J := Finset.Ioc (p/3) ((p-1)/2)
  let D := (Finset.range n).filter (fun i => 2*p ≤ s.a i ∧ s.a (i+1) < 2*p)
  have hused : ∀ j ∈ J, ∃ i < n, s.a i = 2*q*j := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hj
    have hj0 : 0 < j := by omega
    have h2j : 2*j < p := by omega
    have hu := lower_multiple_used s h hp2 hq hqb heq (by omega : 0 < 2*j) h2j
    simpa [UsedBefore, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hu
  let pos : ℕ → ℕ := fun j => if hj : j ∈ J then Classical.choose (hused j hj) else 0
  have hpos : ∀ j (hj : j ∈ J), pos j < n ∧ s.a (pos j) = 2*q*j := by
    intro j hj
    simp only [pos, dite_eq_left hj]
    exact Classical.choose_spec (hused j hj)
  have hJle : J.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn pos
    · intro j hj
      have hv := hpos j hj
      obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hj
      have h3j : p < 3*j := by omega
      have hqj : 3*j ≤ q*j := Nat.mul_le_mul_right j hq3
      have habove : 2*p < s.a (pos j) := by rw [hv.2]; nlinarith
      have hi1 : 1 ≤ pos j := by
        by_contra hnot
        have hz : pos j = 0 := by omega
        rw [hz, s.seed_zero] at habove
        omega
      have hfree : ¬ UsedBefore s.a (pos j+1) (2*p) := by
        rintro ⟨i, hi, hei⟩
        apply h.2.2 i (by omega)
        rw [hei]
        exact Nat.dvd_mul_left p 2
      have hnext : s.a (pos j+1) ≤ 2*p := by
        apply s.minimal (pos j+1) (by omega) (2*p) (by omega) hfree
        have he : pos j+1-1 = pos j := by omega
        rw [he, hv.2]
        exact ⟨2, Nat.prime_two, ⟨q*j, by ring⟩, Nat.dvd_mul_right 2 p⟩
      have hne : s.a (pos j+1) ≠ 2*p := by
        intro he
        by_cases hil : pos j+1 < n
        · apply h.2.2 (pos j+1) hil
          rw [he]
          exact Nat.dvd_mul_left p 2
        · have hie : pos j+1 = n := by omega
          rw [hie] at he
          exact hbad he
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.1, by omega⟩
    · intro j hj k hk he
      have hjv := (hpos j hj).2
      have hkv := (hpos k hk).2
      rw [he] at hjv
      nlinarith
  let U := (Finset.range n).filter (fun i => s.a i < 2*p ∧ 2*p ≤ s.a (i+1))
  let P := U.filter (fun i => (s.a i).Prime)
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let R := (Finset.Ioc (2*p/3) (p-1)).filter Nat.Prime
  have hCle : C.card ≤ Nat.primeCounting (Nat.sqrt (2*p)) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      have hui := (Finset.mem_filter.mp hi).1
      have hcross := (Finset.mem_filter.mp hui).2
      have hi0 : i ≠ 0 := by
        intro he
        rw [he, s.seed_one] at hcross
        omega
      have hne1 : s.a i ≠ 1 := by
        intro he
        exact hi0 (s.injective (he.trans s.seed_zero.symm))
      have hpos := s.positive i
      exact ⟨by omega, (Finset.mem_filter.mp hi).2⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hPle : P.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn s.a
    · intro i hi
      have hui := (Finset.mem_filter.mp hi).1
      have hil := Finset.mem_range.mp (Finset.mem_filter.mp hui).1
      have hprime := (Finset.mem_filter.mp hi).2
      have hcross := (Finset.mem_filter.mp hui).2
      have hrange := prime_upcrossing_before_introduction s h hp2 ih hil hprime hcross
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrange.1, by omega⟩, hprime⟩
    · intro i _ j _ he
      exact s.injective he
  have hpartition : P.card + C.card = U.card := Finset.card_filter_add_card_filter_not _
  have hU : U.card = upCount s.a (2*p) n := (upCount_eq_card s.a (2*p) n).symm
  have hD : D.card = downCount s.a (2*p) n := (downCount_eq_card s.a (2*p) n).symm
  have hbal := crossing_balance s.a (2*p) n
  have hz : above s.a (2*p) 0 = 0 := by simp [above, s.seed_zero]; omega
  have hnabove : above s.a (2*p) n = 1 := by simp [above, Nat.le_of_lt hbig]
  rw [hz, hnabove] at hbal
  have hJ : J.card = (p-1)/2 - p/3 := by simp [J]
  have hR : R.card = Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3) :=
    primeStructure_prime_Ioc_card _ _ (by omega)
  omega

end EKG
end

-- H  EKG.FiniteBase
section
namespace EKG

namespace FiniteBase

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def GreedyRow (f : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < f n ∧ (∀ i : Fin n, f i.val ≠ f n) ∧
  1 < Nat.gcd (f (n-1)) (f n) ∧
  ∀ m : Fin (f n), 0 < m.val → 1 < Nat.gcd (f (n-1)) m.val →
    ∃ i : Fin n, f i.val = m.val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
instance (f : ℕ → ℕ) (n : ℕ) : Decidable (GreedyRow f n) := by
  unfold GreedyRow
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
structure CertifiedPrefix (f : ℕ → ℕ) (N : ℕ) : Prop where
  seed_zero : f 0 = 1
  seed_one : f 1 = 2
  rows : ∀ n, 2 ≤ n → n < N → GreedyRow f n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem CertifiedPrefix.agrees {f : ℕ → ℕ} {N : ℕ}
    (cert : CertifiedPrefix f N) (s : GreedySeq) :
    ∀ n, n < N → s.a n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hN
    by_cases hn : 2 ≤ n
    · have hr := cert.rows n hn hN
      have hprev := ih (n-1) (by omega) (by omega)
      have hfree : ¬ UsedBefore s.a n (f n) := by
        rintro ⟨i, hi, he⟩
        rw [ih i hi (by omega)] at he
        exact hr.2.1 ⟨i, hi⟩ he
      have helig : SharedPrime (s.a (n-1)) (f n) := by
        apply (sharedPrime_iff_gcd (s.positive (n-1))).mpr
        rw [hprev]
        exact hr.2.2.1
      have hle := s.minimal n hn (f n) hr.1 hfree helig
      apply le_antisymm hle
      by_contra h
      have hlt : s.a n < f n := by omega
      have hgcd : 1 < Nat.gcd (f (n-1)) (s.a n) := by
        rw [← hprev]
        exact (sharedPrime_iff_gcd (s.positive (n-1))).mp (s.eligible n hn)
      obtain ⟨i, hi⟩ := hr.2.2.2 ⟨s.a n, hlt⟩ (s.positive n) hgcd
      have he : s.a i.val = s.a n := (ih i.val i.isLt (by omega)).trans hi
      have := s.injective he
      have := i.isLt
      omega
    · have hs : n = 0 ∨ n = 1 := by omega
      rcases hs with hs | hs <;> subst n
      · exact s.seed_zero.trans cert.seed_zero.symm
      · exact s.seed_one.trans cert.seed_one.symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def value (n : ℕ) : ℕ :=
  ([1, 2, 4, 6, 3, 9, 12, 8, 10, 5, 15, 18, 14] : List ℕ)[n]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checked_rows : ∀ n : Fin 13, 2 ≤ n.val → GreedyRow value n.val := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem certified : CertifiedPrefix value 13 := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn hN
  exact checked_rows ⟨n, hN⟩ hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem first_thirteen (s : GreedySeq) {n : ℕ} (hn : n < 13) : s.a n = value n :=
  certified.agrees s n hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem actualA_first_thirteen {n : ℕ} (hn : n < 13) : actualA n = value n :=
  first_thirteen canonical hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def usedSet (t : ℕ) : Finset ℕ := (Finset.range (t+1)).image value

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def frontierValue (t : ℕ) : ℕ :=
  ([2, 4, 6, 8, 8, 8, 8, 10, 14, 14, 14, 14, 16] : List ℕ)[t]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def FrontierRow (t : ℕ) : Prop :=
  0 < frontierValue t ∧ 2 ∣ frontierValue t ∧ frontierValue t ∉ usedSet t ∧
    ∀ m : Fin (frontierValue t), 0 < m.val → 2 ∣ m.val → m.val ∈ usedSet t

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
instance (t : ℕ) : Decidable (FrontierRow t) := by
  unfold FrontierRow
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checked_frontiers : ∀ t : Fin 13, FrontierRow t.val := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem usedSet_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    (Finset.range (t+1)).image s.a = usedSet t := by
  unfold usedSet
  apply Finset.image_congr
  intro i hi
  exact first_thirteen s (by have := Finset.mem_range.mp hi; omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem usedBefore_iff_mem (s : GreedySeq) {t m : ℕ} (ht : t < 13) :
    UsedBefore s.a (t+1) m ↔ m ∈ usedSet t := by
  rw [← usedSet_eq s ht]
  simp only [UsedBefore, Finset.mem_image, Finset.mem_range]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem frontier_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    frontier s t = frontierValue t := by
  have hr := checked_frontiers ⟨t, ht⟩
  have hle := frontier_le s t (frontierValue t) hr.1 hr.2.1
    (fun hu => hr.2.2.1 ((usedBefore_iff_mem s ht).mp hu))
  apply le_antisymm hle
  by_contra h
  have hlt : frontier s t < frontierValue t := by omega
  have hp := frontier_spec s t
  have hmem := hr.2.2.2 ⟨frontier s t, hlt⟩ hp.1 hp.2.1
  exact hp.2.2 ((usedBefore_iff_mem s ht).mpr hmem)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def earlyCountValue (t : ℕ) : ℕ :=
  ((usedSet t).filter (fun w => 2 ∣ w ∧ frontierValue t < w)).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem earlyEvenCount_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    earlyEvenCount s t = earlyCountValue t := by
  unfold earlyEvenCount earlyCountValue
  rw [usedSet_eq s ht, frontier_eq s ht]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checked_early_base : ∀ t : Fin 10, earlyCountValue t.val ≤ 1 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem earlyEvenBase : ∀ t, t ≤ 9 → earlyEvenCount canonical t ≤ 1 := by
  intro t ht
  rw [earlyEvenCount_eq canonical (by omega : t < 13)]
  exact checked_early_base ⟨t, by omega⟩

end FiniteBase

end EKG
end

-- H  EKG.PrimePatternBase
section
namespace EKG
namespace PrimePatternBase

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
def value (n : ℕ) : ℕ :=
  ([1, 2, 4, 6, 3, 9, 12, 8, 10, 5, 15, 18, 14, 7, 21, 24,
    16, 20, 22, 11, 33, 27, 30, 25, 35, 28, 26, 13, 39, 36, 32,
    34, 17, 51, 42, 38, 19, 57, 45, 40, 44, 46, 23, 69, 48, 50,
    52, 54, 56, 49, 63, 60, 55, 65, 70, 58, 29, 87, 66, 62, 31,
    93, 72, 64, 68, 74, 37, 111, 75, 78, 76, 80, 82, 41, 123,
    81, 84, 77, 88, 86, 43, 129] : List ℕ)[n]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked_rows : ∀ n : Fin 82,
    2 ≤ n.val → FiniteBase.GreedyRow value n.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem certified : FiniteBase.CertifiedPrefix value 82 := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn hN
  exact checked_rows ⟨n, hN⟩ hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem first_eighty_two (s : GreedySeq) {n : ℕ} (hn : n < 82) :
    s.a n = value n := certified.agrees s n hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked_triples : ∀ p : Fin 44, p.val.Prime → p.val ≠ 2 →
    ∃ i : Fin 80, value i.val = 2*p.val ∧
      value (i.val+1) = p.val ∧ value (i.val+2) = 3*p.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem small_prime_triple (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    ∃ i : ℕ, i < 80 ∧ s.a i = 2*p ∧ s.a (i+1) = p ∧ s.a (i+2) = 3*p := by
  obtain ⟨i, hfirst, hsecond, hthird⟩ :=
    checked_triples ⟨p, by omega⟩ hp hp2
  refine ⟨i.val, i.isLt, ?_, ?_, ?_⟩
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hfirst
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hsecond
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hthird

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem firstMultiple_eq_twice (s : GreedySeq) {n p : ℕ}
    (hnew : NewPrimeAt s n p) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    s.a n = 2*p := by
  obtain ⟨i, _, hfirst, hsecond, _⟩ := small_prime_triple s hnew.1 hp43 hp2
  have he := s.injective ((firstMultiple_next_prime s hnew hp2).trans hsecond.symm)
  have hni : n = i := by omega
  simpa [hni] using hfirst

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem small_prime_introduction (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    ∃ i : ℕ, i < 80 ∧ NewPrimeAt s i p ∧
      s.a i = 2*p ∧ s.a (i+1) = p ∧ s.a (i+2) = 3*p := by
  obtain ⟨i, hi, hfirst, hsecond, hthird⟩ := small_prime_triple s hp hp43 hp2
  have hnew := (primeOccurrenceIntro s hp hp2 hsecond).2
  refine ⟨i, hi, ?_, hfirst, hsecond, hthird⟩
  simpa using hnew

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem introduction_triple (s : GreedySeq) {n p : ℕ}
    (hnew : NewPrimeAt s n p) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    s.a n = 2*p ∧ s.a (n+1) = p ∧ s.a (n+2) = 3*p := by
  obtain ⟨i, _, hfirst, hsecond, hthird⟩ := small_prime_triple s hnew.1 hp43 hp2
  have he := s.injective ((firstMultiple_next_prime s hnew hp2).trans hsecond.symm)
  have hni : n = i := by omega
  simpa [hni] using And.intro hfirst (And.intro hsecond hthird)

end PrimePatternBase
end EKG
end

-- H  EKG.PrimeStructureGlobal
section
namespace EKG

theorem primeIntroductionPattern (s : GreedySeq) : PrimeIntroductionPattern s := by
  have hall : ∀ p n, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro n hnew hp2
      by_cases hp43 : p ≤ 43
      · exact PrimePatternBase.firstMultiple_eq_twice s hnew hp43 hp2
      by_contra hbad
      have hobs := bad_introduction_count_obstruction s hnew hp2 hbad
        (fun m r hr hnewr hr2 => ih r hr m hnewr hr2)
      have hcount : Nat.primeCounting (Nat.sqrt (2*p)) +
          (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) <
          (p-1)/2 - p/3 + 1 := by
        exact PatternCount.finite_inequality hnew.1 (by omega)
      omega
  exact fun n p hnew hp2 => hall p n hnew hp2

theorem firstMultiple_eq_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : s.a n = 2*p :=
  primeIntroductionPattern s n p h hp2

theorem firstMultiple_predecessor_even (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : 2 ∣ s.a (n-1) :=
  (firstMultiple_eq_twice_iff_even_predecessor s h hp2).mp
    (firstMultiple_eq_twice s h hp2)

theorem firstMultiple_triple (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    s.a n = 2*p ∧ s.a (n+1) = p ∧ s.a (n+2) = 3*p := by
  have he := firstMultiple_eq_twice s h hp2
  exact ⟨he, firstMultiple_next_prime s h hp2,
    firstMultiple_next_three_of_twice s h hp2 he⟩

theorem firstMultiple_frontier (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : frontier s (n-1) = 2*p :=
  firstMultiple_frontier_of_twice s h hp2 (firstMultiple_eq_twice s h hp2)

theorem odd_prime_triple_exists (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ n, NewPrimeAt s n p ∧ s.a n = 2*p ∧
      s.a (n+1) = p ∧ s.a (n+2) = 3*p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  exact ⟨n, hn, firstMultiple_triple s hn hp2⟩

theorem prime_occurrence_block (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ s.a (i-1) = 2*p ∧ s.a (i+1) = 3*p ∧
      frontier s (i-2) = 2*p := by
  obtain ⟨hi, hnew⟩ := primeOccurrenceIntro s hp hp2 heq
  have htriple := firstMultiple_triple s hnew hp2
  have he : i-1+2 = i+1 := by omega
  have hf : i-1-1 = i-2 := by omega
  exact ⟨hi, htriple.1, by simpa [he] using htriple.2.2,
    by simpa [hf] using firstMultiple_frontier s hnew hp2⟩

theorem odd_prime_tick_unique (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = 3*p) :
    ∃ n, NewPrimeAt s n p ∧ i = n+2 ∧ s.a (i-1) = p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have htriple := firstMultiple_triple s hn hp2
  have hi : i = n+2 := s.injective (heq.trans htriple.2.2.symm)
  exact ⟨n, hn, hi, by simpa [hi] using htriple.2.1⟩

theorem primeStructure_odd_not_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ 2 ∣ p := by
  intro hd
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · omega
  · exact hp2 he.symm

theorem primeStructure_tick_not_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ 2 ∣ 3*p := by
  intro hd
  rcases Nat.prime_two.dvd_mul.mp hd with h3 | hpdiv
  · exact (by decide : ¬ 2 ∣ 3) h3
  · exact primeStructure_odd_not_two_dvd hp hp2 hpdiv

theorem prime_introductions_separated (s : GreedySeq) {n m p r : ℕ}
    (hp : NewPrimeAt s n p) (hp2 : p ≠ 2)
    (hr : NewPrimeAt s m r) (hr2 : r ≠ 2) (hnm : n < m) : n+4 ≤ m := by
  have htriple := firstMultiple_triple s hp hp2
  have hmeven : 2 ∣ s.a m := by
    rw [firstMultiple_eq_twice s hr hr2]
    exact Nat.dvd_mul_right 2 r
  have hmprev := firstMultiple_predecessor_even s hr hr2
  by_contra hnot
  have hc : m = n+1 ∨ m = n+2 ∨ m = n+3 := by omega
  rcases hc with hc | hc | hc
  · rw [hc, htriple.2.1] at hmeven
    exact primeStructure_odd_not_two_dvd hp.1 hp2 hmeven
  · rw [hc, htriple.2.2] at hmeven
    exact primeStructure_tick_not_two_dvd hp.1 hp2 hmeven
  · have he : m-1 = n+2 := by omega
    rw [he, htriple.2.2] at hmprev
    exact primeStructure_tick_not_two_dvd hp.1 hp2 hmprev

theorem prime_introduction_before_frontier (s : GreedySeq) {n p t : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hnt : n ≤ t) : 2*p < frontier s t := by
  have hle := frontier_monotone s (show n-1 ≤ t by omega)
  rw [firstMultiple_frontier s h hp2] at hle
  have hne := frontier_ne_used s hnt
  rw [firstMultiple_eq_twice s h hp2] at hne
  omega

theorem used_tick_prime_below_frontier (s : GreedySeq) {i p t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = 3*p) (hit : i ≤ t) :
    2*p < frontier s t := by
  obtain ⟨n, hn, hi, _⟩ := odd_prime_tick_unique s hp hp2 heq
  exact prime_introduction_before_frontier s hn hp2 (by omega)

theorem multipleFrontier_after_tick (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    multipleFrontier s p h.1.pos (n+2) = 4*p := by
  change leastUnusedMultiple s (n+2) p h.1.pos = 4*p
  exact leastUnusedMultiple_after_tick s h hp2 (firstMultiple_eq_twice s h hp2)

end EKG
end

-- H  EKG.SelfPairing
section
namespace EKG

noncomputable def primeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range t).filter (fun i => (s.a i).Prime ∧
    s.a i < frontier s t ∧ frontier s t ≤ s.a (i+1))

noncomputable def pairedPrimeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (primeUps s t).filter (fun i =>
    i+1 < t ∧ ¬ 2 ∣ s.a (i+1) ∧ s.a (i+2) < frontier s t)

noncomputable def unpairedPrimeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact primeUps s t \ pairedPrimeUps s t

theorem earlyEvenCount_eq_index_card (s : GreedySeq) (t : ℕ) :
    earlyEvenCount s t = ((Finset.range (t+1)).filter
      (fun i => 2 ∣ s.a i ∧ frontier s t < s.a i)).card := by
  classical
  unfold earlyEvenCount
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ s.injective

theorem earlyEvenCount_le_unpaired (s : GreedySeq) (t : ℕ) (ht : 1 ≤ t) :
    earlyEvenCount s t ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) +
      (unpairedPrimeUps s t).card + 1 := by
  classical
  let e := frontier s t
  let U := (Finset.range t).filter (fun i => s.a i < e ∧ e ≤ s.a (i+1))
  let D := (Finset.range t).filter (fun i => e ≤ s.a i ∧ s.a (i+1) < e)
  let F := (Finset.range t).filter (fun i => 2 ∣ s.a i ∧ e < s.a i)
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let P := pairedPrimeUps s t
  let Q := unpairedPrimeUps s t
  let J := P.image (fun i => i+1)
  have he : 4 ≤ e := frontier_ge_four s ht
  have hFD : F ⊆ D := by
    intro i hi
    obtain ⟨hit, heven, hhigh⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hit,
      early_even_forces_down s (Finset.mem_range.mp hit) heven hhigh⟩
  have hJD : J ⊆ D := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hu, hit, _, hlow⟩ := Finset.mem_filter.mp hi
    have hhigh := (Finset.mem_filter.mp hu).2.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hit, hhigh, by simpa using hlow⟩
  have hdis : Disjoint F J := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
    have hodd := (Finset.mem_filter.mp hi).2.2.1
    exact hodd (Finset.mem_filter.mp hj).2.1
  have hJcard : J.card = P.card :=
    Finset.card_image_of_injective _ (fun i j h => by omega)
  have hdown : F.card + P.card ≤ D.card := by
    rw [← hJcard, ← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_card (Finset.union_subset hFD hJD)
  have hbalance : D.card ≤ U.card := by
    rw [← downCount_eq_card, ← upCount_eq_card]
    apply downCount_le_upCount
    rw [s.seed_zero]
    omega
  have hC : C.card ≤ Nat.primeCounting (Nat.sqrt e) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      obtain ⟨hui, hnp⟩ := Finset.mem_filter.mp hi
      have hbig : 1 < s.a i := by
        have hp := s.positive i
        by_contra h
        have hi1 : s.a i = 1 := by omega
        have hi0 : i = 0 := s.injective (hi1.trans s.seed_zero.symm)
        have hc := (Finset.mem_filter.mp hui).2.2
        rw [hi0, s.seed_one] at hc
        omega
      exact ⟨hbig, hnp⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hUcard : U.card = C.card + (primeUps s t).card := by
    have hp : U.filter (fun i => (s.a i).Prime) = primeUps s t := by
      ext i
      simp only [U, primeUps, Finset.mem_filter]
      tauto
    rw [← hp]
    have hc := Finset.card_filter_add_card_filter_not (s := U) (p := fun i => (s.a i).Prime)
    dsimp [C]
    omega
  have hPsub : P ⊆ primeUps s t := Finset.filter_subset _ _
  have hPcard : (primeUps s t).card = P.card + Q.card := by
    have hc := Finset.card_sdiff_add_card_eq_card hPsub
    dsimp [P, Q, unpairedPrimeUps] at *
    omega
  have hFcard : earlyEvenCount s t ≤ F.card + 1 := by
    rw [earlyEvenCount_eq_index_card]
    change ((Finset.range (t+1)).filter
      (fun i => 2 ∣ s.a i ∧ e < s.a i)).card ≤ F.card + 1
    have hsubset : ((Finset.range (t+1)).filter
        (fun i => 2 ∣ s.a i ∧ e < s.a i)) ⊆ insert t F := by
      intro i hi
      obtain ⟨hir, hp⟩ := Finset.mem_filter.mp hi
      by_cases hit : i = t
      · exact Finset.mem_insert.mpr (Or.inl hit)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hir; omega), hp⟩))
    have hc := Finset.card_le_card hsubset
    have hd := Finset.card_insert_le t F
    omega
  dsimp [e, Q] at *
  omega

theorem tick_self_paired (s : GreedySeq) {t i p : ℕ}
    (hu : i ∈ primeUps s t) (hit : i+1 < t)
    (htick : s.a (i+1) = 3*p) (hodd : ¬ 2 ∣ 3*p)
    (hB : multiple3Frontier s (i+1) ≤ frontier s t) :
    i ∈ pairedPrimeUps s t := by
  classical
  have hb := multiple3Frontier_spec s (i+1)
  have hle : s.a (i+2) ≤ multiple3Frontier s (i+1) := by
    apply s.minimal (i+2) (by omega) _ hb.1 hb.2.2
    have hi : i+2-1 = i+1 := by omega
    rw [hi, htick]
    exact ⟨3, Nat.prime_three, Nat.dvd_mul_right 3 p, hb.2.1⟩
  have hne : s.a (i+2) ≠ frontier s t := frontier_ne_used s (by omega)
  apply Finset.mem_filter.mpr
  exact ⟨hu, hit, by rwa [htick], lt_of_le_of_ne (hle.trans hB) hne⟩

theorem unpaired_tick_near_frontier (s : GreedySeq) {t i p : ℕ}
    (hu : i ∈ unpairedPrimeUps s t) (hit : i+1 < t) (hi : 3 ≤ i)
    (hp : s.a i = p) (htwo : s.a (i-1) = 2*p)
    (htick : s.a (i+1) = 3*p) (hodd : ¬ 2 ∣ 3*p)
    (hbefore : frontier s (i-2) = 2*p) :
    2*p < frontier s t ∧ frontier s t <
      2*p + 8*priorPeak (earlyEvenCount s) t + 8 := by
  classical
  obtain ⟨hup, hnot⟩ := Finset.mem_sdiff.mp hu
  have hpodd : ¬ 2 ∣ s.a i := by
    rw [hp]
    intro hd
    exact hodd (dvd_mul_of_dvd_right hd 3)
  have hadvance : frontier s (i+1) ≤
      2*p + 2*earlyEvenCount s (i-2) + 2 := by
    have h1 : i+1-2 = i-1 := by omega
    have h2 : i+1-1 = i := by omega
    have h3 : i+1-3 = i-2 := by omega
    exact frontier_advance_tick_block s (k := i+1) (by omega)
      (by rwa [h1]) (by rwa [h2]) (by rwa [htick]) (by rwa [h3])
  have hB : frontier s t < multiple3Frontier s (i+1) := by
    by_contra h
    exact hnot (tick_self_paired s hup hit htick hodd (by omega))
  have hthree := multiple3Frontier_le_frontier_add s (i+1)
  have hk : earlyEvenCount s (i+1) ≤ priorPeak (earlyEvenCount s) t :=
    Finset.le_sup (Finset.mem_range.mpr hit)
  have hk' : earlyEvenCount s (i-2) ≤ priorPeak (earlyEvenCount s) t :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  have hle : 2*p ≤ frontier s t := by
    rw [← hbefore]
    exact frontier_monotone s (by omega)
  have hne : 2*p ≠ frontier s t := by
    intro he
    exact frontier_ne_used s (i := i-1) (by omega) (htwo.trans he)
  exact ⟨lt_of_le_of_ne hle hne, by omega⟩

theorem nearby_prime_family_bound (s : GreedySeq) (e K : ℕ)
    (Q : Finset ℕ) (he : 2 ∣ e)
    (hprime : ∀ i ∈ Q, (s.a i).Prime)
    (hnear : ∀ i ∈ Q, 2*s.a i < e ∧ e < 2*s.a i + 8*K + 8) :
    Q.card ≤ 48 * ((4*K+3)/210+1) + 4 := by
  classical
  let start := e/2 - (4*K+3)
  let R := (Finset.Ico start (start+(4*K+3))).filter Nat.Prime
  have hcard : Q.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn s.a
    · intro i hi
      have hp := hprime i hi
      have hn := hnear i hi
      obtain ⟨r, hr⟩ := he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ?_, hp⟩
      dsimp [start]
      omega
    · exact fun i _ j _ hij => s.injective hij
  have hs := prime_interval_sieve start (4*K+3)
  exact hcard.trans hs

end EKG
end

-- H  EKG.EarlyEvens
section
namespace EKG

theorem frontier_ge_fourteen (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    14 ≤ frontier s t := by
  have h := frontier_monotone s ht
  rw [FiniteBase.frontier_eq s (t := 8) (by omega)] at h
  exact h

theorem prime_up_at_least_five (s : GreedySeq) {t i : ℕ} (ht : 8 ≤ t)
    (hi : i ∈ primeUps s t) : 5 ≤ s.a i := by
  classical
  obtain ⟨_, hp, _, hu⟩ := Finset.mem_filter.mp hi
  have he := frontier_ge_fourteen s ht
  have hp2 := hp.two_le
  by_contra h
  have hc : s.a i = 2 ∨ s.a i = 3 ∨ s.a i = 4 := by omega
  rcases hc with hc | hc | hc
  · have hi1 : i = 1 := s.injective (hc.trans s.seed_one.symm)
    have hv : s.a 2 = 4 := FiniteBase.first_thirteen s (by omega)
    rw [hi1] at hu
    change frontier s t ≤ s.a 2 at hu
    omega
  · have hv : s.a 4 = 3 := FiniteBase.first_thirteen s (by omega)
    have hi4 : i = 4 := s.injective (hc.trans hv.symm)
    have hv' : s.a 5 = 9 := FiniteBase.first_thirteen s (by omega)
    rw [hi4] at hu
    change frontier s t ≤ s.a 5 at hu
    omega
  · rw [hc] at hp
    exact (by decide : ¬ Nat.Prime 4) hp

theorem prime_occurrence_backlink (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ NewPrimeAt s (i-1) p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hi : n+1 = i := s.injective ((firstMultiple_next_prime s hn hp2).trans heq.symm)
  have hni := newPrime_index s hn hp2
  have hback : i-1 = n := by omega
  exact ⟨by omega, by rwa [hback]⟩

def PrimePatternForCounts (s : GreedySeq) : Prop :=
  ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p

theorem early_even_recurrence_of_prime_pattern (s : GreedySeq)
    (hpattern : PrimePatternForCounts s) {t : ℕ} (ht : 10 ≤ t) :
    earlyEvenCount s t ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) +
      6 + 48 * ((4 * priorPeak (earlyEvenCount s) t + 3) / 210 + 1) := by
  classical
  let Q := unpairedPrimeUps s t
  let R := Q.filter (fun i => i+1 < t)
  let K := priorPeak (earlyEvenCount s) t
  have hprime : ∀ i ∈ R, (s.a i).Prime := by
    intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2.1
  have hnear : ∀ i ∈ R, 2*s.a i < frontier s t ∧
      frontier s t < 2*s.a i + 8*K + 8 := by
    intro i hi
    obtain ⟨hQ, hit⟩ := Finset.mem_filter.mp hi
    have hup := (Finset.mem_sdiff.mp hQ).1
    have hp := (Finset.mem_filter.mp hup).2.1
    have hp5 := prime_up_at_least_five s (by omega) hup
    have hp2 : s.a i ≠ 2 := by omega
    obtain ⟨hii, hnew⟩ := prime_occurrence_backlink s hp hp2 rfl
    have hfirst := hpattern (i-1) (s.a i) hnew hp2
    have htick := firstMultiple_next_three_of_twice s hnew hp2 hfirst
    have hbefore := firstMultiple_frontier_of_twice s hnew hp2 hfirst
    have h1 : i-1+2 = i+1 := by omega
    have h2 : i-1-1 = i-2 := by omega
    have hodd : ¬ 2 ∣ 3*s.a i := by
      apply Nat.prime_two.not_dvd_mul (by decide : ¬ 2 ∣ 3)
      intro hd
      exact hp2 ((hp.dvd_iff_eq (by omega : 2 ≠ 1)).mp hd)
    apply unpaired_tick_near_frontier s hQ hit hii rfl hfirst
      (by rwa [h1] at htick) hodd (by rwa [h2] at hbefore)
  have hRcard := nearby_prime_family_bound s (frontier s t) K R
    (frontier_spec s t).2.1 hprime hnear
  have hQcard : Q.card ≤ R.card+1 := by
    have hsub : Q ⊆ insert (t-1) R := by
      intro i hi
      by_cases hit : i+1 < t
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, hit⟩))
      · have hir := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
        have hi' : i = t-1 := by have := Finset.mem_range.mp hir; omega
        exact Finset.mem_insert.mpr (Or.inl hi')
    have hc := Finset.card_le_card hsub
    have hd := Finset.card_insert_le (t-1) R
    omega
  have hcancel := earlyEvenCount_le_unpaired s t (by omega)
  dsimp [Q, K] at *
  omega

theorem early_even_bound_of_prime_pattern
    (hpattern : PrimePatternForCounts canonical) : ∀ t,
    earlyEvenCount canonical t ≤
      12 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 720 := by
  apply bootstrap_from_counting_recurrence
  · exact frontier_prime_count_monotone canonical
  · exact FiniteBase.earlyEvenBase
  · intro t ht
    exact early_even_recurrence_of_prime_pattern canonical hpattern ht

end EKG
end

-- H  EKG.Targets
section
namespace EKG

def smoothValue (m : ℕ) : ℕ :=
  if m.Prime then 2*m else
  if (m/3).Prime ∧ m = 3*(m/3) then 2*(m/3) else m

def MainRateTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(smoothValue (actualA n) : ℝ) - (n+1 : ℕ)| ≤
      C * ((n+1 : ℕ) : ℝ) / Real.log ((n+1 : ℕ) : ℝ)

def EarlyEvenTarget : Prop := ∀ t,
  earlyEvenCount canonical t ≤ 12 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 720

def EarlyEvenBase : Prop := ∀ t, t ≤ 9 → earlyEvenCount canonical t ≤ 1

def EarlyEvenRecurrence : Prop := ∀ t, 10 ≤ t →
  earlyEvenCount canonical t ≤ Nat.primeCounting (Nat.sqrt (frontier canonical t)) +
    6 + 48 * ((4 * priorPeak (earlyEvenCount canonical) t + 3) / 210 + 1)

theorem earlyEvenTarget_of_base_and_recurrence
    (hbase : EarlyEvenBase) (hrec : EarlyEvenRecurrence) : EarlyEvenTarget :=
  bootstrap_from_counting_recurrence (earlyEvenCount canonical)
    (fun t => Nat.primeCounting (Nat.sqrt (frontier canonical t)))
    (frontier_prime_count_monotone canonical) hbase hrec

end EKG
end

-- H  EKG.VerifiedCounts
section
namespace EKG

theorem earlyEvenBase_verified : EarlyEvenBase := FiniteBase.earlyEvenBase

theorem earlyEvenRecurrence_verified : EarlyEvenRecurrence := by
  intro t ht
  exact early_even_recurrence_of_prime_pattern canonical
    (primeIntroductionPattern canonical) ht

theorem earlyEvenTarget_verified : EarlyEvenTarget :=
  earlyEvenTarget_of_base_and_recurrence earlyEvenBase_verified earlyEvenRecurrence_verified

theorem earlyEvenBase_any (s : GreedySeq) :
    ∀ t, t ≤ 9 → earlyEvenCount s t ≤ 1 := by
  intro t ht
  rw [FiniteBase.earlyEvenCount_eq s (by omega : t < 13)]
  exact FiniteBase.checked_early_base ⟨t, by omega⟩

theorem early_even_bound (s : GreedySeq) (t : ℕ) :
    earlyEvenCount s t ≤
      12 * Nat.primeCounting (Nat.sqrt (frontier s t)) + 720 := by
  apply bootstrap_from_counting_recurrence (earlyEvenCount s)
    (fun u => Nat.primeCounting (Nat.sqrt (frontier s u)))
    (frontier_prime_count_monotone s) (earlyEvenBase_any s)
  intro u hu
  exact early_even_recurrence_of_prime_pattern s (primeIntroductionPattern s) hu

end EKG
end
