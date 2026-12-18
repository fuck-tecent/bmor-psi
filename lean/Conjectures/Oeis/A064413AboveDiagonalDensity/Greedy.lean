import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Real.Sqrt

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

-- H  EKG.Basic
section
namespace EKG

def SharedPrime (x y : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ q ∣ y

theorem sharedPrime_iff_gcd {x y : ℕ} (hx : 0 < x) :
    SharedPrime x y ↔ 1 < Nat.gcd x y := by
  unfold SharedPrime
  rw [← Nat.Prime.not_coprime_iff_dvd]
  change ¬ (Nat.gcd x y = 1) ↔ 1 < Nat.gcd x y
  have hpos := Nat.gcd_pos_of_pos_left y hx
  omega

def UsedBefore (a : ℕ → ℕ) (n m : ℕ) : Prop := ∃ i < n, a i = m

structure GreedySeq where
  a : ℕ → ℕ
  seed_zero : a 0 = 1
  seed_one : a 1 = 2
  positive : ∀ n, 0 < a n
  injective : Function.Injective a
  eligible : ∀ n, 2 ≤ n → SharedPrime (a (n-1)) (a n)
  minimal : ∀ n, 2 ≤ n → ∀ m, 0 < m →
    ¬ UsedBefore a n m → SharedPrime (a (n-1)) m → a n ≤ m

def NextCandidate {n : ℕ} (f : Fin n → ℕ) (b m : ℕ) : Prop :=
  0 < m ∧ (∀ i, f i ≠ m) ∧ SharedPrime b m

noncomputable def chooseNext {n : ℕ} (f : Fin n → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, NextCandidate f b m then Nat.find h else 2

theorem nextCandidate_exists {n b : ℕ} (f : Fin n → ℕ)
    (hb : ∃ r, r.Prime ∧ r ∣ b) : ∃ m, NextCandidate f b m := by
  classical
  obtain ⟨r, hr, hrb⟩ := hb
  let M := Finset.univ.sup f
  have hbound : ∀ i, f i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
  have hrpos := hr.pos
  refine ⟨r*(M+1), Nat.mul_pos hrpos (by omega), ?_, ?_⟩
  · intro i he
    have := hbound i
    nlinarith
  · exact ⟨r, hr, hrb, Nat.dvd_mul_right r (M+1)⟩

theorem chooseNext_spec {n b : ℕ} (f : Fin n → ℕ)
    (hb : ∃ r, r.Prime ∧ r ∣ b) : NextCandidate f b (chooseNext f b) := by
  classical
  unfold chooseNext
  have hex := nextCandidate_exists f hb
  simp only [dite_eq_left hex]
  exact Nat.find_spec hex

theorem chooseNext_le {n b m : ℕ} (f : Fin n → ℕ)
    (hm : NextCandidate f b m) : chooseNext f b ≤ m := by
  classical
  unfold chooseNext
  have hex : ∃ k, NextCandidate f b k := ⟨m, hm⟩
  simp only [dite_eq_left hex]
  exact Nat.find_min' hex hm

end EKG
end

-- H  EKG.Canonical
section
namespace EKG

noncomputable def actualA (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 2 else
  chooseNext (fun i : Fin n => actualA i.val) (actualA (n-1))
termination_by n
decreasing_by all_goals omega

@[simp] theorem actualA_zero : actualA 0 = 1 := by rw [actualA]; simp
@[simp] theorem actualA_one : actualA 1 = 2 := by rw [actualA]; simp

theorem actualA_step (n : ℕ) (hn : 2 ≤ n) :
    actualA n = chooseNext (fun i : Fin n => actualA i.val) (actualA (n-1)) := by
  rw [actualA]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [h0, h1]

theorem actualA_properties (n : ℕ) :
    0 < actualA n ∧ (1 ≤ n → ∃ r, r.Prime ∧ r ∣ actualA n) ∧
    ∀ i < n, actualA i ≠ actualA n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have hprev := ih (n-1) (by omega)
      have hspec := chooseNext_spec (fun i : Fin n => actualA i.val)
        (hprev.2.1 (by omega))
      rw [← actualA_step n hn] at hspec
      refine ⟨hspec.1, ?_, ?_⟩
      · intro _
        obtain ⟨r, hr, _, hrc⟩ := hspec.2.2
        exact ⟨r, hr, hrc⟩
      · intro i hi
        exact hspec.2.1 ⟨i, hi⟩
    · have hc : n = 0 ∨ n = 1 := by omega
      rcases hc with hc | hc
      · subst n
        refine ⟨by simp, ?_, ?_⟩ <;> intros <;> omega
      · subst n
        refine ⟨by simp, ?_, ?_⟩
        · intro _
          exact ⟨2, Nat.prime_two, by simp⟩
        · intro i hi
          have : i = 0 := by omega
          subst i
          simp

theorem actualA_injective : Function.Injective actualA := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hc | hc
  · exact (actualA_properties j).2.2 i hc hij
  · exact (actualA_properties i).2.2 j hc hij.symm

theorem actualA_eligible (n : ℕ) (hn : 2 ≤ n) :
    SharedPrime (actualA (n-1)) (actualA n) := by
  have hspec := chooseNext_spec (fun i : Fin n => actualA i.val)
    ((actualA_properties (n-1)).2.1 (by omega))
  rw [← actualA_step n hn] at hspec
  exact hspec.2.2

theorem actualA_minimal (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : 0 < m)
    (hfree : ¬ UsedBefore actualA n m)
    (helig : SharedPrime (actualA (n-1)) m) : actualA n ≤ m := by
  rw [actualA_step n hn]
  apply chooseNext_le
  refine ⟨hm, ?_, helig⟩
  intro i he
  exact hfree ⟨i.val, i.isLt, he⟩

noncomputable def canonical : GreedySeq where
  a := actualA
  seed_zero := actualA_zero
  seed_one := actualA_one
  positive := fun n => (actualA_properties n).1
  injective := actualA_injective
  eligible := actualA_eligible
  minimal := actualA_minimal

theorem actualA_gcd_rule (n : ℕ) (hn : 2 ≤ n) :
    1 < Nat.gcd (actualA (n-1)) (actualA n) :=
  (sharedPrime_iff_gcd (actualA_properties (n-1)).1).mp (actualA_eligible n hn)

theorem actualA_gcd_minimal (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : 0 < m)
    (hfree : ¬ UsedBefore actualA n m)
    (helig : 1 < Nat.gcd (actualA (n-1)) m) : actualA n ≤ m :=
  actualA_minimal n hn m hm hfree
    ((sharedPrime_iff_gcd (actualA_properties (n-1)).1).mpr helig)

theorem GreedySeq.unique (s t : GreedySeq) : s.a = t.a := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have hprev : s.a (n-1) = t.a (n-1) := ih (n-1) (by omega)
      have hsfree : ¬ UsedBefore s.a n (t.a n) := by
        rintro ⟨i, hi, hei⟩
        rw [ih i hi] at hei
        have := t.injective hei
        omega
      have htfree : ¬ UsedBefore t.a n (s.a n) := by
        rintro ⟨i, hi, hei⟩
        rw [← ih i hi] at hei
        have := s.injective hei
        omega
      have hst : SharedPrime (s.a (n-1)) (t.a n) := by
        rw [hprev]
        exact t.eligible n hn
      have hts : SharedPrime (t.a (n-1)) (s.a n) := by
        rw [← hprev]
        exact s.eligible n hn
      exact le_antisymm
        (s.minimal n hn (t.a n) (t.positive n) hsfree hst)
        (t.minimal n hn (s.a n) (s.positive n) htfree hts)
    · have hc : n = 0 ∨ n = 1 := by omega
      rcases hc with hc | hc <;> subst n
      · simp only [s.seed_zero, t.seed_zero]
      · simp only [s.seed_one, t.seed_one]

end EKG
end

-- H  EKG.Crossings
section
namespace EKG

def above (a : ℕ → ℕ) (X n : ℕ) : ℕ := if X ≤ a n then 1 else 0

def upCount (a : ℕ → ℕ) (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => upCount a X n + if a n < X ∧ X ≤ a (n + 1) then 1 else 0

def downCount (a : ℕ → ℕ) (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => downCount a X n + if X ≤ a n ∧ a (n + 1) < X then 1 else 0

theorem crossing_balance (a : ℕ → ℕ) (X n : ℕ) :
    upCount a X n + above a X 0 = downCount a X n + above a X n := by
  induction n with
  | zero => simp [upCount, downCount]
  | succ n ih =>
    simp only [upCount, downCount]
    by_cases h : X ≤ a n <;> by_cases h' : X ≤ a (n + 1)
    all_goals simp [above, h, h', Nat.not_lt_of_ge, Nat.lt_of_not_ge] at *
    all_goals omega

theorem downCount_le_upCount (a : ℕ → ℕ) (X n : ℕ) (hstart : a 0 < X) :
    downCount a X n ≤ upCount a X n := by
  have h := crossing_balance a X n
  have hzero : above a X 0 = 0 := by simp [above, Nat.not_le_of_lt hstart]
  rw [hzero] at h
  omega

theorem smaller_multiple_used (s : GreedySeq) {n q m : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hqb : q ∣ s.a (n-1))
    (hm : 0 < m) (hqm : q ∣ m) (hlt : m < s.a n) : UsedBefore s.a n m := by
  by_contra hfree
  have := s.minimal n hn m hm hfree ⟨q, hq, hqb, hqm⟩
  omega

end EKG
end

-- H  EKG.Frontier
section
namespace EKG

theorem unused_even_exists (s : GreedySeq) (t : ℕ) :
    ∃ m, 0 < m ∧ 2 ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  refine ⟨2*(M+1), by omega, Nat.dvd_mul_right 2 (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  omega

noncomputable def frontier (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (unused_even_exists s t)

theorem frontier_spec (s : GreedySeq) (t : ℕ) :
    0 < frontier s t ∧ 2 ∣ frontier s t ∧
      ¬ UsedBefore s.a (t+1) (frontier s t) := by
  classical
  exact Nat.find_spec (unused_even_exists s t)

theorem frontier_le (s : GreedySeq) (t m : ℕ) (hm : 0 < m)
    (heven : 2 ∣ m) (hfree : ¬ UsedBefore s.a (t+1) m) :
    frontier s t ≤ m := by
  classical
  exact Nat.find_min' (unused_even_exists s t) ⟨hm, heven, hfree⟩

theorem frontier_monotone (s : GreedySeq) : Monotone (frontier s) := by
  classical
  intro t u htu
  change Nat.find (unused_even_exists s t) ≤ frontier s u
  apply Nat.find_min'
  have hu := frontier_spec s u
  refine ⟨hu.1, hu.2.1, ?_⟩
  rintro ⟨i, hi, he⟩
  exact hu.2.2 ⟨i, by omega, he⟩

theorem frontier_prime_count_monotone (s : GreedySeq) :
    Monotone (fun t => Nat.primeCounting (Nat.sqrt (frontier s t))) := by
  intro t u htu
  exact Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (frontier_monotone s htu))

noncomputable def earlyEvenCount (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact (((Finset.range (t+1)).image s.a).filter
    (fun w => 2 ∣ w ∧ frontier s t < w)).card

theorem smaller_even_used (s : GreedySeq) {t m : ℕ}
    (hm : 0 < m) (heven : 2 ∣ m) (hlt : m < frontier s t) :
    UsedBefore s.a (t+1) m := by
  classical
  by_contra hfree
  have := frontier_le s t m hm heven hfree
  omega

theorem frontier_ne_used (s : GreedySeq) {i t : ℕ} (hi : i ≤ t) :
    s.a i ≠ frontier s t := by
  intro he
  exact (frontier_spec s t).2.2 ⟨i, by omega, he⟩

theorem frontier_ge_four (s : GreedySeq) {t : ℕ} (ht : 1 ≤ t) :
    4 ≤ frontier s t := by
  have hp := frontier_spec s t
  have hne : frontier s t ≠ 2 := by
    intro he
    exact hp.2.2 ⟨1, by omega, s.seed_one.trans he.symm⟩
  obtain ⟨k, hk⟩ := hp.2.1
  omega

theorem next_after_even_le_frontier (s : GreedySeq) {i : ℕ}
    (heven : 2 ∣ s.a i) : s.a (i+1) ≤ frontier s i := by
  have hi : 1 ≤ i := by
    by_contra h
    have hz : i = 0 := by omega
    rw [hz, s.seed_zero] at heven
    norm_num at heven
  have hp := frontier_spec s i
  apply s.minimal (i+1) (by omega) (frontier s i) hp.1 hp.2.2
  simpa using (show SharedPrime (s.a i) (frontier s i) from
    ⟨2, Nat.prime_two, heven, hp.2.1⟩)

theorem next_after_even_lt_final_frontier (s : GreedySeq) {i t : ℕ}
    (hit : i < t) (heven : 2 ∣ s.a i) : s.a (i+1) < frontier s t := by
  have hle := (next_after_even_le_frontier s heven).trans
    (frontier_monotone s (by omega : i ≤ t))
  exact lt_of_le_of_ne hle (frontier_ne_used s (by omega))

theorem early_even_forces_down (s : GreedySeq) {i t : ℕ}
    (hit : i < t) (heven : 2 ∣ s.a i) (hearly : frontier s t < s.a i) :
    frontier s t ≤ s.a i ∧ s.a (i+1) < frontier s t :=
  ⟨hearly.le, next_after_even_lt_final_frontier s hit heven⟩

theorem unused_multiple_exists (s : GreedySeq) (q : ℕ) (hq : 0 < q) (t : ℕ) :
    ∃ m, 0 < m ∧ q ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  have hqone : 1 ≤ q := hq
  refine ⟨q*(M+1), Nat.mul_pos hq (by omega), Nat.dvd_mul_right q (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  have hmul : M+1 ≤ q*(M+1) := by nlinarith
  omega

noncomputable def multipleFrontier (s : GreedySeq) (q : ℕ) (hqpos : 0 < q)
    (t : ℕ) : ℕ := by
  classical
  exact Nat.find (unused_multiple_exists s q hqpos t)

theorem multipleFrontier_spec (s : GreedySeq) (q : ℕ) (hqpos : 0 < q) (t : ℕ) :
    0 < multipleFrontier s q hqpos t ∧ q ∣ multipleFrontier s q hqpos t ∧
      ¬ UsedBefore s.a (t+1) (multipleFrontier s q hqpos t) := by
  classical
  exact Nat.find_spec (unused_multiple_exists s q hqpos t)

theorem multipleFrontier_le (s : GreedySeq) (q : ℕ) (hqpos : 0 < q)
    (t m : ℕ) (hm : 0 < m) (hqm : q ∣ m)
    (hfree : ¬ UsedBefore s.a (t+1) m) : multipleFrontier s q hqpos t ≤ m := by
  classical
  exact Nat.find_min' (unused_multiple_exists s q hqpos t) ⟨hm, hqm, hfree⟩

theorem smaller_multiple_used_before_frontier (s : GreedySeq) (q : ℕ)
    (hqpos : 0 < q) {t m : ℕ} (hm : 0 < m) (hqm : q ∣ m)
    (hlt : m < multipleFrontier s q hqpos t) : UsedBefore s.a (t+1) m := by
  classical
  by_contra hfree
  have := multipleFrontier_le s q hqpos t m hm hqm hfree
  omega

theorem multipleFrontier_monotone (s : GreedySeq) (q : ℕ) (hqpos : 0 < q) :
    Monotone (multipleFrontier s q hqpos) := by
  intro t u htu
  have hu := multipleFrontier_spec s q hqpos u
  apply multipleFrontier_le s q hqpos t _ hu.1 hu.2.1
  rintro ⟨i, hi, he⟩
  exact hu.2.2 ⟨i, by omega, he⟩

theorem next_le_multipleFrontier (s : GreedySeq) {q i : ℕ} (hq : q.Prime)
    (hqi : q ∣ s.a i) : s.a (i+1) ≤ multipleFrontier s q hq.pos i := by
  have hi : 1 ≤ i := by
    by_contra h
    have hz : i = 0 := by omega
    rw [hz, s.seed_zero] at hqi
    have hqone : q = 1 := Nat.dvd_one.mp hqi
    have := hq.two_le
    omega
  have hp := multipleFrontier_spec s q hq.pos i
  apply s.minimal (i+1) (by omega) _ hp.1 hp.2.2
  simpa using (show SharedPrime (s.a i) (multipleFrontier s q hq.pos i) from
    ⟨q, hq, hqi, hp.2.1⟩)

theorem next_lt_final_multipleFrontier (s : GreedySeq) {q i t : ℕ}
    (hq : q.Prime) (hqi : q ∣ s.a i) (hit : i < t) :
    s.a (i+1) < multipleFrontier s q hq.pos t := by
  have hle := (next_le_multipleFrontier s hq hqi).trans
    (multipleFrontier_monotone s q hq.pos (by omega : i ≤ t))
  apply lt_of_le_of_ne hle
  intro he
  exact (multipleFrontier_spec s q hq.pos t).2.2 ⟨i+1, by omega, he⟩

noncomputable def multiple3Frontier (s : GreedySeq) (t : ℕ) : ℕ :=
  multipleFrontier s 3 (by omega) t

theorem multiple3Frontier_spec (s : GreedySeq) (t : ℕ) :
    0 < multiple3Frontier s t ∧ 3 ∣ multiple3Frontier s t ∧
      ¬ UsedBefore s.a (t+1) (multiple3Frontier s t) := by
  exact multipleFrontier_spec s 3 (by omega) t

theorem smaller_multiple3_used (s : GreedySeq) {t m : ℕ}
    (hm : 0 < m) (hthree : 3 ∣ m) (hlt : m < multiple3Frontier s t) :
    UsedBefore s.a (t+1) m := by
  exact smaller_multiple_used_before_frontier s 3 (by omega) hm hthree hlt

theorem multiple3Frontier_monotone (s : GreedySeq) : Monotone (multiple3Frontier s) := by
  exact multipleFrontier_monotone s 3 (by omega)

theorem multiple6_interval_card_le_earlyEvenCount (s : GreedySeq) (t : ℕ) :
    (Finset.Ico (frontier s t / 6 + 1) ((multiple3Frontier s t + 5) / 6)).card ≤
      earlyEvenCount s t := by
  classical
  unfold earlyEvenCount
  apply Finset.card_le_card_of_injOn (fun k : ℕ => 6*k)
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have he : frontier s t < 6*k := by omega
    have hb : 6*k < multiple3Frontier s t := by omega
    have hu := smaller_multiple3_used s (by omega : 0 < 6*k)
      (⟨2*k, by omega⟩ : 3 ∣ 6*k) hb
    obtain ⟨i, hi, hval⟩ := hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hval⟩, ?_⟩
    exact ⟨⟨3*k, by dsimp; omega⟩, he⟩
  · intro i _ j _ hij
    dsimp at hij
    omega

theorem multiple3Frontier_le_frontier_add (s : GreedySeq) (t : ℕ) :
    multiple3Frontier s t ≤ frontier s t + 6 * earlyEvenCount s t + 6 := by
  have hc := multiple6_interval_card_le_earlyEvenCount s t
  rw [Nat.card_Ico] at hc
  omega

theorem frontier_advance_of_only_new_even (s : GreedySeq) {u t : ℕ}
    (hut : u ≤ t)
    (hnew : ∀ i, u < i → i ≤ t → 2 ∣ s.a i → s.a i = frontier s u) :
    frontier s t ≤ frontier s u + 2 * earlyEvenCount s u + 2 := by
  classical
  have hc : (Finset.Ico (frontier s u / 2 + 1) (frontier s t / 2)).card ≤
      earlyEvenCount s u := by
    unfold earlyEvenCount
    apply Finset.card_le_card_of_injOn (fun k : ℕ => 2*k)
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have he : frontier s u < 2*k := by omega
      have hb : 2*k < frontier s t := by omega
      have hd : 2 ∣ 2*k := ⟨k, rfl⟩
      obtain ⟨i, hi, hval⟩ := smaller_even_used s (by omega : 0 < 2*k) hd hb
      have hiu : i ≤ u := by
        by_contra h
        have heq := hnew i (by omega) (by omega) (by rw [hval]; exact hd)
        omega
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hval⟩,
        hd, he⟩
    · intro i _ j _ hij
      dsimp at hij
      omega
  rw [Nat.card_Ico] at hc
  have hmono := frontier_monotone s hut
  obtain ⟨ku, hu⟩ := (frontier_spec s u).2.1
  obtain ⟨kt, ht⟩ := (frontier_spec s t).2.1
  omega

theorem frontier_advance_three (s : GreedySeq) (u : ℕ)
    (hfirst : s.a (u+1) = frontier s u)
    (hsecond : ¬ 2 ∣ s.a (u+2)) (hthird : ¬ 2 ∣ s.a (u+3)) :
    frontier s (u+3) ≤ frontier s u + 2 * earlyEvenCount s u + 2 := by
  apply frontier_advance_of_only_new_even s (by omega : u ≤ u+3)
  intro i hi hit heven
  have hc : i = u+1 ∨ i = u+2 ∨ i = u+3 := by omega
  rcases hc with rfl | rfl | rfl
  · exact hfirst
  · exact False.elim (hsecond heven)
  · exact False.elim (hthird heven)

theorem frontier_advance_prime_tick (s : GreedySeq) (u p : ℕ)
    (hp : p.Prime) (hpodd : p ≠ 2) (he : frontier s u = 2*p)
    (hfirst : s.a (u+1) = 2*p) (hsecond : s.a (u+2) = p)
    (hthird : s.a (u+3) = 3*p) :
    frontier s (u+3) ≤ 2*p + 2 * earlyEvenCount s u + 2 := by
  have hnp : ¬ 2 ∣ p := by
    intro hd
    exact hpodd ((hp.dvd_iff_eq (by omega : 2 ≠ 1)).mp hd)
  have hnp3 : ¬ 2 ∣ 3*p :=
    Nat.prime_two.not_dvd_mul (by decide : ¬ 2 ∣ 3) hnp
  have hb := frontier_advance_three s u (hfirst.trans he.symm)
    (by simpa only [hsecond] using hnp) (by simpa only [hthird] using hnp3)
  simpa only [he] using hb

theorem frontier_advance_tick_block (s : GreedySeq) {k p : ℕ} (hk : 3 ≤ k)
    (hfirst : s.a (k-2) = 2*p) (hsecond : ¬ 2 ∣ s.a (k-1))
    (hthird : ¬ 2 ∣ s.a k) (he : frontier s (k-3) = 2*p) :
    frontier s k ≤ 2*p + 2 * earlyEvenCount s (k-3) + 2 := by
  have h1 : k-3+1 = k-2 := by omega
  have h2 : k-3+2 = k-1 := by omega
  have h3 : k-3+3 = k := by omega
  have hb := frontier_advance_three s (k-3)
    (by rw [h1]; exact hfirst.trans he.symm)
    (by rwa [h2]) (by rwa [h3])
  simpa only [h3, he] using hb

end EKG
end

-- H  EKG.PrimeStructure
section
namespace EKG

def NewPrimeAt (s : GreedySeq) (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ s.a n ∧ ∀ i < n, ¬ p ∣ s.a i

theorem newPrime_two_seed (s : GreedySeq) : NewPrimeAt s 1 2 := by
  refine ⟨Nat.prime_two, by rw [s.seed_one], ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  rw [s.seed_zero]
  omega

theorem newPrime_index (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : 2 ≤ n := by
  have hp := h.1.two_le
  by_contra hn
  have hc : n = 0 ∨ n = 1 := by omega
  rcases hc with hc | hc <;> subst n
  · have hd := h.2.1
    rw [s.seed_zero] at hd
    have := Nat.le_of_dvd (by omega : 0 < 1) hd
    omega
  · have hd := h.2.1
    rw [s.seed_one] at hd
    have := Nat.le_of_dvd (by omega : 0 < 2) hd
    omega

theorem newPrime_unused_multiple (s : GreedySeq) {n p k : ℕ}
    (h : NewPrimeAt s n p) : ¬ UsedBefore s.a n (k*p) := by
  rintro ⟨i, hi, he⟩
  apply h.2.2 i hi
  rw [he]
  exact Nat.dvd_mul_left p k

theorem term_unused (s : GreedySeq) (n : ℕ) : ¬ UsedBefore s.a n (s.a n) := by
  rintro ⟨i, hi, he⟩
  have := s.injective he
  omega

theorem firstMultiple_eq_mul (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ s.a (n-1) ∧ s.a n = q*p ∧ q ≠ p := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, hqm⟩ := s.eligible n hn
  have hqp : q ≠ p := by
    intro he
    subst q
    exact h.2.2 (n-1) (by omega) hqb
  have hprod : q*p ∣ s.a n := by
    obtain ⟨k, hk⟩ := h.2.1
    have hqk : q ∣ k := by
      rcases hq.dvd_mul.mp (hk ▸ hqm) with hqdiv | hqdiv
      · rcases (Nat.dvd_prime h.1).mp hqdiv with he | he
        · exact (hq.ne_one he).elim
        · exact (hqp he).elim
      · exact hqdiv
    obtain ⟨l, hl⟩ := hqk
    refine ⟨l, ?_⟩
    rw [hk, hl]
    ring
  have hlo : q*p ≤ s.a n := Nat.le_of_dvd (s.positive n) hprod
  have hhi : s.a n ≤ q*p := s.minimal n hn (q*p)
    (Nat.mul_pos hq.pos h.1.pos) (newPrime_unused_multiple s h)
    ⟨q, hq, hqb, Nat.dvd_mul_right q p⟩
  exact ⟨q, hq, hqb, le_antisymm hhi hlo, hqp⟩

theorem firstMultiple_composite (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    1 < s.a n ∧ ¬ (s.a n).Prime := by
  obtain ⟨q, hq, _, heq, _⟩ := firstMultiple_eq_mul s h hp2
  have hq2 := hq.two_le
  have hp := h.1.two_le
  refine ⟨by rw [heq]; nlinarith, ?_⟩
  apply Nat.not_prime_of_dvd_of_lt h.2.1 hp
  rw [heq]
  nlinarith

theorem firstMultiple_next_prime (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : s.a (n+1) = p := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, heq, hqp⟩ := firstMultiple_eq_mul s h hp2
  have hunused : ¬ UsedBefore s.a (n+1) p := by
    rintro ⟨i, hi, he⟩
    by_cases hin : i < n
    · apply h.2.2 i hin
      rw [he]
    · have hi' : i = n := by omega
      subst i
      rw [he] at heq
      have htwo := hq.two_le
      have hp := h.1.pos
      nlinarith
  have hprev : n+1-1 = n := by omega
  have hle : s.a (n+1) ≤ p := by
    apply s.minimal (n+1) (by omega) p h.1.pos hunused
    rw [hprev]
    exact ⟨p, h.1, h.2.1, dvd_refl p⟩
  obtain ⟨r, hr, hrc, hrnext⟩ := s.eligible (n+1) (by omega)
  rw [hprev, heq] at hrc
  rcases hr.dvd_mul.mp hrc with hrq | hrp
  · rcases (Nat.dvd_prime hq).mp hrq with he | he
    · exact (hr.ne_one he).elim
    · subst r
      have hfree : ¬ UsedBefore s.a n (s.a (n+1)) := by
        rintro ⟨i, hi, hei⟩
        have := s.injective hei
        omega
      have hbad := s.minimal n hn (s.a (n+1)) (s.positive (n+1)) hfree
        ⟨q, hq, hqb, hrnext⟩
      rw [heq] at hbad
      have htwo := hq.two_le
      have hp := h.1.pos
      nlinarith
  · rcases (Nat.dvd_prime h.1).mp hrp with he | he
    · exact (hr.ne_one he).elim
    · subst r
      exact le_antisymm hle (Nat.le_of_dvd (s.positive (n+1)) hrnext)

theorem smaller_divisor_seen (s : GreedySeq) {n p r : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hr : 0 < r) (hrp : r < p) :
    ∃ i < n, r ∣ s.a i := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  by_contra hnone
  have hfree : ¬ UsedBefore s.a n (q*r) := by
    rintro ⟨i, hi, hei⟩
    apply hnone
    refine ⟨i, hi, ?_⟩
    rw [hei]
    exact Nat.dvd_mul_left r q
  have hbad := s.minimal n hn (q*r) (Nat.mul_pos hq.pos hr) hfree
    ⟨q, hq, hqb, Nat.dvd_mul_right q r⟩
  rw [heq] at hbad
  have hqpos := hq.pos
  nlinarith

theorem prior_prime_lt (s : GreedySeq) {n p i r : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hi : i < n)
    (hr : r.Prime) (hrdiv : r ∣ s.a i) : r < p := by
  by_cases hr2 : r = 2
  · have hp := h.1.two_le
    omega
  by_contra hnot
  have hne : r ≠ p := by
    intro he
    subst r
    exact h.2.2 i hi hrdiv
  have hpr : p < r := by omega
  have hex : ∃ j, r ∣ s.a j := ⟨i, hrdiv⟩
  let j := Nat.find hex
  have hji : j ≤ i := Nat.find_min' hex hrdiv
  have hnewr : NewPrimeAt s j r := by
    refine ⟨hr, Nat.find_spec hex, ?_⟩
    intro k hk
    exact Nat.find_min hex hk
  obtain ⟨k, hkj, hkdiv⟩ := smaller_divisor_seen s hnewr hr2 h.1.pos hpr
  exact h.2.2 k (by omega) hkdiv

theorem firstMultiple_factor_lt (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ q ∣ s.a (n-1) ∧ s.a n = q*p := by
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  have hn := newPrime_index s h hp2
  exact ⟨q, hq, prior_prime_lt s h hp2 (by omega) hq hqb, hqb, heq⟩

theorem lower_multiple_used (s : GreedySeq) {n p q k : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hq : q.Prime)
    (hqb : q ∣ s.a (n-1)) (heq : s.a n = q*p)
    (hk : 0 < k) (hkp : k < p) : UsedBefore s.a n (q*k) := by
  by_contra hfree
  have hbad := s.minimal n (newPrime_index s h hp2) (q*k)
    (Nat.mul_pos hq.pos hk) hfree ⟨q, hq, hqb, Nat.dvd_mul_right q k⟩
  rw [heq] at hbad
  have hqpos := hq.pos
  nlinarith

theorem primeFactor_lt_absent (s : GreedySeq) {p i r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (habs : ∀ n, ¬ p ∣ s.a n)
    (hr : r.Prime) (hrdiv : r ∣ s.a i) : r < p := by
  by_cases hr2 : r = 2
  · have hp' := hp.two_le
    omega
  by_contra hnot
  have hne : r ≠ p := by
    intro he
    subst r
    exact habs i hrdiv
  have hpr : p < r := by omega
  have hex : ∃ j, r ∣ s.a j := ⟨i, hrdiv⟩
  have hnew : NewPrimeAt s (Nat.find hex) r := by
    refine ⟨hr, Nat.find_spec hex, ?_⟩
    intro k hk
    exact Nat.find_min hex hk
  obtain ⟨k, _, hkdiv⟩ := smaller_divisor_seen s hnew hr2 hp.pos hpr
  exact habs k hkdiv

theorem bounded_if_prime_absent (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (habs : ∀ n, ¬ p ∣ s.a n) :
    ∀ n, s.a n < p*p+1 := by
  intro n
  by_cases hn : 2 ≤ n
  · obtain ⟨r, hr, hrprev, _⟩ := s.eligible n hn
    have hrp := primeFactor_lt_absent s hp hp2 habs hr hrprev
    have hfree : ¬ UsedBefore s.a n (r*p) := by
      rintro ⟨i, _, hei⟩
      apply habs i
      rw [hei]
      exact Nat.dvd_mul_left p r
    have hle := s.minimal n hn (r*p) (Nat.mul_pos hr.pos hp.pos) hfree
      ⟨r, hr, hrprev, Nat.dvd_mul_right r p⟩
    nlinarith
  · have hc : n = 0 ∨ n = 1 := by omega
    have hp' := hp.two_le
    rcases hc with hc | hc <;> subst n
    · rw [s.seed_zero]; nlinarith
    · rw [s.seed_one]; nlinarith

theorem every_prime_introduced (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) : ∃ n, NewPrimeAt s n p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, newPrime_two_seed s⟩
  have hex : ∃ n, p ∣ s.a n := by
    by_contra hnone
    have habs : ∀ n, ¬ p ∣ s.a n := by
      intro n hn
      exact hnone ⟨n, hn⟩
    have hbound := bounded_if_prime_absent s hp hp2 habs
    let f : ℕ → Fin (p*p+1) := fun n => ⟨s.a n, hbound n⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply s.injective
      exact congrArg Fin.val hij
    have : Finite ℕ := Finite.of_injective f hf
    exact not_finite ℕ
  refine ⟨Nat.find hex, hp, Nat.find_spec hex, ?_⟩
  intro i hi
  exact Nat.find_min hex hi

theorem every_prime_occurs (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) : ∃ n, s.a n = p := by
  by_cases hp2 : p = 2
  · exact ⟨1, s.seed_one.trans hp2.symm⟩
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  exact ⟨n+1, firstMultiple_next_prime s hn hp2⟩

theorem primeOccurrenceIntro (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ NewPrimeAt s (i-1) p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hnext := firstMultiple_next_prime s hn hp2
  have hindex : n+1 = i := s.injective (hnext.trans heq.symm)
  have hn2 := newPrime_index s hn hp2
  refine ⟨by omega, ?_⟩
  have he : i-1 = n := by omega
  simpa [he] using hn

theorem newPrime_order (s : GreedySeq) {n m p r : ℕ}
    (hp : NewPrimeAt s n p) (hr : NewPrimeAt s m r) (hpr : p < r) : n < m := by
  have hr2 : r ≠ 2 := by have := hp.1.two_le; omega
  obtain ⟨i, him, hdiv⟩ := smaller_divisor_seen s hr hr2 hp.1.pos hpr
  by_contra hnot
  exact hp.2.2 i (by omega) hdiv

end EKG
end

-- H  EKG.PrimeStructurePermutation
section
namespace EKG

theorem every_positive_divisor_has_multiple (s : GreedySeq) {d : ℕ}
    (hd : 0 < d) : ∃ n, d ∣ s.a n := by
  obtain ⟨p, hpd, hp⟩ := Nat.exists_infinite_primes (d+3)
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  obtain ⟨i, _, hi⟩ := smaller_divisor_seen s hn (by omega) hd (by omega)
  exact ⟨i, hi⟩

theorem multiples_unbounded (s : GreedySeq) {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ∃ n, d ∣ s.a n ∧ M < s.a n := by
  obtain ⟨n, hn⟩ := every_positive_divisor_has_multiple s
    (Nat.mul_pos hd (by omega : 0 < M+1))
  have hlo := Nat.le_of_dvd (s.positive n) hn
  refine ⟨n, dvd_trans (Nat.dvd_mul_right d (M+1)) hn, ?_⟩
  nlinarith

theorem every_positive_occurs (s : GreedySeq) {m : ℕ} (hm : 0 < m) :
    ∃ n, s.a n = m := by
  classical
  by_cases hm1 : m = 1
  · exact ⟨0, s.seed_zero.trans hm1.symm⟩
  by_contra hnone
  have hfree : ∀ n, ¬ UsedBefore s.a n m := by
    rintro n ⟨i, _, hi⟩
    exact hnone ⟨i, hi⟩
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  let D := {n : ℕ // m ∣ s.a n}
  have hnext : ∀ n : D, s.a (n.val+1) ≤ m := by
    intro n
    have hn : 1 ≤ n.val := by
      by_contra hn
      have hn0 : n.val = 0 := by omega
      have hd := n.property
      rw [hn0, s.seed_zero] at hd
      have := Nat.le_of_dvd (by omega : 0 < 1) hd
      omega
    apply s.minimal (n.val+1) (by omega) m hm (hfree _)
    have he : n.val+1-1 = n.val := by omega
    rw [he]
    exact ⟨p, hp, dvd_trans hpm n.property, hpm⟩
  let f : D → Fin (m+1) := fun n => ⟨s.a (n.val+1), by have := hnext n; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : s.a (i.val+1) = s.a (j.val+1) := congrArg Fin.val hij
    have he' := s.injective he
    apply Subtype.ext
    omega
  have : Finite D := Finite.of_injective f hf
  let _ : Fintype D := Fintype.ofFinite D
  let M := Finset.univ.sup (fun n : D => s.a n.val)
  obtain ⟨n, hdiv, hlarge⟩ := multiples_unbounded s hm M
  have hbound : s.a n ≤ M :=
    Finset.le_sup (f := fun n : D => s.a n.val) (Finset.mem_univ (⟨n, hdiv⟩ : D))
  omega

theorem positive_occurs_unique (s : GreedySeq) {m : ℕ} (hm : 0 < m) :
    ∃! n, s.a n = m := by
  obtain ⟨n, hn⟩ := every_positive_occurs s hm
  exact ⟨n, hn, fun i hi => s.injective (hi.trans hn.symm)⟩

theorem actualA_positive_occurs_unique {m : ℕ} (hm : 0 < m) :
    ∃! n, actualA n = m := positive_occurs_unique canonical hm

end EKG
end

-- H  EKG.Clock
section
namespace EKG

theorem finite_positive_interval_eventually_used (s : GreedySeq) (B : ℕ) :
    ∃ T, ∀ t, T ≤ t → ∀ m, 0 < m → m ≤ B → UsedBefore s.a (t+1) m := by
  classical
  let hit := fun j : ℕ => Nat.find (every_positive_occurs s (Nat.succ_pos j))
  let T := (Finset.range B).sup hit
  refine ⟨T, ?_⟩
  intro t ht m hm hB
  have hindex : m-1 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
  have hbound : hit (m-1) ≤ T := Finset.le_sup hindex
  have hval : s.a (hit (m-1)) = m := by
    have h := Nat.find_spec (every_positive_occurs s (Nat.succ_pos (m-1)))
    have he : m-1+1 = m := by omega
    simpa only [hit, Nat.succ_eq_add_one, he] using h
  exact ⟨hit (m-1), by omega, hval⟩

theorem frontier_eventually_gt (s : GreedySeq) (B : ℕ) :
    ∃ T, ∀ t, T ≤ t → B < frontier s t := by
  obtain ⟨T, hT⟩ := finite_positive_interval_eventually_used s B
  refine ⟨T, ?_⟩
  intro t ht
  by_contra h
  have hp := frontier_spec s t
  exact hp.2.2 (hT t ht _ hp.1 (by omega))

theorem frontier_unbounded (s : GreedySeq) (B : ℕ) :
    ∃ t, B < frontier s t := by
  obtain ⟨T, hT⟩ := frontier_eventually_gt s B
  exact ⟨T, hT T le_rfl⟩

theorem frontier_tendsto_atTop (s : GreedySeq) :
    Filter.Tendsto (frontier s) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨T, hT⟩ := frontier_eventually_gt s B
  exact ⟨T, fun t ht => (hT t ht).le⟩

theorem actual_frontier_tendsto_atTop :
    Filter.Tendsto (frontier canonical) Filter.atTop Filter.atTop :=
  frontier_tendsto_atTop canonical

theorem multipleFrontier_eventually_gt (s : GreedySeq) (q : ℕ)
    (hqpos : 0 < q) (B : ℕ) :
    ∃ T, ∀ t, T ≤ t → B < multipleFrontier s q hqpos t := by
  obtain ⟨T, hT⟩ := finite_positive_interval_eventually_used s B
  refine ⟨T, ?_⟩
  intro t ht
  by_contra h
  have hp := multipleFrontier_spec s q hqpos t
  exact hp.2.2 (hT t ht _ hp.1 (by omega))

theorem multipleFrontier_tendsto_atTop (s : GreedySeq) (q : ℕ) (hqpos : 0 < q) :
    Filter.Tendsto (multipleFrontier s q hqpos) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨T, hT⟩ := multipleFrontier_eventually_gt s q hqpos B
  exact ⟨T, fun t ht => (hT t ht).le⟩

namespace Clock

noncomputable def usedValues (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (t+1)).image s.a

theorem mem_usedValues (s : GreedySeq) (t m : ℕ) :
    m ∈ usedValues s t ↔ UsedBefore s.a (t+1) m := by
  classical
  simp only [usedValues, Finset.mem_image, Finset.mem_range, UsedBefore]

theorem usedValues_card (s : GreedySeq) (t : ℕ) :
    (usedValues s t).card = t+1 := by
  classical
  rw [usedValues, Finset.card_image_of_injective _ s.injective, Finset.card_range]

theorem usedValues_positive (s : GreedySeq) {t m : ℕ} (hm : m ∈ usedValues s t) :
    0 < m := by
  obtain ⟨i, _, hi⟩ := (mem_usedValues s t m).mp hm
  exact hi ▸ s.positive i

theorem frontier_not_mem_usedValues (s : GreedySeq) (t : ℕ) :
    frontier s t ∉ usedValues s t := by
  intro hm
  exact (frontier_spec s t).2.2 ((mem_usedValues s t _).mp hm)

noncomputable def usedBelow (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (usedValues s t).filter (fun m => m < frontier s t)

noncomputable def usedAbove (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (usedValues s t).filter (fun m => frontier s t < m)

noncomputable def missingBelow (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact Finset.Ico 1 (frontier s t) \ usedValues s t

noncomputable def oddAbove (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (usedValues s t).filter (fun m => ¬ 2 ∣ m ∧ frontier s t < m)

noncomputable def missingPrimes (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (missingBelow s t).filter Nat.Prime

noncomputable def holes (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (missingBelow s t).filter (fun m => ¬ m.Prime)

noncomputable def tickAbove (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) : Finset ℕ := by
  classical
  exact (oddAbove s t).filter tick

noncomputable def nonTickOddAbove (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) : Finset ℕ := by
  classical
  exact (oddAbove s t).filter (fun m => ¬ tick m)

theorem smaller_even_mem_usedValues (s : GreedySeq) {t m : ℕ}
    (hm : 0 < m) (heven : 2 ∣ m) (hlt : m < frontier s t) :
    m ∈ usedValues s t :=
  (mem_usedValues s t m).mpr (smaller_even_used s hm heven hlt)

theorem frontier_le_twice_time_add_two (s : GreedySeq) (t : ℕ) :
    frontier s t ≤ 2*(t+2) := by
  classical
  have hc : (Finset.Ico 1 (frontier s t / 2)).card ≤ (usedValues s t).card := by
    apply Finset.card_le_card_of_injOn (fun k : ℕ => 2*k)
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      change 2*k ∈ usedValues s t
      exact smaller_even_mem_usedValues s (by omega) ⟨k, rfl⟩ (by omega)
    · intro i _ j _ hij
      dsimp at hij
      omega
  rw [Nat.card_Ico, usedValues_card] at hc
  obtain ⟨k, hk⟩ := (frontier_spec s t).2.1
  omega

theorem missingBelow_spec (s : GreedySeq) {t m : ℕ} (hm : m ∈ missingBelow s t) :
    1 < m ∧ m < frontier s t ∧ ¬ 2 ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  classical
  obtain ⟨hinterval, hfree⟩ := Finset.mem_sdiff.mp hm
  obtain ⟨hpos, hlt⟩ := Finset.mem_Ico.mp hinterval
  have hnot : ¬ UsedBefore s.a (t+1) m :=
    fun hu => hfree ((mem_usedValues s t m).mpr hu)
  have hne : m ≠ 1 := by
    intro he
    apply hnot
    exact ⟨0, by omega, s.seed_zero.trans he.symm⟩
  refine ⟨by omega, hlt, ?_, hnot⟩
  intro heven
  exact hnot (smaller_even_used s (by omega) heven hlt)

theorem holes_spec (s : GreedySeq) {t m : ℕ} (hm : m ∈ holes s t) :
    1 < m ∧ ¬ m.Prime ∧ ¬ 2 ∣ m ∧ m < frontier s t ∧
      ¬ UsedBefore s.a (t+1) m := by
  classical
  obtain ⟨hmissing, hnp⟩ := Finset.mem_filter.mp hm
  have hs := missingBelow_spec s hmissing
  exact ⟨hs.1, hnp, hs.2.2.1, hs.2.1, hs.2.2.2⟩

theorem used_below_above_card (s : GreedySeq) (t : ℕ) :
    (usedBelow s t).card + (usedAbove s t).card = t+1 := by
  classical
  have hfilter : (usedValues s t).filter (fun m => ¬ m < frontier s t) =
      usedAbove s t := by
    ext m
    simp only [usedAbove, Finset.mem_filter]
    constructor
    · rintro ⟨hm, hge⟩
      have hne : m ≠ frontier s t := by
        intro he
        exact frontier_not_mem_usedValues s t (he ▸ hm)
      exact ⟨hm, by omega⟩
    · rintro ⟨hm, hgt⟩
      exact ⟨hm, by omega⟩
  have hc := Finset.card_filter_add_card_filter_not (s := usedValues s t)
    (fun m => m < frontier s t)
  rw [hfilter, usedValues_card] at hc
  exact hc

theorem used_below_missing_card (s : GreedySeq) (t : ℕ) :
    (usedBelow s t).card + (missingBelow s t).card = frontier s t - 1 := by
  classical
  have heq : usedBelow s t = Finset.Ico 1 (frontier s t) ∩ usedValues s t := by
    ext m
    simp only [usedBelow, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hlt⟩
      exact ⟨⟨usedValues_positive s hm, hlt⟩, hm⟩
    · rintro ⟨⟨_, hlt⟩, hm⟩
      exact ⟨hm, hlt⟩
  have hc := Finset.card_sdiff_add_card_inter (Finset.Ico 1 (frontier s t))
    (usedValues s t)
  rw [← heq, Nat.card_Ico] at hc
  change (missingBelow s t).card + (usedBelow s t).card = frontier s t - 1 at hc
  omega

theorem even_odd_above_card (s : GreedySeq) (t : ℕ) :
    earlyEvenCount s t + (oddAbove s t).card = (usedAbove s t).card := by
  classical
  have heq : (usedAbove s t).filter (fun m => 2 ∣ m) =
      (usedValues s t).filter (fun m => 2 ∣ m ∧ frontier s t < m) := by
    ext m
    simp only [usedAbove, Finset.mem_filter]
    tauto
  have hoq : (usedAbove s t).filter (fun m => ¬ 2 ∣ m) = oddAbove s t := by
    ext m
    simp only [usedAbove, oddAbove, Finset.mem_filter]
    tauto
  have hc := Finset.card_filter_add_card_filter_not (s := usedAbove s t) (fun m => 2 ∣ m)
  rw [heq, hoq] at hc
  exact hc

theorem missing_prime_holes_card (s : GreedySeq) (t : ℕ) :
    (missingPrimes s t).card + (holes s t).card = (missingBelow s t).card := by
  classical
  exact Finset.card_filter_add_card_filter_not (s := missingBelow s t) Nat.Prime

theorem tick_nontick_odd_above_card (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) :
    (tickAbove s t tick).card + (nonTickOddAbove s t tick).card = (oddAbove s t).card := by
  classical
  exact Finset.card_filter_add_card_filter_not (s := oddAbove s t) tick

theorem clock_balance (s : GreedySeq) (t : ℕ) :
    t+1 + (missingBelow s t).card + 1 =
      frontier s t + earlyEvenCount s t + (oddAbove s t).card := by
  have hused := used_below_above_card s t
  have hmissing := used_below_missing_card s t
  have habove := even_odd_above_card s t
  have hp := (frontier_spec s t).1
  omega

theorem clock_identity (s : GreedySeq) (t : ℕ) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + ((missingBelow s t).card : ℤ) - (earlyEvenCount s t : ℤ) -
        ((oddAbove s t).card : ℤ) := by
  have h := clock_balance s t
  omega

theorem clock_identity_prime_holes (s : GreedySeq) (t : ℕ) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + ((missingPrimes s t).card : ℤ) + ((holes s t).card : ℤ) -
        (earlyEvenCount s t : ℤ) - ((oddAbove s t).card : ℤ) := by
  have h := clock_identity s t
  have hp := missing_prime_holes_card s t
  omega

theorem clock_identity_with_ticks (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + ((missingPrimes s t).card : ℤ) - ((tickAbove s t tick).card : ℤ) +
        ((holes s t).card : ℤ) - (earlyEvenCount s t : ℤ) -
        ((nonTickOddAbove s t tick).card : ℤ) := by
  have h := clock_identity_prime_holes s t
  have ht := tick_nontick_odd_above_card s t tick
  omega

theorem clock_identity_from_interval_counts (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) (primeInterval tickInterval primeError tickError : ℕ)
    (hprime : (missingPrimes s t).card = primeInterval + primeError)
    (htick : (tickAbove s t tick).card + tickError = tickInterval) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + (primeInterval : ℤ) - (tickInterval : ℤ) + ((holes s t).card : ℤ) -
        (earlyEvenCount s t : ℤ) - ((nonTickOddAbove s t tick).card : ℤ) +
        ((primeError + tickError : ℕ) : ℤ) := by
  have h := clock_identity_with_ticks s t tick
  omega

theorem missingPrimes_card_le_primeCounting (s : GreedySeq) (t : ℕ) :
    (missingPrimes s t).card ≤ Nat.primeCounting (frontier s t) := by
  classical
  calc
    (missingPrimes s t).card ≤ ((frontier s t + 1).primesBelow).card := by
      apply Finset.card_le_card
      intro m hm
      obtain ⟨hmissing, hp⟩ := Finset.mem_filter.mp hm
      have hs := missingBelow_spec s hmissing
      exact Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
    _ = Nat.primeCounting (frontier s t) := by
      rw [Nat.primesBelow_card_eq_primeCounting']
      rfl

theorem nonTickOddAbove_card_le_span (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) (Top : ℕ)
    (hTop : ∀ m ∈ nonTickOddAbove s t tick, m ≤ Top) :
    (nonTickOddAbove s t tick).card ≤ Top - frontier s t := by
  classical
  calc
    (nonTickOddAbove s t tick).card ≤ (Finset.Ioc (frontier s t) Top).card := by
      apply Finset.card_le_card
      intro m hm
      have hodd := (Finset.mem_filter.mp hm).1
      have hhigh := (Finset.mem_filter.mp hodd).2.2
      exact Finset.mem_Ioc.mpr ⟨hhigh, hTop m hm⟩
    _ = Top - frontier s t := Nat.card_Ioc (frontier s t) Top

theorem clock_abs_le_counts (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) :
    |(frontier s t : ℤ) - ((t+1 : ℕ) : ℤ)| ≤
      1 + ((missingPrimes s t).card : ℤ) + ((holes s t).card : ℤ) +
        (earlyEvenCount s t : ℤ) + ((tickAbove s t tick).card : ℤ) +
        ((nonTickOddAbove s t tick).card : ℤ) := by
  have h := clock_identity_with_ticks s t tick
  apply abs_le.mpr
  constructor <;> omega

theorem clock_abs_le_prime_and_span (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) (Top : ℕ)
    (hTick : (tickAbove s t tick).card ≤ Nat.primeCounting (frontier s t))
    (hTop : ∀ m ∈ nonTickOddAbove s t tick, m ≤ Top) :
    |(frontier s t : ℤ) - ((t+1 : ℕ) : ℤ)| ≤
      1 + 2 * (Nat.primeCounting (frontier s t) : ℤ) + ((holes s t).card : ℤ) +
        (earlyEvenCount s t : ℤ) + ((Top - frontier s t : ℕ) : ℤ) := by
  have h := clock_abs_le_counts s t tick
  have hp := missingPrimes_card_le_primeCounting s t
  have hspan := nonTickOddAbove_card_le_span s t tick Top hTop
  omega

end Clock
end EKG
end

-- H  EKG.PrimeStructureLocal
section
namespace EKG

theorem unused_prime_multiple_exists (s : GreedySeq) (t p : ℕ) (hp : 0 < p) :
    ∃ m, 0 < m ∧ p ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  refine ⟨p*(M+1), Nat.mul_pos hp (by omega), Nat.dvd_mul_right p (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  nlinarith

noncomputable def leastUnusedMultiple (s : GreedySeq) (t p : ℕ) (hp : 0 < p) : ℕ := by
  classical
  exact Nat.find (unused_prime_multiple_exists s t p hp)

theorem leastUnusedMultiple_spec (s : GreedySeq) (t p : ℕ) (hp : 0 < p) :
    0 < leastUnusedMultiple s t p hp ∧ p ∣ leastUnusedMultiple s t p hp ∧
      ¬ UsedBefore s.a (t+1) (leastUnusedMultiple s t p hp) := by
  classical
  exact Nat.find_spec (unused_prime_multiple_exists s t p hp)

theorem leastUnusedMultiple_le (s : GreedySeq) {t p m : ℕ} (hp : 0 < p)
    (hm : 0 < m) (hdiv : p ∣ m) (hfree : ¬ UsedBefore s.a (t+1) m) :
    leastUnusedMultiple s t p hp ≤ m := by
  classical
  exact Nat.find_min' (unused_prime_multiple_exists s t p hp) ⟨hm, hdiv, hfree⟩

theorem next_le_leastUnusedMultiple (s : GreedySeq) {t p : ℕ}
    (ht : 1 ≤ t) (hp : p.Prime) (hdiv : p ∣ s.a t) :
    s.a (t+1) ≤ leastUnusedMultiple s t p hp.pos := by
  have hb := leastUnusedMultiple_spec s t p hp.pos
  apply s.minimal (t+1) (by omega) _ hb.1 hb.2.2
  have he : t+1-1 = t := by omega
  rw [he]
  exact ⟨p, hp, hdiv, hb.2.1⟩

theorem after_prime_eq_leastUnusedMultiple (s : GreedySeq) {t p : ℕ}
    (ht : 1 ≤ t) (hp : p.Prime) (heq : s.a t = p) :
    s.a (t+1) = leastUnusedMultiple s t p hp.pos := by
  apply le_antisymm (next_le_leastUnusedMultiple s ht hp (heq ▸ dvd_refl p))
  apply leastUnusedMultiple_le s hp.pos (s.positive _) _ (term_unused s _)
  obtain ⟨r, hr, hrprev, hrnext⟩ := s.eligible (t+1) (by omega)
  have he : t+1-1 = t := by omega
  rw [he, heq] at hrprev
  rcases (Nat.dvd_prime hp).mp hrprev with he | he
  · exact (hr.ne_one he).elim
  · simpa [he] using hrnext

theorem after_prime_eq_multiple (s : GreedySeq) {t p k : ℕ}
    (ht : 1 ≤ t) (hp : p.Prime) (heq : s.a t = p) (hk : 0 < k)
    (hfree : ¬ UsedBefore s.a (t+1) (k*p))
    (hsmall : ∀ j, 0 < j → j < k → UsedBefore s.a (t+1) (j*p)) :
    s.a (t+1) = k*p := by
  have hprev : t+1-1 = t := by omega
  have hle : s.a (t+1) ≤ k*p := by
    apply s.minimal (t+1) (by omega) _ (Nat.mul_pos hk hp.pos) hfree
    rw [hprev, heq]
    exact ⟨p, hp, dvd_refl p, Nat.dvd_mul_left p k⟩
  obtain ⟨r, hr, hrprev, hrnext⟩ := s.eligible (t+1) (by omega)
  rw [hprev, heq] at hrprev
  have hrp : r = p := by
    rcases (Nat.dvd_prime hp).mp hrprev with he | he
    · exact (hr.ne_one he).elim
    · exact he
  subst r
  obtain ⟨j, hj⟩ := hrnext
  have hpos := s.positive (t+1)
  have hp0 := hp.pos
  have hj0 : 0 < j := by
    by_contra h
    have hjz : j = 0 := by omega
    rw [hjz, Nat.mul_zero] at hj
    omega
  have hjk : k ≤ j := by
    by_contra h
    have hu := hsmall j hj0 (by omega)
    apply term_unused s (t+1)
    simpa [hj, Nat.mul_comm] using hu
  apply le_antisymm hle
  nlinarith

theorem prime_multiples_after_prime (s : GreedySeq) {n p q x : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = q*p)
    (hx : p ∣ x) :
    UsedBefore s.a (n+2) x ↔ x = q*p ∨ x = p := by
  have hnext := firstMultiple_next_prime s h hp2
  constructor
  · rintro ⟨i, hi, hei⟩
    by_cases hin : i < n
    · exact (h.2.2 i hin (hei ▸ hx)).elim
    · have hc : i = n ∨ i = n+1 := by omega
      rcases hc with hc | hc <;> subst i
      · exact Or.inl (hei.symm.trans heq)
      · exact Or.inr (hei.symm.trans hnext)
  · rintro (hx | hx)
    · exact ⟨n, by omega, heq.trans hx.symm⟩
    · exact ⟨n+1, by omega, hnext.trans hx.symm⟩

theorem firstMultiple_next_three_of_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    s.a (n+2) = 3*p := by
  have hp0 := h.1.pos
  have hnext := firstMultiple_next_prime s h hp2
  have hfree : ¬ UsedBefore s.a (n+2) (3*p) := by
    rw [prime_multiples_after_prime s h hp2 heq (Nat.dvd_mul_left p 3)]
    omega
  have hsmall : ∀ j, 0 < j → j < 3 → UsedBefore s.a (n+2) (j*p) := by
    intro j hj hj3
    have hc : j = 1 ∨ j = 2 := by omega
    rcases hc with hc | hc <;> subst j
    · exact ⟨n+1, by omega, by simpa using hnext⟩
    · exact ⟨n, by omega, heq⟩
  have hr := after_prime_eq_multiple s (t := n+1) (by omega) h.1 hnext
    (by omega : 0 < 3) hfree hsmall
  simpa [Nat.add_assoc] using hr

theorem firstMultiple_next_twice_of_not_twice (s : GreedySeq) {n p q : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (heq : s.a n = q*p) : s.a (n+2) = 2*p := by
  have hp0 := h.1.pos
  have hnext := firstMultiple_next_prime s h hp2
  have hfree : ¬ UsedBefore s.a (n+2) (2*p) := by
    rw [prime_multiples_after_prime s h hp2 heq (Nat.dvd_mul_left p 2)]
    rintro (he | he)
    · have : q = 2 := by nlinarith
      exact hq2 this
    · omega
  have hsmall : ∀ j, 0 < j → j < 2 → UsedBefore s.a (n+2) (j*p) := by
    intro j hj hj2
    have : j = 1 := by omega
    subst j
    exact ⟨n+1, by omega, by simpa using hnext⟩
  have hr := after_prime_eq_multiple s (t := n+1) (by omega) h.1 hnext
    (by omega : 0 < 2) hfree hsmall
  simpa [Nat.add_assoc] using hr

theorem prime_multiples_after_tick (s : GreedySeq) {n p x : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) (hx : p ∣ x) :
    UsedBefore s.a (n+3) x ↔ x = 2*p ∨ x = p ∨ x = 3*p := by
  have htick := firstMultiple_next_three_of_twice s h hp2 heq
  constructor
  · rintro ⟨i, hi, hei⟩
    by_cases hin : i < n+2
    · have hu := (prime_multiples_after_prime s h hp2 heq hx).mp ⟨i, hin, hei⟩
      rcases hu with hu | hu
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
    · have : i = n+2 := by omega
      subst i
      exact Or.inr (Or.inr (hei.symm.trans htick))
  · rintro (hx | hx | hx)
    · exact ⟨n, by omega, heq.trans hx.symm⟩
    · exact ⟨n+1, by omega, (firstMultiple_next_prime s h hp2).trans hx.symm⟩
    · exact ⟨n+2, by omega, htick.trans hx.symm⟩

theorem leastUnusedMultiple_after_tick (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    leastUnusedMultiple s (n+2) p h.1.pos = 4*p := by
  have hp0 := h.1.pos
  have hfree : ¬ UsedBefore s.a (n+3) (4*p) := by
    rw [prime_multiples_after_tick s h hp2 heq (Nat.dvd_mul_left p 4)]
    omega
  have hle : leastUnusedMultiple s (n+2) p h.1.pos ≤ 4*p := by
    apply leastUnusedMultiple_le s h.1.pos (by omega) (Nat.dvd_mul_left p 4)
    simpa [Nat.add_assoc] using hfree
  have hb := leastUnusedMultiple_spec s (n+2) p h.1.pos
  obtain ⟨k, hk⟩ := hb.2.1
  have hk4 : 4 ≤ k := by
    by_contra hnot
    have hk0 : 0 < k := by
      by_contra h
      have hkz : k = 0 := by omega
      rw [hkz, Nat.mul_zero] at hk
      omega
    have hu : UsedBefore s.a (n+3) (p*k) := by
      apply (prime_multiples_after_tick s h hp2 heq (Nat.dvd_mul_right p k)).mpr
      have hc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hc with hc | hc | hc <;> subst k <;> simp [Nat.mul_comm]
    apply hb.2.2
    simpa [hk, Nat.add_assoc] using hu
  apply le_antisymm hle
  nlinarith

theorem firstMultiple_eq_twice_iff_even_predecessor (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    s.a n = 2*p ↔ 2 ∣ s.a (n-1) := by
  have hn := newPrime_index s h hp2
  constructor
  · intro heq
    obtain ⟨q, hq, hqb, hqnext⟩ := s.eligible n hn
    rw [heq] at hqnext
    rcases hq.dvd_mul.mp hqnext with hqdiv | hqdiv
    · rcases (Nat.dvd_prime Nat.prime_two).mp hqdiv with he | he
      · exact (hq.ne_one he).elim
      · simpa [he] using hqb
    · rcases (Nat.dvd_prime h.1).mp hqdiv with he | he
      · exact (hq.ne_one he).elim
      · subst q
        exact (h.2.2 (n-1) (by omega) hqb).elim
  · intro heven
    have hle := s.minimal n hn (2*p) (by have := h.1.pos; omega)
      (newPrime_unused_multiple s h) ⟨2, Nat.prime_two, heven, Nat.dvd_mul_right 2 p⟩
    obtain ⟨q, hq, _, heq, _⟩ := firstMultiple_eq_mul s h hp2
    have hq2 := hq.two_le
    have hp0 := h.1.pos
    nlinarith

theorem firstMultiple_frontier_of_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    frontier s (n-1) = 2*p := by
  classical
  have hn := newPrime_index s h hp2
  have ht : n-1+1 = n := by omega
  have heven := (firstMultiple_eq_twice_iff_even_predecessor s h hp2).mp heq
  have hf := frontier_spec s (n-1)
  have hle : frontier s (n-1) ≤ 2*p := by
    apply Nat.find_min' (unused_even_exists s (n-1))
    refine ⟨by have := h.1.pos; omega, Nat.dvd_mul_right 2 p, ?_⟩
    rw [ht]
    exact newPrime_unused_multiple s h
  have hge : s.a n ≤ frontier s (n-1) := by
    apply s.minimal n hn _ hf.1
    · simpa [ht] using hf.2.2
    · exact ⟨2, Nat.prime_two, heven, hf.2.1⟩
  rw [heq] at hge
  exact le_antisymm hle hge

theorem firstMultiple_three_eq_six (s : GreedySeq) {n : ℕ}
    (h : NewPrimeAt s n 3) : s.a n = 6 := by
  obtain ⟨q, hq, hq3, _, heq⟩ := firstMultiple_factor_lt s h (by omega)
  have hq2 := hq.two_le
  have : q = 2 := by omega
  simpa [this] using heq

end EKG
end

-- H  EKG.Span
section
namespace EKG

def progressionIndices (e v d : ℕ) : Finset ℕ :=
  Finset.Ico (e / d + 1) ((v - 1) / d + 1)

theorem progressionIndices_bounds {e v d j : ℕ} (hd : 0 < d)
    (hj : j ∈ progressionIndices e v d) : e < d*j ∧ d*j < v := by
  have hj' := Finset.mem_Ico.mp hj
  have hl := Nat.lt_mul_div_succ e hd
  have hlo : d * (e/d+1) ≤ d*j := Nat.mul_le_mul_left d hj'.1
  have hji : j ≤ (v-1)/d := by omega
  have hhi := (Nat.le_div_iff_mul_le hd).mp hji
  have hjpos : 0 < j := lt_of_lt_of_le (Nat.zero_lt_succ _) hj'.1
  have hprod : 0 < d*j := Nat.mul_pos hd hjpos
  have hhi' : d*j ≤ v-1 := by simpa only [Nat.mul_comm] using hhi
  have hvpos : 0 < v := lt_of_lt_of_le hprod (hhi'.trans (Nat.sub_le v 1))
  exact ⟨hl.trans_le hlo, hhi'.trans_lt (Nat.sub_lt hvpos (by omega))⟩

theorem progression_span_le {e v d K : ℕ} (hd : 0 < d)
    (hc : (progressionIndices e v d).card ≤ K) : v ≤ e + d*(K+1) := by
  by_cases hve : v ≤ e
  · omega
  have hev : e ≤ v-1 := by omega
  have hdiv : e/d ≤ (v-1)/d := Nat.div_le_div_right hev
  rw [progressionIndices, Nat.card_Ico] at hc
  have hfloor : (v-1)/d ≤ e/d+K := by omega
  have hmul := Nat.mul_le_mul_left d (Nat.add_le_add_right hfloor 1)
  have hupper := Nat.lt_mul_div_succ (v-1) hd
  have hlower := Nat.div_mul_le_self e d
  rw [Nat.mul_comm (e/d) d] at hlower
  have hvle : v ≤ d*((v-1)/d+1) := by omega
  calc
    v ≤ d*((v-1)/d+1) := hvle
    _ ≤ d*(e/d+K+1) := hmul
    _ = d*(e/d) + d*(K+1) := by ring
    _ ≤ e + d*(K+1) := Nat.add_le_add_right hlower _

theorem GreedySeq.even_multiple_interval_card_le (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) :
    (progressionIndices (frontier s t) (s.a n) (2*q)).card ≤
      earlyEvenCount s t := by
  classical
  have hd : 0 < 2*q := Nat.mul_pos (by omega) hq.pos
  unfold earlyEvenCount
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (2*q)*j)
  · intro j hj
    obtain ⟨he, hv⟩ := progressionIndices_bounds hd hj
    have hqdiv : q ∣ (2*q)*j := by
      exact dvd_mul_of_dvd_left (Nat.dvd_mul_left q 2) j
    obtain ⟨i, hi, hval⟩ := smaller_multiple_used s hn hq hqb
      (by omega : 0 < (2*q)*j) hqdiv hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hval⟩, ?_⟩
    exact ⟨dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 q) j, he⟩
  · intro i _ j _ hij
    dsimp at hij
    nlinarith

theorem GreedySeq.term_le_frontier_add (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) :
    s.a n ≤ frontier s t + 2*q*(earlyEvenCount s t+1) :=
  progression_span_le (Nat.mul_pos (by omega) hq.pos)
    (s.even_multiple_interval_card_le hn hnt hq hqb)

theorem GreedySeq.term_span_le (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) :
    s.a n - frontier s t ≤ 2*q*(earlyEvenCount s t+1) := by
  have := s.term_le_frontier_add hn hnt hq hqb
  omega

theorem actualA_span_le {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ actualA (n-1)) :
    actualA n - frontier canonical t ≤ 2*q*(earlyEvenCount canonical t+1) :=
  canonical.term_span_le hn hnt hq hqb

theorem GreedySeq.term_span_le_six (s : GreedySeq)
    {n t : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1) (hthree : 3 ∣ s.a (n-1)) :
    s.a n - frontier s t ≤ 6*(earlyEvenCount s t+1) := by
  simpa using s.term_span_le hn hnt Nat.prime_three hthree

theorem quadratic_span_bound {e k v : ℝ} (he : 0 ≤ e) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hspan : v-e ≤ 2*k*Real.sqrt v) :
    v-e ≤ 2*k^2 + 2*k*Real.sqrt (k^2+e) := by
  have hsnon := Real.sqrt_nonneg v
  have hqnon := Real.sqrt_nonneg (k^2+e)
  have hsq := Real.sq_sqrt hv
  have hq := Real.sq_sqrt (show 0 ≤ k^2+e by nlinarith [sq_nonneg k])
  have hroot : Real.sqrt v ≤ k+Real.sqrt (k^2+e) := by
    by_contra h
    have hbig : k+Real.sqrt (k^2+e) < Real.sqrt v := lt_of_not_ge h
    have hdiff : 0 < Real.sqrt v-k-Real.sqrt (k^2+e) := by linarith
    have hsum : 0 < Real.sqrt v-k+Real.sqrt (k^2+e) := by linarith
    have hprod := mul_pos hdiff hsum
    nlinarith
  nlinarith

theorem six_mul_le_quadratic {e k : ℝ} (he : 9 ≤ e) (hk : 1 ≤ k) :
    6*k ≤ 2*k^2+2*k*Real.sqrt (k^2+e) := by
  have hs := Real.sqrt_nonneg (k^2+e)
  have hsq := Real.sq_sqrt (show 0 ≤ k^2+e by nlinarith [sq_nonneg k])
  have hthree : 3 ≤ Real.sqrt (k^2+e) := by nlinarith
  nlinarith

theorem GreedySeq.quadratic_span_of_prime_square_bound (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) (hqsq : q^2 ≤ s.a n) :
    (s.a n : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  have hspan := s.term_le_frontier_add hn hnt hq hqb
  have hrreal : (q : ℝ)^2 ≤ (s.a n : ℝ) := by exact_mod_cast hqsq
  have hv : (0 : ℝ) ≤ (s.a n : ℝ) := Nat.cast_nonneg _
  have hrbound : (q : ℝ) ≤ Real.sqrt (s.a n) := by
    have := Real.sqrt_nonneg (s.a n : ℝ)
    have := Real.sq_sqrt hv
    have := Nat.cast_nonneg (α := ℝ) q
    nlinarith
  have hspanreal : (s.a n : ℝ) ≤ (frontier s t : ℝ) +
      2 * (q : ℝ) * (earlyEvenCount s t + 1 : ℕ) := by
    exact_mod_cast hspan
  apply quadratic_span_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) hv
  have := mul_nonneg (sub_nonneg.mpr hrbound)
    (Nat.cast_nonneg (α := ℝ) (earlyEvenCount s t + 1))
  nlinarith

theorem GreedySeq.composite_predecessor_quadratic_span (s : GreedySeq)
    {n t : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hcomp : 1 < s.a (n-1) ∧ ¬ (s.a (n-1)).Prime)
    (hpred : s.a (n-1) ≤ s.a n) :
    (s.a n : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) :=
  s.quadratic_span_of_prime_square_bound hn hnt
    (Nat.minFac_prime (by omega : s.a (n-1) ≠ 1)) (Nat.minFac_dvd _)
    ((Nat.minFac_sq_le_self (s.positive (n-1)) hcomp.2).trans hpred)

theorem GreedySeq.quadratic_span_of_local_cases (s : GreedySeq)
    {n t : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1) (he : 9 ≤ frontier s t)
    (hcases : 3 ∣ s.a (n-1) ∨
      (1 < s.a (n-1) ∧ ¬ (s.a (n-1)).Prime) ∧ s.a (n-1) ≤ s.a n) :
    (s.a n : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  rcases hcases with hthree | ⟨hcomp, hpred⟩
  · have hspan := s.term_le_frontier_add hn hnt Nat.prime_three hthree
    have hspanreal : (s.a n : ℝ) ≤ (frontier s t : ℝ) +
        6 * (earlyEvenCount s t + 1 : ℕ) := by exact_mod_cast hspan
    have he' : (9 : ℝ) ≤ (frontier s t : ℝ) := by exact_mod_cast he
    have hk : (1 : ℝ) ≤ (earlyEvenCount s t + 1 : ℕ) := by
      exact_mod_cast (show 1 ≤ earlyEvenCount s t+1 by omega)
    have hquad := six_mul_le_quadratic he' hk
    exact le_trans (by linarith : (s.a n : ℝ) - (frontier s t : ℝ) ≤
      6 * (earlyEvenCount s t + 1 : ℕ)) hquad
  · exact s.composite_predecessor_quadratic_span hn hnt hcomp hpred

def spanTickValue (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ m = 3*p

noncomputable def nonTickTop (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact ((Finset.range (t+1)).filter (fun i => ¬ spanTickValue (s.a i))).sup s.a

theorem nonTick_le_top (s : GreedySeq) {i t : ℕ} (hi : i ≤ t)
    (hnot : ¬ spanTickValue (s.a i)) : s.a i ≤ nonTickTop s t := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩)

theorem nonTickTop_attained (s : GreedySeq) (t : ℕ) :
    ∃ i, i ≤ t ∧ ¬ spanTickValue (s.a i) ∧ nonTickTop s t = s.a i := by
  classical
  let I := (Finset.range (t+1)).filter (fun i => ¬ spanTickValue (s.a i))
  have hzero : 0 ∈ I := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [s.seed_zero]
    rintro ⟨p, hp, _, heq⟩
    have := hp.two_le
    omega
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup I ⟨0, hzero⟩ s.a
  obtain ⟨hir, hnot⟩ := Finset.mem_filter.mp hi
  exact ⟨i, by have := Finset.mem_range.mp hir; omega, hnot, heq⟩

theorem GreedySeq.odd_prime_successor_tick_of_pattern (s : GreedySeq)
    (hpattern : ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p)
    {i : ℕ} (hp : (s.a i).Prime) (hp2 : s.a i ≠ 2) :
    spanTickValue (s.a (i+1)) := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hi : n+1 = i := s.injective (firstMultiple_next_prime s hn hp2)
  have hfirst := hpattern n (s.a i) hn hp2
  have htick := firstMultiple_next_three_of_twice s hn hp2 hfirst
  have hnext : n+2 = i+1 := by omega
  exact ⟨s.a i, hp, hp2, by rwa [hnext] at htick⟩

theorem GreedySeq.nonTickTop_quadratic_of_prime_successors (s : GreedySeq)
    (t : ℕ) (he : 9 ≤ frontier s t)
    (hnext : ∀ i, i < t → (s.a i).Prime → s.a i ≠ 2 →
      spanTickValue (s.a (i+1))) :
    (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  by_cases htop : nonTickTop s t ≤ frontier s t
  · have htopreal : (nonTickTop s t : ℝ) ≤ (frontier s t : ℝ) := by
      exact_mod_cast htop
    have hnon := Real.sqrt_nonneg
      ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ))
    have hk := Nat.cast_nonneg (α := ℝ) (earlyEvenCount s t+1)
    nlinarith [sq_nonneg ((earlyEvenCount s t+1 : ℕ) : ℝ)]
  obtain ⟨n, hnt, hnot, hval⟩ := nonTickTop_attained s t
  have hlarge : frontier s t < s.a n := by omega
  have hn : 2 ≤ n := by
    by_contra h
    have hc : n = 0 ∨ n = 1 := by omega
    rcases hc with hc | hc
    · rw [hc, s.seed_zero] at hlarge
      omega
    · rw [hc, s.seed_one] at hlarge
      omega
  have hnprev : n-1+1 = n := by omega
  have hprevobs : n-1 ≤ t := by omega
  have hodd : ¬ 2 ∣ s.a (n-1) := by
    intro heven
    have hsmall := next_after_even_le_frontier s heven
    rw [hnprev] at hsmall
    have hmono := frontier_monotone s hprevobs
    omega
  have hneone : s.a (n-1) ≠ 1 := by
    intro hone
    have hindex : n-1 = 0 := s.injective (hone.trans s.seed_zero.symm)
    omega
  have hqsq : (s.a (n-1)).minFac^2 ≤ s.a n := by
    by_cases htick : spanTickValue (s.a (n-1))
    · obtain ⟨p, _, _, hmul⟩ := htick
      have hd : 3 ∣ s.a (n-1) := hmul ▸ Nat.dvd_mul_right 3 p
      have hqthree := Nat.minFac_le_of_dvd (by omega : 2 ≤ 3) hd
      nlinarith
    ·
      have hcomp : ¬ (s.a (n-1)).Prime := by
        intro hp
        have hp2 : s.a (n-1) ≠ 2 := by
          intro htwo
          apply hodd
          rw [htwo]
        have hcur := hnext (n-1) (by omega) hp hp2
        rw [hnprev] at hcur
        exact hnot hcur
      have hbound := nonTick_le_top s hprevobs htick
      rw [hval] at hbound
      exact (Nat.minFac_sq_le_self (s.positive (n-1)) hcomp).trans hbound
  rw [hval]
  exact s.quadratic_span_of_prime_square_bound hn (by omega)
    (Nat.minFac_prime hneone) (Nat.minFac_dvd _) hqsq

theorem GreedySeq.nonTickTop_quadratic_of_prime_pattern (s : GreedySeq)
    (t : ℕ) (he : 9 ≤ frontier s t)
    (hpattern : ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p) :
    (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  apply s.nonTickTop_quadratic_of_prime_successors t he
  intro i _ hp hp2
  exact s.odd_prime_successor_tick_of_pattern hpattern hp hp2

theorem actualA_nonTickTop_quadratic_of_prime_pattern (t : ℕ)
    (he : 9 ≤ frontier canonical t)
    (hpattern : ∀ n p, NewPrimeAt canonical n p → p ≠ 2 → actualA n = 2*p) :
    (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) ≤
      2 * (earlyEvenCount canonical t + 1 : ℕ)^2 +
      2 * (earlyEvenCount canonical t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount canonical t + 1 : ℕ)^2 +
          (frontier canonical t : ℝ)) :=
  canonical.nonTickTop_quadratic_of_prime_pattern t he hpattern

end EKG
end

-- H  EKG.CrossingBounds
section
namespace EKG

theorem upCount_eq_card (a : ℕ → ℕ) (X n : ℕ) :
    upCount a X n =
      ((Finset.range n).filter (fun i => a i < X ∧ X ≤ a (i+1))).card := by
  induction n with
  | zero => simp [upCount]
  | succ n ih =>
    by_cases h : a n < X ∧ X ≤ a (n+1)
    all_goals simp [upCount, Finset.range_add_one, Finset.filter_insert, h, ih]

theorem downCount_eq_card (a : ℕ → ℕ) (X n : ℕ) :
    downCount a X n =
      ((Finset.range n).filter (fun i => X ≤ a i ∧ a (i+1) < X)).card := by
  induction n with
  | zero => simp [downCount]
  | succ n ih =>
    by_cases h : X ≤ a n ∧ a (n+1) < X
    all_goals simp [downCount, Finset.range_add_one, Finset.filter_insert, h, ih]

theorem window_down_le_up_add_one (a : ℕ → ℕ) (X start len : ℕ) :
    downCount (fun n => a (start+n)) X len ≤
      upCount (fun n => a (start+n)) X len + 1 := by
  have h := crossing_balance (fun n => a (start+n)) X len
  have hstart : above (fun n => a (start+n)) X 0 ≤ 1 := by
    unfold above
    split <;> omega
  omega

theorem GreedySeq.upcrossing_card_bound (s : GreedySeq) (X : ℕ)
    (U P : Finset ℕ) (control : ℕ → ℕ)
    (hindex : ∀ i ∈ U, 1 ≤ i)
    (hcross : ∀ i ∈ U, s.a i < X ∧ X ≤ s.a (i+1))
    (hprime : ∀ i ∈ U, (control i).Prime)
    (hcontrol : ∀ i ∈ U, control i ∣ s.a i)
    (hlabels : ∀ i ∈ U, control i ∈ P) :
    U.card ≤ P.card := by
  apply Finset.card_le_card_of_injOn control hlabels
  intro i hi j hj heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hlt : s.a j < s.a (i+1) := lt_of_lt_of_le (hcross j hj).1 (hcross i hi).2
    obtain ⟨k, hk, he⟩ := smaller_multiple_used s (n := i+1)
      (by have := hindex i hi; omega) (hprime i hi)
      (by simpa using hcontrol i hi) (s.positive j)
      (by rw [heq]; exact hcontrol j hj) hlt
    have := s.injective he
    omega
  · have hlt : s.a i < s.a (j+1) := lt_of_lt_of_le (hcross i hi).1 (hcross j hj).2
    obtain ⟨k, hk, he⟩ := smaller_multiple_used s (n := j+1)
      (by have := hindex j hj; omega) (hprime j hj)
      (by simpa using hcontrol j hj) (s.positive i)
      (by rw [← heq]; exact hcontrol i hi) hlt
    have := s.injective he
    omega

theorem GreedySeq.composite_upcrossings_bound (s : GreedySeq) (X : ℕ)
    (U : Finset ℕ)
    (hcomposite : ∀ i ∈ U, 1 < s.a i ∧ ¬ (s.a i).Prime)
    (hcross : ∀ i ∈ U, s.a i < X ∧ X ≤ s.a (i+1)) :
    U.card ≤ Nat.primeCounting (Nat.sqrt X) := by
  classical
  let P := (Nat.sqrt X + 1).primesBelow
  have hcard : P.card = Nat.primeCounting (Nat.sqrt X) :=
    Nat.primesBelow_card_eq_primeCounting' _
  rw [← hcard]
  apply s.upcrossing_card_bound X U P (fun i => (s.a i).minFac)
  · intro i hi
    by_contra hn
    have hii : i = 0 := by omega
    have hbig := (hcomposite i hi).1
    simp [hii, s.seed_zero] at hbig
  · exact hcross
  · intro i hi
    exact Nat.minFac_prime (by have := (hcomposite i hi).1; omega)
  · intro i hi
    exact Nat.minFac_dvd _
  · intro i hi
    apply Nat.mem_primesBelow.mpr
    have hsq := Nat.minFac_sq_le_self (s.positive i) (hcomposite i hi).2
    have hle : (s.a i).minFac ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by
      exact le_trans hsq (Nat.le_of_lt (hcross i hi).1))
    exact ⟨by omega, Nat.minFac_prime (by have := (hcomposite i hi).1; omega)⟩

theorem GreedySeq.composite_upCount_bound (s : GreedySeq) (X t : ℕ) :
    ((Finset.range t).filter (fun i => 1 < s.a i ∧ ¬ (s.a i).Prime ∧
      s.a i < X ∧ X ≤ s.a (i+1))).card ≤ Nat.primeCounting (Nat.sqrt X) := by
  apply s.composite_upcrossings_bound
  · intro i hi
    exact ⟨(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2.1⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.2.2

end EKG
end
