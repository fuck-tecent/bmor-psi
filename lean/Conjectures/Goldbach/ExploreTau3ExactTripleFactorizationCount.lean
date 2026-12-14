import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

private theorem triple_small (a b c u : ℕ) (h : a * b * c ≤ u ^ 3) :
    a ≤ u ∨ b ≤ u ∨ c ≤ u := by
  by_contra hn
  push Not at hn
  have ha : u + 1 ≤ a := hn.1
  have hb : u + 1 ≤ b := hn.2.1
  have hc : u + 1 ≤ c := hn.2.2
  have hm := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  nlinarith [Nat.zero_le (u * u)]

private def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (n.divisors ×ˢ (n.divisors ×ˢ n.divisors)).filter (fun t => t.1 * t.2.1 * t.2.2 = n)

private theorem mem_triples {n a b c : ℕ} (hn : n ≠ 0) :
    (a, b, c) ∈ triples n ↔ a * b * c = n := by
  classical
  simp only [triples, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
  constructor
  · exact fun h => h.2
  · intro h
    have ha : a ∣ n := ⟨b * c, by rw [← h]; ring⟩
    have hb : b ∣ n := ⟨a * c, by rw [← h]; ring⟩
    have hc : c ∣ n := ⟨a * b, by rw [← h]; ring⟩
    exact ⟨⟨⟨ha, hn⟩, ⟨⟨hb, hn⟩, ⟨hc, hn⟩⟩⟩, h⟩

private theorem triple_fiber_count (n : ℕ) (hn : n ≠ 0) (s : Finset ℕ)
    (hs : s ⊆ n.divisors) :
    ((triples n).filter (fun t => t.1 ∈ s)).card =
      ∑ a ∈ s, ((n / a).divisors.card : ℕ) := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun t _ => (⟨t.1, t.2.1⟩ : (a : ℕ) × ℕ))
  · rintro ⟨a, b, c⟩ ht
    obtain ⟨ht, ha⟩ := Finset.mem_filter.mp ht
    have hp := (mem_triples hn).mp ht
    have haz : 0 < a := by
      apply Nat.pos_of_ne_zero
      intro hz
      apply hn
      rw [← hp, hz, Nat.zero_mul, Nat.zero_mul]
    have hbc : n / a = b * c := by
      rw [← hp, Nat.mul_assoc, Nat.mul_div_cancel_left _ haz]
    apply Finset.mem_sigma.mpr
    refine ⟨ha, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
    · rw [hbc]; exact dvd_mul_right b c
    · rw [hbc]; intro hz; apply hn; rw [← hp, Nat.mul_assoc, hz, Nat.mul_zero]
  · rintro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ ht' he
    have hab : a = a' ∧ b = b' := by
      have h1 := congrArg Sigma.fst he
      have h2 := congrArg Sigma.snd he
      exact ⟨h1, h2⟩
    obtain ⟨rfl, rfl⟩ := hab
    have hp := (mem_triples hn).mp (Finset.mem_filter.mp ht).1
    have hp' := (mem_triples hn).mp (Finset.mem_filter.mp ht').1
    have habz : a * b ≠ 0 := by intro hz; apply hn; rw [← hp, hz, Nat.zero_mul]
    have hc : c = c' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero habz) (hp.trans hp'.symm)
    simp only [hc]
  · rintro ⟨a, b⟩ ht
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp ht
    have had := (Nat.mem_divisors.mp (hs ha)).1
    have hb' := (Nat.mem_divisors.mp hb).1
    have hba := Nat.div_mul_cancel hb'
    have han := Nat.div_mul_cancel had
    have hp : a * b * (n / a / b) = n := by
      calc
        a * b * (n / a / b) = a * (n / a / b * b) := by ring
        _ = a * (n / a) := by rw [hba]
        _ = n := by nlinarith [han]
    refine ⟨(a, b, n / a / b), Finset.mem_filter.mpr ⟨(mem_triples hn).mpr hp, ha⟩, rfl⟩

private theorem triple_swap_count (n u : ℕ) (hn : n ≠ 0) :
    ((triples n).filter (fun t => t.2.1 ≤ u)).card =
      ((triples n).filter (fun t => t.1 ≤ u)).card := by
  classical
  apply Finset.card_bij (fun t _ => (t.2.1, t.1, t.2.2))
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨ht, hb⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨(mem_triples hn).mpr ?_, hb⟩
    have hp := (mem_triples hn).mp ht
    nlinarith [hp]
  · rintro ⟨a,b,c⟩ ht ⟨a',b',c'⟩ ht' he
    simpa only [Prod.mk.injEq, and_assoc, and_left_comm] using he
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨ht, ha⟩ := Finset.mem_filter.mp ht
    have hp := (mem_triples hn).mp ht
    refine ⟨(b,a,c), Finset.mem_filter.mpr ⟨(mem_triples hn).mpr ?_, ha⟩, rfl⟩
    nlinarith [hp]

private theorem triple_rotate_count (n u : ℕ) (hn : n ≠ 0) :
    ((triples n).filter (fun t => t.2.2 ≤ u)).card =
      ((triples n).filter (fun t => t.1 ≤ u)).card := by
  classical
  apply Finset.card_bij (fun t _ => (t.2.2, t.2.1, t.1))
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨(mem_triples hn).mpr ?_, hc⟩
    have hp := (mem_triples hn).mp ht
    nlinarith [hp]
  · rintro ⟨a,b,c⟩ ht ⟨a',b',c'⟩ ht' he
    simpa only [Prod.mk.injEq, and_assoc, and_left_comm, and_comm] using he
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨ht, ha⟩ := Finset.mem_filter.mp ht
    have hp := (mem_triples hn).mp ht
    refine ⟨(c,b,a), Finset.mem_filter.mpr ⟨(mem_triples hn).mpr ?_, ha⟩, rfl⟩
    nlinarith [hp]

theorem Conjectures.Goldbach.ExploreTau3ExactTripleFactorizationCount : (letI := Classical.propDecidable;
∀ (n u : ℕ), 1 ≤ n → 1 ≤ u → n ≤ u ^ 3 →
  (∑ d ∈ n.divisors, (d.divisors.card : ℕ)) ≤
    3 * ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ u), ((n / d).divisors.card : ℕ)) := by
  classical
  intro n u hn hu hnu
  have hn0 : n ≠ 0 := by omega
  let A := (triples n).filter (fun t => t.1 ≤ u)
  let B := (triples n).filter (fun t => t.2.1 ≤ u)
  let C := (triples n).filter (fun t => t.2.2 ≤ u)
  have hcover : triples n ⊆ A ∪ B ∪ C := by
    rintro ⟨a,b,c⟩ ht
    have hp := (mem_triples hn0).mp ht
    have hsmall := triple_small a b c u (hp ▸ hnu)
    rcases hsmall with ha | hb | hc
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, ha⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hb⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hc⟩)
  have hbound : (triples n).card ≤ A.card + B.card + C.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le (A ∪ B) C).trans
      (Nat.add_le_add_right (Finset.card_union_le A B) C.card))
  have hB : B.card = A.card := triple_swap_count n u hn0
  have hC : C.card = A.card := triple_rotate_count n u hn0
  have htotal : (triples n).card = ∑ d ∈ n.divisors, d.divisors.card := by
    have hh := triple_fiber_count n hn0 n.divisors (fun _ h => h)
    have he : (triples n).filter (fun t => t.1 ∈ n.divisors) = triples n := by
      apply Finset.filter_eq_self.mpr
      rintro ⟨a,b,c⟩ ht
      exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
    rw [he] at hh
    exact hh.trans (Nat.sum_div_divisors n (fun d : ℕ => d.divisors.card))
  have hA : A.card = ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ u), (n / d).divisors.card := by
    have hh := triple_fiber_count n hn0 (n.divisors.filter (fun d : ℕ => d ≤ u))
      (Finset.filter_subset _ _)
    have he : (triples n).filter (fun t => t.1 ∈ n.divisors.filter (fun d : ℕ => d ≤ u)) = A := by
      apply Finset.ext
      rintro ⟨a,b,c⟩
      simp only [Finset.mem_filter, A]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · intro h
        exact ⟨h.1, (Finset.mem_product.mp (Finset.mem_filter.mp h.1).1).1, h.2⟩
    rw [he] at hh
    exact hh
  rw [hB, hC, htotal, hA] at hbound
  nlinarith [hbound]
