import Mathlib

namespace Erdos1947

open scoped BigOperators

private abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

private def toSym {n : ℕ} (f : Edge n → Bool) (u v : Fin n) : Bool :=
  if h1 : u < v then f ⟨(u, v), h1⟩
  else if h2 : v < u then f ⟨(v, u), h2⟩
  else false

private lemma toSym_symm {n : ℕ} (f : Edge n → Bool) (u v : Fin n) :
    toSym f u v = toSym f v u := by
  dsimp only [toSym]
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hnot : ¬ v < u := not_lt_of_gt hlt
    simp [hlt, hnot]
  · simp
  · have hnot : ¬ u < v := not_lt_of_gt hgt
    simp [hgt, hnot]

private def edgesIn {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S)

private lemma edgesIn_card {n : ℕ} (S : Finset (Fin n)) :
    (edgesIn S).card = Nat.choose S.card 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin n))) ?_ ?_ ?_
  · intro e he
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt e.2)⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact he.1
    · exact he.2
  · intro ⟨⟨u1, v1⟩, h1⟩ _ ⟨⟨u2, v2⟩, h2⟩ _ heq
    have h1mem : u1 ∈ ({u2, v2} : Finset (Fin n)) := by
      rw [← heq]; simp
    have h2mem : v1 ∈ ({u2, v2} : Finset (Fin n)) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
    apply Subtype.ext
    apply Prod.ext
    · rcases h1mem with rfl | rfl
      · rfl
      · rcases h2mem with rfl | rfl
        · exact absurd (lt_trans h1 h2) (lt_irrefl _)
        · exact absurd h1 (lt_irrefl _)
    · rcases h2mem with rfl | rfl
      · rcases h1mem with rfl | rfl
        · exact absurd h1 (lt_irrefl _)
        · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · rfl
  · intro P hP
    rw [Finset.mem_powersetCard] at hP
    rcases Finset.card_eq_two.mp hP.2 with ⟨x, y, hxy, rfl⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine ⟨⟨(x, y), hlt⟩, ?_, rfl⟩
      simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hP.1 (by simp), hP.1 (by simp)⟩
    · refine ⟨⟨(y, x), hgt⟩, ?_, Finset.pair_comm y x⟩
      simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hP.1 (by simp), hP.1 (by simp)⟩

private def badColorings {n : ℕ} (S : Finset (Fin n)) (b : Bool) : Finset (Edge n → Bool) :=
  Finset.univ.filter (fun f => ∀ e ∈ edgesIn S, f e = b)

private lemma badColorings_card_mul {n : ℕ} (S : Finset (Fin n)) (b : Bool) :
    (badColorings S b).card * 2 ^ Nat.choose S.card 2 = 2 ^ Fintype.card (Edge n) := by
  have hcard_eq : (badColorings S b).card = 2 ^ (Fintype.card (Edge n) - (edgesIn S).card) := by
    let comp : Finset (Edge n) := Finset.univ \ edgesIn S
    have hcomp_card : comp.card = Fintype.card (Edge n) - (edgesIn S).card := by
      dsimp only [comp]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rw [← hcomp_card]
    have hbij : (badColorings S b).card = Fintype.card ({e : Edge n // e ∈ comp} → Bool) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f _ e => f e.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f1 hf1 f2 hf2 heq
        simp only [badColorings, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
        funext e
        by_cases he : e ∈ edgesIn S
        · rw [hf1 e he, hf2 e he]
        · have hec : e ∈ comp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
          exact congrFun heq ⟨e, hec⟩
      · intro g _
        let f : Edge n → Bool := fun e =>
          if h : e ∈ comp then g ⟨e, h⟩ else b
        refine ⟨f, ?_, ?_⟩
        · simp only [badColorings, Finset.mem_filter, Finset.mem_univ, true_and]
          intro e he
          have hnot : e ∉ comp := fun hc => (Finset.mem_sdiff.mp hc).2 he
          simp [f, hnot]
        · funext ⟨e, he⟩
          simp [f, he]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hle : (edgesIn S).card ≤ Fintype.card (Edge n) := by
    simpa [Finset.card_univ] using Finset.card_le_univ (edgesIn S)
  rw [hcard_eq, ← edgesIn_card S, ← pow_add, Nat.sub_add_cancel hle]

private lemma erdos_1947_main (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hlt : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (1 - (Nat.choose k 2 : ℤ)) < 1) :
    ∃ c : Fin n → Fin n → Bool,
      (∀ u v : Fin n, c u v = c v u) ∧
      (¬ ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = true) ∧
      (¬ ∃ T : Finset (Fin n), T.card = k ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → c u v = false) := by
  have hnat_lt : Nat.choose n k * 2 < 2 ^ Nat.choose k 2 := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.choose k 2) := by positivity
    have hmul := mul_lt_mul_of_pos_right hlt hpow_pos
    have hcomb : (2 : ℝ) ^ (1 - (Nat.choose k 2 : ℤ)) * (2 : ℝ) ^ (Nat.choose k 2) = 2 := by
      rw [← zpow_natCast (2 : ℝ) (Nat.choose k 2), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : (1 - (Nat.choose k 2 : ℤ)) + (Nat.choose k 2 : ℤ) = 1 := by ring
      rw [hexp, zpow_one]
    have hreal : (Nat.choose n k : ℝ) * 2 < (2 : ℝ) ^ (Nat.choose k 2) := by
      have : (Nat.choose n k : ℝ) * ((2 : ℝ) ^ (1 - (Nat.choose k 2 : ℤ)) * (2 : ℝ) ^ (Nat.choose k 2)) <
          1 * (2 : ℝ) ^ (Nat.choose k 2) := by
        linarith [mul_assoc (Nat.choose n k : ℝ) ((2 : ℝ) ^ (1 - (Nat.choose k 2 : ℤ))) ((2 : ℝ) ^ (Nat.choose k 2))]
      rw [hcomb, one_mul] at this
      exact this
    exact_mod_cast hreal
  let allBad : Finset (Edge n → Bool) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion
      (fun S => badColorings S true ∪ badColorings S false)
  have hcard_mul_le : allBad.card * 2 ^ Nat.choose k 2 ≤
      Nat.choose n k * 2 * 2 ^ Fintype.card (Edge n) := by
    have h1 : allBad.card ≤
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((badColorings S true).card + (badColorings S false).card) := by
      calc allBad.card
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (badColorings S true ∪ badColorings S false).card := Finset.card_biUnion_le
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ((badColorings S true).card + (badColorings S false).card) :=
            Finset.sum_le_sum fun S _ => Finset.card_union_le _ _
    calc allBad.card * 2 ^ Nat.choose k 2
        ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ((badColorings S true).card + (badColorings S false).card)) * 2 ^ Nat.choose k 2 :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ((badColorings S true).card * 2 ^ Nat.choose k 2 +
              (badColorings S false).card * 2 ^ Nat.choose k 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => add_mul _ _ _
      _ = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (2 * 2 ^ Fintype.card (Edge n)) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
          rw [← hScard, badColorings_card_mul S true, badColorings_card_mul S false]
          ring
      _ = ((Finset.univ : Finset (Fin n)).powersetCard k).card * (2 * 2 ^ Fintype.card (Edge n)) := by
          simp
      _ = Nat.choose n k * 2 * 2 ^ Fintype.card (Edge n) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          ring
  have hall_lt : allBad.card < (Finset.univ : Finset (Edge n → Bool)).card := by
    have huniv : (Finset.univ : Finset (Edge n → Bool)).card = 2 ^ Fintype.card (Edge n) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    rw [huniv]
    have hpow_pos : 0 < 2 ^ Nat.choose k 2 := pow_pos (by decide) _
    have hlt_mul : allBad.card * 2 ^ Nat.choose k 2 <
        2 ^ Fintype.card (Edge n) * 2 ^ Nat.choose k 2 := by
      calc allBad.card * 2 ^ Nat.choose k 2
          ≤ Nat.choose n k * 2 * 2 ^ Fintype.card (Edge n) := hcard_mul_le
        _ < 2 ^ Nat.choose k 2 * 2 ^ Fintype.card (Edge n) :=
            Nat.mul_lt_mul_of_pos_right hnat_lt (pow_pos (by decide) _)
        _ = 2 ^ Fintype.card (Edge n) * 2 ^ Nat.choose k 2 := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hex : ∃ f : Edge n → Bool, f ∉ allBad := by
    by_contra h
    have heq : allBad = Finset.univ := by
      ext f
      simp only [Finset.mem_univ, iff_true]
      by_contra hf
      exact h ⟨f, hf⟩
    rw [heq] at hall_lt
    exact lt_irrefl _ hall_lt
  rcases hex with ⟨f, hf⟩
  refine ⟨toSym f, toSym_symm f, ?_, ?_⟩
  · rintro ⟨S, hScard, hSmono⟩
    apply hf
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    apply Finset.mem_union_left
    simp only [badColorings, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have h := hSmono e.1.1 he.1 e.1.2 he.2 (ne_of_lt e.2)
    simpa [toSym, e.2] using h
  · rintro ⟨T, hTcard, hTmono⟩
    apply hf
    rw [Finset.mem_biUnion]
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    apply Finset.mem_union_right
    simp only [badColorings, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have h := hTmono e.1.1 he.1 e.1.2 he.2 (ne_of_lt e.2)
    simpa [toSym, e.2] using h

end Erdos1947

theorem Conjectures.Goldbach.Erdos1947ProbabilisticRamseyLowerBound : (letI := Classical.propDecidable;
∀ (k n : ℕ), 3 ≤ k → 1 ≤ n →
  (Nat.choose n k : ℝ) * (2 : ℝ) ^ (1 - (Nat.choose k 2 : ℤ)) < 1 →
  ∃ c : Fin n → Fin n → Bool,
    (∀ u v : Fin n, c u v = c v u) ∧
    (¬ ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = true) ∧
    (¬ ∃ T : Finset (Fin n), T.card = k ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → c u v = false)) := by
  intro k n hk hn hlt
  exact Erdos1947.erdos_1947_main k n hk hn hlt
