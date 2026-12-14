import Mathlib

/-!
# Single-endpoint weighted extraction for prime gaps at most 184

Given a finite admissible shift set `H ⊆ {0, ..., 186}` containing `0` and `186` whose only
ordered pair at distance greater than `184` is `(0, 186)`, if beyond every `B` there exists a
nonnegative weight `w` on `(X, 2X]` with `X > B` such that `∑ w(n)(m(n) - 1)` strictly exceeds
the weighted count of `n` where both `n` and `n + 186` are prime, then there exist consecutive
primes `B < p < q` with `q ≤ p + 184`.
-/

noncomputable section

namespace Conjectures.TwinPrimes.Gaps184SingleEndpointWeightedExtraction_aux

private lemma exists_non_endpoint_pair {P : Finset ℕ}
    (h2 : 2 ≤ P.card) (hnot : 2 = P.card → ¬ (0 ∈ P ∧ 186 ∈ P)) :
    ∃ a ∈ P, ∃ b ∈ P, a < b ∧ ¬ (a = 0 ∧ b = 186) := by
  by_cases h3 : 3 ≤ P.card
  · have herase : 1 < (P.erase 186).card := by
      have hsub := Finset.pred_card_le_card_erase (s := P) (a := 186)
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp herase
    have hxP : x ∈ P := Finset.mem_of_mem_erase hx
    have hyP : y ∈ P := Finset.mem_of_mem_erase hy
    have hx186 : x ≠ 186 := Finset.ne_of_mem_erase hx
    have hy186 : y ≠ 186 := Finset.ne_of_mem_erase hy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, hxP, y, hyP, hlt, fun h => hy186 h.2⟩
    · exact ⟨y, hyP, x, hxP, hgt, fun h => hx186 h.2⟩
  · have heq : 2 = P.card := by omega
    have h1lt : 1 < P.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine ⟨x, hx, y, hy, hlt, fun h => hnot heq ⟨?_, ?_⟩⟩
      · simpa [h.1] using hx
      · simpa [h.2] using hy
    · refine ⟨y, hy, x, hx, hgt, fun h => hnot heq ⟨?_, ?_⟩⟩
      · simpa [h.1] using hy
      · simpa [h.2] using hx

private lemma exists_consecutive_prime_gap {B n a b : ℕ}
    (hBn : B < n) (hab : a < b) (hba : b ≤ a + 184)
    (haP : (n + a).Prime) (hbP : (n + b).Prime) :
    ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 184 ∧
      ∀ z : ℕ, p < z → z < q → ¬ z.Prime := by
  have hlt_ab : n + a < n + b := by omega
  have hBp : B < n + a := by omega
  have hnb_le : n + b ≤ (n + a) + 184 := by omega
  classical
  have hex : ∃ m : ℕ, n + a < m ∧ m.Prime := ⟨n + b, hlt_ab, hbP⟩
  let q := Nat.find hex
  have hq : n + a < q ∧ q.Prime := Nat.find_spec hex
  have hq_le : q ≤ n + b := Nat.find_min' hex ⟨hlt_ab, hbP⟩
  refine ⟨n + a, q, hBp, hq.1, haP, hq.2, le_trans hq_le hnb_le, ?_⟩
  intro z hz1 hz2 hzP
  exact Nat.find_min hex hz2 ⟨hz1, hzP⟩

end Conjectures.TwinPrimes.Gaps184SingleEndpointWeightedExtraction_aux

theorem Conjectures.TwinPrimes.Gaps184SingleEndpointWeightedExtraction :
  (by
    classical
    exact
      ∀ H : Finset ℕ, 0 ∈ H → 186 ∈ H → (∀ h ∈ H, h ≤ 186) →
        (∀ a ∈ H, ∀ b ∈ H, a+184 < b → a=0 ∧ b=186) →
        (∀ B : ℕ, ∃ X : ℕ, B < X ∧ ∃ w : ℕ → ℝ,
          (∀ n ∈ Finset.Ioc X (2*X), 0 ≤ w n) ∧
          (∑ n ∈ Finset.Ioc X (2*X), if n.Prime ∧ (n+186).Prime then w n else 0) <
          ∑ n ∈ Finset.Ioc X (2*X), w n * (((H.filter (fun h => (n+h).Prime)).card : ℝ)-1)) →
        ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p+184 ∧
          ∀ z : ℕ, p < z → z < q → ¬ z.Prime) := by
  intro H h0 h186 hle hpair hw_ex B
  obtain ⟨X, hBX, w, hw_nn, hsum_lt⟩ := hw_ex B
  have hex_n : ∃ n ∈ Finset.Ioc X (2 * X),
      (if n.Prime ∧ (n + 186).Prime then w n else 0) <
        w n * (((H.filter (fun h => (n + h).Prime)).card : ℝ) - 1) := by
    by_contra hall
    push_neg at hall
    exact not_lt_of_ge (Finset.sum_le_sum hall) hsum_lt
  obtain ⟨n, hnIoc, hn_lt⟩ := hex_n
  have hwn_nn : 0 ≤ w n := hw_nn n hnIoc
  have hwn_pos : 0 < w n := by
    by_contra hle0
    have hwn0 : w n = 0 := le_antisymm (le_of_not_gt hle0) hwn_nn
    simp [hwn0] at hn_lt
  set P := H.filter (fun h => (n + h).Prime)
  have hcard_lt : (if n.Prime ∧ (n + 186).Prime then (1 : ℝ) else 0) < (P.card : ℝ) - 1 := by
    by_cases hp : n.Prime ∧ (n + 186).Prime
    · simp only [hp, and_self, ↓reduceIte] at hn_lt ⊢
      nlinarith
    · simp only [hp, ↓reduceIte] at hn_lt ⊢
      nlinarith
  have hP2 : 2 ≤ P.card := by
    by_contra hlt2
    have hle1 : P.card ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt2)
    have hle1R : (P.card : ℝ) ≤ 1 := by exact_mod_cast hle1
    by_cases hp : n.Prime ∧ (n + 186).Prime
    · simp only [hp, and_self, ↓reduceIte] at hcard_lt; linarith
    · simp only [hp, ↓reduceIte] at hcard_lt; linarith
  have hnot_ep : 2 = P.card → ¬ (0 ∈ P ∧ 186 ∈ P) := by
    intro h2 ⟨h0P, h186P⟩
    have hn0 : n.Prime := by
      have := (Finset.mem_filter.mp h0P).2
      simpa using this
    have hn186 : (n + 186).Prime := (Finset.mem_filter.mp h186P).2
    have hp : n.Prime ∧ (n + 186).Prime := ⟨hn0, hn186⟩
    simp only [hp, and_self, ↓reduceIte] at hcard_lt
    have hcardR : (P.card : ℝ) = 2 := by exact_mod_cast h2.symm
    linarith
  obtain ⟨a, haP, b, hbP, hab, hne_ep⟩ :=
    Conjectures.TwinPrimes.Gaps184SingleEndpointWeightedExtraction_aux.exists_non_endpoint_pair
      hP2 hnot_ep
  have haH : a ∈ H := (Finset.mem_filter.mp haP).1
  have hbH : b ∈ H := (Finset.mem_filter.mp hbP).1
  have haPr : (n + a).Prime := (Finset.mem_filter.mp haP).2
  have hbPr : (n + b).Prime := (Finset.mem_filter.mp hbP).2
  have hba : b ≤ a + 184 := by
    by_contra hgt
    exact hne_ep (hpair a haH b hbH (Nat.lt_of_not_le hgt))
  have hBn : B < n := lt_trans hBX (Finset.mem_Ioc.mp hnIoc).1
  exact Conjectures.TwinPrimes.Gaps184SingleEndpointWeightedExtraction_aux.exists_consecutive_prime_gap
    hBn hab hba haPr hbPr
