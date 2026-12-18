import Mathlib
import Conjectures.Goldbach.Gs04ShortPrefixBridge

theorem Conjectures.Goldbach.Gs04ReflectionLossBudget : (
by
  classical
  exact
    let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    let T := fun m r : ℕ => (P m).filter (fun s => s < r)
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    let R := fun m : ℕ => C (D m) ∧ ∀ r ∈ P m, 5 ≤ r → C ((D m).filter (fun d => ¬ r ∣ d))
    let W := fun m r : ℕ => ((T m r).filter (fun s => 5 ≤ s)).sup (fun s => s)
    let L := fun m r : ℕ => r ≤ 1+∏ s ∈ (T m r).erase (W m r),(s+1)
    let A := fun m : ℕ => 5≤(P m).card ∧ 6 ∣ m ∧ 2≤((P m).filter (fun s => 5 ≤ s ∧ s≤13)).card
    let E := fun m : ℕ => ∃ r ∈ P m, 73<r ∧ (∏ s ∈ T m r,s)<r^2 ∧ ¬ L m r
    ∀ n b : ℕ,
      let U := (Finset.Ico (b+1) n).filter (fun p =>
        p<n-p ∧ Nat.Prime p ∧ Nat.Prime (n-p) ∧ A (p^2-1) ∧ A ((n-p)^2-1))
      ((U.filter (fun p => E (p^2-1))).card + (U.filter (fun p => E ((n-p)^2-1))).card < U.card) →
      ∃ p q : ℕ, b<p ∧ p<q ∧ p+q=n ∧ Nat.Prime p ∧ Nat.Prime q ∧
        5≤(P (p^2-1)).card ∧ 5≤(P (q^2-1)).card ∧ R (p^2-1) ∧ R (q^2-1)
) := by
  classical
  let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
  let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
  let T := fun m r : ℕ => (P m).filter (fun s => s < r)
  let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
  let R := fun m : ℕ => C (D m) ∧ ∀ r ∈ P m, 5 ≤ r → C ((D m).filter (fun d => ¬ r ∣ d))
  let W := fun m r : ℕ => ((T m r).filter (fun s => 5 ≤ s)).sup (fun s => s)
  let L := fun m r : ℕ => r ≤ 1+∏ s ∈ (T m r).erase (W m r),(s+1)
  let A := fun m : ℕ => 5≤(P m).card ∧ 6 ∣ m ∧ 2≤((P m).filter (fun s => 5 ≤ s ∧ s≤13)).card
  let E := fun m : ℕ => ∃ r ∈ P m, 73<r ∧ (∏ s ∈ T m r,s)<r^2 ∧ ¬ L m r
  change ∀ n b : ℕ,
    let U := (Finset.Ico (b+1) n).filter (fun p =>
      p<n-p ∧ Nat.Prime p ∧ Nat.Prime (n-p) ∧ A (p^2-1) ∧ A ((n-p)^2-1))
    ((U.filter (fun p => E (p^2-1))).card + (U.filter (fun p => E ((n-p)^2-1))).card < U.card) →
    ∃ p q : ℕ, b<p ∧ p<q ∧ p+q=n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      5≤(P (p^2-1)).card ∧ 5≤(P (q^2-1)).card ∧ R (p^2-1) ∧ R (q^2-1)
  intro n b
  dsimp only
  intro hbad
  let U := (Finset.Ico (b+1) n).filter (fun p =>
    p<n-p ∧ Nat.Prime p ∧ Nat.Prime (n-p) ∧ A (p^2-1) ∧ A ((n-p)^2-1))
  let B1 := U.filter (fun p => E (p^2-1))
  let B2 := U.filter (fun p => E ((n-p)^2-1))
  change B1.card + B2.card < U.card at hbad
  have hex : ∃ p ∈ U, ¬ E (p^2-1) ∧ ¬ E ((n-p)^2-1) := by
    by_contra hno
    have hsub : U ⊆ B1 ∪ B2 := by
      intro p hpU
      by_contra hnot
      have hnot1 : p ∉ B1 := fun h => hnot (Finset.mem_union_left _ h)
      have hnot2 : p ∉ B2 := fun h => hnot (Finset.mem_union_right _ h)
      have hE1 : ¬ E (p^2-1) := fun hE =>
        hnot1 (Finset.mem_filter.mpr ⟨hpU, hE⟩)
      have hE2 : ¬ E ((n-p)^2-1) := fun hE =>
        hnot2 (Finset.mem_filter.mpr ⟨hpU, hE⟩)
      exact hno ⟨p, hpU, hE1, hE2⟩
    have hcardle := Finset.card_le_card hsub
    have hunion : (B1 ∪ B2).card ≤ B1.card + B2.card := Finset.card_union_le B1 B2
    omega
  obtain ⟨p, hpU, hnotEp, hnotEq⟩ := hex
  obtain ⟨hpIco, hp_lt_np, hpprime, hqprime, hAp, hAq⟩ := Finset.mem_filter.mp hpU
  have hp_ge : b + 1 ≤ p := (Finset.mem_Ico.mp hpIco).1
  have hp_lt_n : p < n := (Finset.mem_Ico.mp hpIco).2
  let q := n - p
  have hpq : p + q = n := by
    dsimp [q]
    exact Nat.add_sub_of_le (Nat.le_of_lt hp_lt_n)
  have hp_gt_b : b < p := by omega
  have hp_lt_q : p < q := hp_lt_np
  have hR_of : ∀ m : ℕ, 0 < m → A m → ¬ E m → R m := by
    intro m hm hAm hnotE
    obtain ⟨hP5, h6, hc⟩ := hAm
    have hL : ∀ r ∈ P m, 73 < r → (∏ s ∈ T m r, s) < r^2 → L m r := by
      intro r hrP hr73 hprod
      by_contra hnotL
      exact hnotE ⟨r, hrP, hr73, hprod, hnotL⟩
    have hb := Conjectures.Goldbach.Gs04ShortPrefixBridge
    dsimp only at hb
    exact hb m hm h6 hc hL
  have hp2pos : 0 < p^2 - 1 := by
    have hp2 : 2 ≤ p := hpprime.two_le
    have hsq : 1 < p^2 := by
      rw [pow_two]
      nlinarith
    omega
  have hq2pos : 0 < q^2 - 1 := by
    have hq2 : 2 ≤ q := hqprime.two_le
    have hsq : 1 < q^2 := by
      rw [pow_two]
      nlinarith
    omega
  have hRp : R (p^2-1) := hR_of (p^2-1) hp2pos hAp hnotEp
  have hRq : R (q^2-1) := hR_of (q^2-1) hq2pos hAq hnotEq
  have hP5p : 5 ≤ (P (p^2-1)).card := hAp.1
  have hP5q : 5 ≤ (P (q^2-1)).card := hAq.1
  refine ⟨p, q, hp_gt_b, hp_lt_q, hpq, hpprime, ?_, hP5p, hP5q, hRp, hRq⟩
  simpa [q] using hqprime
