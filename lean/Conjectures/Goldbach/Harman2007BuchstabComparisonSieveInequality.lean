import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Harman2007BuchstabComparisonSieveInequality : (letI := Classical.propDecidable;
∀ (X w z : ℕ) (lam : ℝ) (a b : ℕ → ℝ) (V : Finset (ℕ × ℕ)),
  2 ≤ w → w ≤ z → z ≤ X → 0 ≤ lam →
  (∀ n : ℕ, 0 ≤ a n) → (∀ n : ℕ, 0 ≤ b n) →
  (let S := fun (f : ℕ → ℝ) (d cut : ℕ) =>
     ∑ n ∈ (Finset.Icc 1 X).filter
       (fun n : ℕ => (d ∣ n) ∧ ∀ r : ℕ, Nat.Prime r → r < cut → ¬ (r ∣ (n / d))),
       f n;
   let P_int := (Finset.Ico w z).filter Nat.Prime;
   let P_pairs := (P_int ×ˢ P_int).filter (fun pq : ℕ × ℕ => pq.2 < pq.1);
   lam * S b 1 z -
     |S a 1 w - lam * S b 1 w| -
     (∑ p ∈ P_int, |S a p w - lam * S b p w|) -
     (∑ pq ∈ P_pairs.filter (fun pq => pq ∈ V),
       |S a (pq.1 * pq.2) pq.2 - lam * S b (pq.1 * pq.2) pq.2|) -
     lam * (∑ pq ∈ P_pairs.filter (fun pq => pq ∉ V),
       S b (pq.1 * pq.2) pq.2) ≤
     S a 1 z)) := by
  classical
  intro X w z lam a b V hw hwz _ _ ha _
  dsimp only
  set S : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun f d cut =>
    ∑ n ∈ (Finset.Icc 1 X).filter
      (fun n : ℕ => (d ∣ n) ∧ ∀ r : ℕ, Nat.Prime r → r < cut → ¬ (r ∣ (n / d))),
      f n
  set P_int : Finset ℕ := (Finset.Ico w z).filter Nat.Prime
  set P_pairs : Finset (ℕ × ℕ) := (P_int ×ˢ P_int).filter (fun pq : ℕ × ℕ => pq.2 < pq.1)
  have hS_nonneg : ∀ (f : ℕ → ℝ), (∀ n, 0 ≤ f n) → ∀ d cut, 0 ≤ S f d cut := by
    intro f hf d cut
    exact Finset.sum_nonneg (fun n _ => hf n)
  have hbuchstab : ∀ (f : ℕ → ℝ) (d u v : ℕ), 1 ≤ d → 2 ≤ u → u ≤ v →
      S f d v = S f d u - ∑ p ∈ (Finset.Ico u v).filter Nat.Prime, S f (d * p) p := by
    intro f d u v hd hu huv
    let A : Finset ℕ := (Finset.Icc 1 X).filter
      (fun n : ℕ => (d ∣ n) ∧ ∀ r : ℕ, Nat.Prime r → r < u → ¬ (r ∣ (n / d)))
    let B : Finset ℕ := (Finset.Icc 1 X).filter
      (fun n : ℕ => (d ∣ n) ∧ ∀ r : ℕ, Nat.Prime r → r < v → ¬ (r ∣ (n / d)))
    let Q : Finset ℕ := (Finset.Ico u v).filter Nat.Prime
    let C : ℕ → Finset ℕ := fun p => (Finset.Icc 1 X).filter
      (fun n : ℕ => ((d * p) ∣ n) ∧ ∀ r : ℕ, Nat.Prime r → r < p → ¬ (r ∣ (n / (d * p))))
    have hDisj : (Q : Set ℕ).PairwiseDisjoint C := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
      have hp₁P : p₁.Prime := hp₁.2
      have hp₂P : p₂.Prime := hp₂.2
      refine Finset.disjoint_left.mpr (fun n hn₁ hn₂ => ?_)
      simp only [C, Finset.mem_filter] at hn₁ hn₂
      have hd1 : d * p₁ ∣ n := hn₁.2.1
      have hd2 : d * p₂ ∣ n := hn₂.2.1
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hmul : d * p₁ ∣ d * (p₂ * (n / (d * p₂))) := by
          rw [← mul_assoc, Nat.mul_div_cancel' hd2]
          exact hd1
        have hp1_dvd : p₁ ∣ p₂ * (n / (d * p₂)) := (Nat.mul_dvd_mul_iff_left hd).mp hmul
        have hnot : ¬ p₁ ∣ p₂ := by
          intro hdvd
          rcases (Nat.dvd_prime hp₂P).mp hdvd with h1 | h12
          · exact hp₁P.ne_one h1
          · exact hne h12
        exact hn₂.2.2 p₁ hp₁P hlt ((hp₁P.dvd_mul.mp hp1_dvd).resolve_left hnot)
      · have hmul : d * p₂ ∣ d * (p₁ * (n / (d * p₁))) := by
          rw [← mul_assoc, Nat.mul_div_cancel' hd1]
          exact hd2
        have hp2_dvd : p₂ ∣ p₁ * (n / (d * p₁)) := (Nat.mul_dvd_mul_iff_left hd).mp hmul
        have hnot : ¬ p₂ ∣ p₁ := by
          intro hdvd
          rcases (Nat.dvd_prime hp₁P).mp hdvd with h1 | h21
          · exact hp₂P.ne_one h1
          · exact hne h21.symm
        exact hn₁.2.2 p₂ hp₂P hlt ((hp₂P.dvd_mul.mp hp2_dvd).resolve_left hnot)
    have hDisjBC : Disjoint B (Q.biUnion C) := by
      rw [Finset.disjoint_left]
      intro n hnB hnC
      rw [Finset.mem_biUnion] at hnC
      rcases hnC with ⟨p, hpQ, hnCp⟩
      simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hpQ
      simp only [C, Finset.mem_filter] at hnCp
      simp only [B, Finset.mem_filter] at hnB
      have hdp : d * p ∣ d * (n / d) := by
        rw [Nat.mul_div_cancel' hnB.2.1]
        exact hnCp.2.1
      exact hnB.2.2 p hpQ.2 hpQ.1.2 ((Nat.mul_dvd_mul_iff_left hd).mp hdp)
    have hUnion : B ∪ Q.biUnion C = A := by
      ext n
      simp only [Finset.mem_union, Finset.mem_biUnion, A, B, C, Q, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro (⟨hnX, hdn, hfor⟩ | ⟨p, ⟨⟨hup, hpv⟩, hpP⟩, hnX, hdpn, hfor⟩)
        · exact ⟨hnX, hdn, fun r hr hru => hfor r hr (lt_of_lt_of_le hru huv)⟩
        · have hdn : d ∣ n := dvd_trans (dvd_mul_right d p) hdpn
          refine ⟨hnX, hdn, fun r hr hru hrd => ?_⟩
          have hrp : r < p := lt_of_lt_of_le hru hup
          have hmul : n / d = p * (n / (d * p)) := by
            have h1 : d * (n / d) = d * (p * (n / (d * p))) := by
              rw [Nat.mul_div_cancel' hdn, ← mul_assoc, Nat.mul_div_cancel' hdpn]
            exact Nat.mul_left_cancel hd h1
          rw [hmul] at hrd
          have hnot : ¬ r ∣ p := by
            intro hdvd
            rcases (Nat.dvd_prime hpP).mp hdvd with h1 | rfl
            · exact hr.ne_one h1
            · exact lt_irrefl r hrp
          exact hfor r hr hrp ((hr.dvd_mul.mp hrd).resolve_left hnot)
      · rintro ⟨hnX, hdn, hfor⟩
        by_cases hB : ∀ r : ℕ, Nat.Prime r → r < v → ¬ r ∣ (n / d)
        · exact Or.inl ⟨hnX, hdn, hB⟩
        · push Not at hB
          rcases hB with ⟨r₀, hr₀P, hr₀v, hr₀d⟩
          have hmpos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hnX.1 hdn) hd
          have hm_ne1 : n / d ≠ 1 := by
            intro hm1
            rw [hm1] at hr₀d
            exact hr₀P.ne_one (Nat.dvd_one.mp hr₀d)
          set p := (n / d).minFac
          have hpP : p.Prime := Nat.minFac_prime hm_ne1
          have hpm : p ∣ n / d := Nat.minFac_dvd (n / d)
          have hpr₀ : p ≤ r₀ := Nat.minFac_le_of_dvd hr₀P.two_le hr₀d
          have hpv : p < v := lt_of_le_of_lt hpr₀ hr₀v
          have hup : u ≤ p := by
            by_contra hlt
            push Not at hlt
            exact hfor p hpP hlt hpm
          have hdpn : d * p ∣ n := by
            have := Nat.mul_dvd_mul_left d hpm
            rwa [Nat.mul_div_cancel' hdn] at this
          refine Or.inr ⟨p, ⟨⟨hup, hpv⟩, hpP⟩, hnX, hdpn, ?_⟩
          intro r hr hrp hrd
          have hr_dvd_m : r ∣ n / d := by
            have h1 : n / d = p * (n / (d * p)) := by
              have h2 : d * (n / d) = d * (p * (n / (d * p))) := by
                rw [Nat.mul_div_cancel' hdn, ← mul_assoc, Nat.mul_div_cancel' hdpn]
              exact Nat.mul_left_cancel hd h2
            rw [h1]
            exact dvd_mul_of_dvd_right hrd p
          exact Nat.not_lt_of_ge (Nat.minFac_le_of_dvd hr.two_le hr_dvd_m) hrp
    have hsum : ∑ n ∈ B, f n + ∑ p ∈ Q, ∑ n ∈ C p, f n = ∑ n ∈ A, f n := by
      rw [← Finset.sum_biUnion hDisj, ← Finset.sum_union hDisjBC, hUnion]
    change ∑ n ∈ B, f n = ∑ n ∈ A, f n - ∑ p ∈ Q, ∑ n ∈ C p, f n
    linarith
  have hp_step : ∀ (f : ℕ → ℝ) (p : ℕ), p ∈ P_int →
      S f p p = S f p w - ∑ q ∈ (Finset.Ico w p).filter Nat.Prime, S f (p * q) q := by
    intro f p hp
    simp only [P_int, Finset.mem_filter, Finset.mem_Ico] at hp
    simpa only [one_mul] using hbuchstab f p w p hp.2.one_le hw hp.1.1
  have hdouble : ∀ (f : ℕ → ℝ),
      ∑ p ∈ P_int, ∑ q ∈ (Finset.Ico w p).filter Nat.Prime, S f (p * q) q =
        ∑ pq ∈ P_pairs, S f (pq.1 * pq.2) pq.2 := by
    intro f
    symm
    refine Finset.sum_finset_product P_pairs P_int (fun p => (Finset.Ico w p).filter Nat.Prime) ?_
    intro ⟨p, q⟩
    simp only [P_pairs, P_int, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨⟨hwp, hpz⟩, hpP⟩, ⟨⟨hwq, _⟩, hqP⟩⟩, hqp⟩
      exact ⟨⟨⟨hwp, hpz⟩, hpP⟩, ⟨⟨hwq, hqp⟩, hqP⟩⟩
    · rintro ⟨⟨⟨hwp, hpz⟩, hpP⟩, ⟨⟨hwq, hqp⟩, hqP⟩⟩
      exact ⟨⟨⟨⟨hwp, hpz⟩, hpP⟩, ⟨⟨hwq, lt_trans hqp hpz⟩, hqP⟩⟩, hqp⟩
  have expand_S : ∀ (f : ℕ → ℝ),
      S f 1 z = S f 1 w - ∑ p ∈ P_int, S f p w + ∑ pq ∈ P_pairs, S f (pq.1 * pq.2) pq.2 := by
    intro f
    have hbase := hbuchstab f 1 w z le_rfl hw hwz
    have hP_eq : (Finset.Ico w z).filter Nat.Prime = P_int := rfl
    have hsum_p : ∑ p ∈ P_int, S f (1 * p) p =
        ∑ p ∈ P_int, (S f p w - ∑ q ∈ (Finset.Ico w p).filter Nat.Prime, S f (p * q) q) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [one_mul]
      exact hp_step f p hp
    rw [hP_eq, hsum_p, Finset.sum_sub_distrib, hdouble f] at hbase
    linarith
  have hSa := expand_S a
  have hSb := expand_S b
  have hsplit_a : ∑ pq ∈ P_pairs, S a (pq.1 * pq.2) pq.2 =
      ∑ pq ∈ P_pairs.filter (fun pq => pq ∈ V), S a (pq.1 * pq.2) pq.2 +
      ∑ pq ∈ P_pairs.filter (fun pq => pq ∉ V), S a (pq.1 * pq.2) pq.2 :=
    (Finset.sum_filter_add_sum_filter_not P_pairs (fun pq => pq ∈ V)
      (fun pq => S a (pq.1 * pq.2) pq.2)).symm
  have hsplit_b : ∑ pq ∈ P_pairs, S b (pq.1 * pq.2) pq.2 =
      ∑ pq ∈ P_pairs.filter (fun pq => pq ∈ V), S b (pq.1 * pq.2) pq.2 +
      ∑ pq ∈ P_pairs.filter (fun pq => pq ∉ V), S b (pq.1 * pq.2) pq.2 :=
    (Finset.sum_filter_add_sum_filter_not P_pairs (fun pq => pq ∈ V)
      (fun pq => S b (pq.1 * pq.2) pq.2)).symm
  have hw0 : -(S a 1 w - lam * S b 1 w) ≤ |S a 1 w - lam * S b 1 w| := neg_le_abs _
  have hw1 : ∑ p ∈ P_int, (S a p w - lam * S b p w) ≤
      ∑ p ∈ P_int, |S a p w - lam * S b p w| :=
    Finset.sum_le_sum (fun p _ => le_abs_self _)
  have hw2 : -(∑ pq ∈ P_pairs.filter (fun pq => pq ∈ V),
        (S a (pq.1 * pq.2) pq.2 - lam * S b (pq.1 * pq.2) pq.2)) ≤
      ∑ pq ∈ P_pairs.filter (fun pq => pq ∈ V),
        |S a (pq.1 * pq.2) pq.2 - lam * S b (pq.1 * pq.2) pq.2| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun pq _ => neg_le_abs _)
  have hnonneg_a : 0 ≤ ∑ pq ∈ P_pairs.filter (fun pq => pq ∉ V), S a (pq.1 * pq.2) pq.2 :=
    Finset.sum_nonneg (fun pq _ => hS_nonneg a ha _ _)
  have hsum_sub_w : ∑ p ∈ P_int, (S a p w - lam * S b p w) =
      ∑ p ∈ P_int, S a p w - lam * ∑ p ∈ P_int, S b p w := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hsum_sub_V : ∑ pq ∈ P_pairs.filter (fun pq => pq ∈ V),
        (S a (pq.1 * pq.2) pq.2 - lam * S b (pq.1 * pq.2) pq.2) =
      ∑ pq ∈ P_pairs.filter (fun pq => pq ∈ V), S a (pq.1 * pq.2) pq.2 -
      lam * ∑ pq ∈ P_pairs.filter (fun pq => pq ∈ V), S b (pq.1 * pq.2) pq.2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hlam_Sb : lam * S b 1 z = lam * S b 1 w - lam * ∑ p ∈ P_int, S b p w +
      lam * ∑ pq ∈ P_pairs.filter (fun pq => pq ∈ V), S b (pq.1 * pq.2) pq.2 +
      lam * ∑ pq ∈ P_pairs.filter (fun pq => pq ∉ V), S b (pq.1 * pq.2) pq.2 := by
    rw [hSb, hsplit_b]
    ring
  have hgoal : lam * S b 1 z -
      |S a 1 w - lam * S b 1 w| -
      (∑ p ∈ P_int, |S a p w - lam * S b p w|) -
      (∑ pq ∈ P_pairs.filter (fun pq => pq ∈ V),
        |S a (pq.1 * pq.2) pq.2 - lam * S b (pq.1 * pq.2) pq.2|) -
      lam * (∑ pq ∈ P_pairs.filter (fun pq => pq ∉ V),
        S b (pq.1 * pq.2) pq.2) ≤
      S a 1 z := by
    linarith [hSa, hlam_Sb, hsplit_a, hw0, hw1, hw2, hnonneg_a, hsum_sub_w, hsum_sub_V]
  convert hgoal
