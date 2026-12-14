import Mathlib

theorem Conjectures.Goldbach.FixedEvenSmallPrimeDivisorPairing : (by
  classical
  exact ∀ (n : ℕ) (P : Finset ℕ) (w : ℕ → ℂ), 0 < n →
    (∀ p ∈ P, p.Prime ∧ p ∣ n) →
    (∀ p ∈ P, ∀ d : ℕ, p*d ∣ n → ¬ p ∣ d → w (p*d) = -w d) →
    (∀ p ∈ P, ∀ d : ℕ, p^2*d ∣ n → w (p^2*d) = 0) →
    let H := n.divisors.filter (fun d => ∀ p ∈ P, ¬ p ∣ d)
    let sum := fun F : ℕ → ℂ => ∑ d ∈ n.divisors, w d * F d
    (∀ F : ℕ → ℂ, sum F =
      ∑ h ∈ H, w h * (∑ U ∈ P.powerset,
        (-1 : ℂ)^U.card * F (h * ∏ p ∈ U, p))) ∧
    (∀ F : ℕ → ℂ, F 1 = 1 → (∀ a b : ℕ, F (a*b) = F a * F b) →
      sum F = (∑ h ∈ H, w h * F h) * (∏ p ∈ P, (1-F p))) ∧
    (∀ p ∈ P, ∀ D : ℕ,
      (∑ d ∈ n.divisors.filter (fun d => d ≤ D), w d) =
        ∑ d ∈ n.divisors.filter (fun d => ¬ p ∣ d ∧ d ≤ D ∧ D < p*d), w d)) := by
  classical
  intro n P w hn hp hw hz H sm
  let A := fun Q : Finset ℕ => n.divisors.filter (fun d => ∀ q ∈ Q, ¬q ∣ d)
  have pair (Q : Finset ℕ) (hq : Q ⊆ P) (p : ℕ) (pp : p ∈ P) (pq : p ∉ Q)
      (G : ℕ → ℂ) :
      ∑ d ∈ A Q, w d * G d =
        ∑ d ∈ A (insert p Q), w d * (G d - G (p*d)) := by
    obtain ⟨prime, dvd⟩ := hp p pp
    let L := A (insert p Q)
    have mem (d : ℕ) : d ∈ L ↔ d ∈ A Q ∧ ¬p ∣ d := by
      simp [L, A, and_left_comm, and_assoc, and_comm]
    have div (d : ℕ) (hd : d ∈ L) : p*d ∣ n :=
      (prime.coprime_iff_not_dvd.mpr ((mem d).mp hd).2).mul_dvd_of_dvd_of_dvd dvd
        (Nat.mem_divisors.mp (Finset.mem_filter.mp ((mem d).mp hd).1).1).1
    have sub : L.image (p * ·) ⊆ (A Q).filter (fun d => p ∣ d) := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨div d hd, hn.ne'⟩, ?_⟩, dvd_mul_right _ _⟩
      intro q hq' h
      rcases (hp q (hq hq')).1.dvd_mul.mp h with h|h
      · exact pq (((Nat.prime_dvd_prime_iff_eq (hp q (hq hq')).1 prime).mp h) ▸ hq')
      · exact (Finset.mem_filter.mp ((mem d).mp hd).1).2 q hq' h
    have eq : ∑ d ∈ (A Q).filter (fun d => p ∣ d), w d * G d =
        ∑ d ∈ L, w (p*d) * G (p*d) := by
      rw [← Finset.sum_subset sub, Finset.sum_image]
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left prime.pos e
      intro x hx hnL
      obtain ⟨ha, d, rfl⟩ := Finset.mem_filter.mp hx
      obtain ⟨hd, hav⟩ := Finset.mem_filter.mp ha
      have hd' := (Nat.mem_divisors.mp hd).1
      by_cases h : p ∣ d
      · obtain ⟨k, rfl⟩ := h
        rw [← mul_assoc, ← pow_two] at hd' ⊢
        rw [hz p pp k hd', zero_mul]
      exfalso
      refine hnL (Finset.mem_image.mpr ⟨d, (mem d).mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left d p) hd', hn.ne'⟩, ?_⟩, h⟩, rfl⟩)
      exact fun q hq' hqd => hav q hq' (dvd_mul_of_dvd_right hqd p)
    have rest : (A Q).filter (fun d => ¬p ∣ d) = L := by
      ext d
      exact (Finset.mem_filter.trans (mem d).symm)
    rw [← Finset.sum_filter_add_sum_filter_not (A Q) (fun d => p ∣ d), eq, rest,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hw p pp d (div d hd) ((mem d).mp hd).2]
    ring
  have expand (Q : Finset ℕ) (hq : Q ⊆ P) (F : ℕ → ℂ) :
      sm F = ∑ d ∈ A Q, w d * ∑ U ∈ Q.powerset,
        (-1 : ℂ)^U.card * F (d * ∏ p ∈ U, p) := by
    induction Q using Finset.induction_on with
    | empty => simp [A, sm]
    | @insert p Q pq ih =>
      have hs : Q ⊆ P := fun _ h => hq (Finset.mem_insert_of_mem h)
      rw [ih hs, pair Q hs p (hq (Finset.mem_insert_self _ _)) pq]
      refine Finset.sum_congr rfl fun d hd => congrArg (w d * ·) ?_
      rw [Finset.sum_powerset_insert pq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun U hU => ?_
      have pn : p ∉ U := fun ht => pq (Finset.mem_powerset.mp hU ht)
      rw [Finset.card_insert_of_notMem pn, Finset.prod_insert pn, pow_succ,
        show p*d*(∏ i ∈ U, i) = d*(p*∏ i ∈ U, i) by ring]
      ring
  refine ⟨expand P (by exact Finset.Subset.refl _), ?_, ?_⟩
  · intro F h1 hm
    have prodF (U : Finset ℕ) : F (∏ p ∈ U, p) = ∏ p ∈ U, F p := by
      induction U using Finset.induction_on with
      | empty => simpa using h1
      | @insert p U h ih => rw [Finset.prod_insert h, Finset.prod_insert h, hm, ih]
    rw [expand P (Finset.Subset.refl _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.prod_sub (fun _ => (1 : ℂ)) F, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [hm, prodF, Finset.prod_const_one]
    ring
  · intro p pp D
    have e := pair ∅ (Finset.empty_subset _) p pp (by simp)
      (fun d => if d ≤ D then 1 else 0)
    have eq : A (insert p ∅) = n.divisors.filter (fun d => ¬p ∣ d) := by simp [A]
    rw [show A ∅ = n.divisors by simp [A], eq, Finset.sum_filter] at e
    rw [Finset.sum_filter, Finset.sum_filter]
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : d ≤ p*d := Nat.le_mul_of_pos_left d (hp p pp).1.pos
    split_ifs <;> first | ring1 | omega | tauto
