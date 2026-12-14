import Mathlib

open Finset

namespace VisibleDiv

lemma bound {B M n r : ℕ} (hB : B ≤ M) (hbig : M*B < 2*n)
    (hs : Squarefree n) (hc : n.primeFactors.card = 2*r+1)
    (h : ∀ D ⊆ n.primeFactors, D.card = r → 2*(∏ p ∈ D, p) ≤ B) :
    ∀ D ⊆ n.primeFactors, ((∏ p ∈ D, p) ≤ M ↔ D.card ≤ r) := by
  have small : ∀ D ⊆ n.primeFactors, D.card ≤ r → 2*(∏ p ∈ D, p) ≤ B := by
    intro D hd hr
    obtain ⟨E,hde,he,hec⟩ := exists_subsuperset_card_eq hd hr (by omega : r ≤ n.primeFactors.card)
    have hp : 0 < ∏ p ∈ E, p := prod_pos fun p hpe => (Nat.prime_of_mem_primeFactors (he hpe)).pos
    have := Nat.le_of_dvd hp (prod_dvd_prod_of_subset D E id hde)
    change (∏ p ∈ D, p) ≤ ∏ p ∈ E, p at this
    specialize h E he hec
    omega
  intro D hd
  constructor
  · intro hm
    by_contra hnot
    have hcomp := small _ sdiff_subset (by rw [card_sdiff_of_subset hd]; omega : (n.primeFactors \ D).card ≤ r)
    have e := Nat.mul_le_mul hcomp hm
    rw [mul_assoc, prod_sdiff hd, Nat.prod_primeFactors_of_squarefree hs, mul_comm B] at e
    omega
  · intro hr
    specialize small D hd hr
    omega

end VisibleDiv

set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.FixedEvenSquareRootVisibleDivisorClassification : (by
  classical
  exact ∀ (B M : ℕ) (X : Finset ℕ) (w : ℕ → ℝ), 1 ≤ B → B ≤ M →
    let A := fun n : ℕ => n.primeFactors.filter (fun p => p ≤ M)
    (∀ n ∈ X, M < n ∧ M*B < 2*n ∧ n < (M+1)^2 ∧ Squarefree n ∧
      (((∃ q ∈ n.primeFactors, M < q) ∧ (A n).card ≤ 2) ∨
       (n.primeFactors.card = 3 ∧ (∀ p ∈ n.primeFactors, 2*p ≤ B)) ∨
       (n.primeFactors.card = 5 ∧ (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
         p ≠ q → 2*p*q ≤ B)))) →
    let O := fun n : ℕ =>
      (A n).powerset.filter (fun D => D.card ≤ 2 ∧ (D.card = 2 → (A n).card ≠ 3))
    (∀ n ∈ X, (n.Prime ↔ A n = ∅) ∧
      (A n).card ∈ ({0,1,2,3,5} : Finset ℕ) ∧
      n.divisors.filter (fun d => d ≤ M) = (O n).image (fun D => ∏ p ∈ D, p)) ∧
    ((∀ D : Finset ℕ, D.card ≤ 2 →
      (∑ n ∈ X.filter (fun n => D ⊆ A n ∧ (D.card = 2 → (A n).card ≠ 3)),
        w n) = 0) →
      ∀ d ∈ Finset.Icc 1 M, (∑ n ∈ X.filter (fun n => d ∣ n), w n) = 0)) := by
  intro B M X w hb hB A hx O
  have hmain : ∀ n ∈ X, (n.Prime ↔ A n = ∅) ∧
      (A n).card ∈ ({0,1,2,3,5} : Finset ℕ) ∧
      n.divisors.filter (fun d => d ≤ M) = (O n).image (fun D => ∏ p ∈ D, p) := by
    intro n hn
    obtain ⟨hm, hbig, hsq, hs, casesN⟩ := hx n hn
    have hn0 : n ≠ 0 := by omega
    have ha : A n ⊆ n.primeFactors := filter_subset _ _
    constructor
    · constructor
      · intro hp
        simp [A, hp.primeFactors, hm]
      · intro he
        by_contra hnp
        have hh := Nat.minFac_sq_le_self (by omega) hnp
        have hl : n.minFac ≤ M := by
          by_contra! hh'
          exact (not_le.mpr hsq) ((Nat.pow_le_pow_left hh' 2).trans hh)
        have hmem : n.minFac ∈ A n := mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, hn0⟩, hl⟩
        simp [he] at hmem
    have dataN : (A n).card ∈ ({0,1,2,3,5} : Finset ℕ) ∧
        ∀ D ⊆ A n, ((∏ p ∈ D, p) ≤ M ↔ D.card ≤ 2 ∧ (D.card = 2 → (A n).card ≠ 3)) := by
      rcases casesN with ⟨⟨q,hq,hqm⟩,hcard⟩ | ⟨hc,hp⟩ | ⟨hc,hp⟩
      · refine ⟨by simp only [mem_insert, mem_singleton]; omega, ?_⟩
        intro D hd
        have hdc := card_le_card hd
        have hsub : insert q D ⊆ n.primeFactors := insert_subset hq (hd.trans ha)
        have hnot : q ∉ D := fun h => (not_le.mpr hqm) (mem_filter.mp (hd h)).2
        have he := Nat.le_of_dvd (show 0 < n by omega)
          ((prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n))
        rw [prod_insert hnot] at he
        change q * (∏ p ∈ D, p) ≤ n at he
        refine ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ?_⟩
        by_contra! h
        exact (not_le.mpr hsq) (by rw [sq]; exact (Nat.mul_le_mul hqm h).trans he)
      · have he : A n = n.primeFactors := filter_eq_self.mpr fun p h => by have := hp p h; omega
        rw [he]
        have h := VisibleDiv.bound (r := 1) hB hbig hs hc (by
          intro D hd hd1
          obtain ⟨p,rfl⟩ := card_eq_one.mp hd1
          simpa using hp p (hd (by simp)))
        refine ⟨by simp [hc], fun D hd => ?_⟩
        rw [h D hd, hc]
        omega
      · have h := VisibleDiv.bound (r := 2) hB hbig hs hc (by
          intro D hd hd2
          obtain ⟨p,q,hne,rfl⟩ := card_eq_two.mp hd2
          simpa [hne, mul_assoc] using hp p (hd (by simp)) q (hd (by simp)) hne)
        have he : A n = n.primeFactors := filter_eq_self.mpr fun p hmem => by
          simpa using (h {p} (singleton_subset_iff.mpr hmem)).mpr (by simp)
        rw [he]
        refine ⟨by simp [hc], fun D hd => ?_⟩
        rw [h D hd, hc]
        omega
    refine ⟨dataN.1, ?_⟩
    ext d
    constructor
    · intro h
      obtain ⟨hd,hl⟩ := mem_filter.mp h
      have hdv := (Nat.mem_divisors.mp hd).1
      have he := Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hdv)
      have hsub : d.primeFactors ⊆ A n := fun p hp => mem_filter.mpr
        ⟨Nat.primeFactors_mono hdv hn0 hp, (Nat.le_of_dvd
          (Nat.pos_of_dvd_of_pos hdv (by omega)) (Nat.dvd_of_mem_primeFactors hp)).trans hl⟩
      exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_powerset.mpr hsub,
        (dataN.2 _ hsub).mp (he.trans_le hl)⟩, he⟩
    · intro h
      obtain ⟨D,hd,rfl⟩ := mem_image.mp h
      obtain ⟨hd,hc⟩ := mem_filter.mp hd
      have hd' := mem_powerset.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ id
        (hd'.trans ha)).trans (Nat.prod_primeFactors_dvd n),hn0⟩, (dataN.2 D hd').mpr hc⟩
  refine ⟨hmain, ?_⟩
  intro hz d hd
  by_cases hxD : (X.filter (fun n => d ∣ n)).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hxD, sum_empty]
  obtain ⟨m,hm⟩ := hxD
  obtain ⟨hm,hdiv⟩ := mem_filter.mp hm
  have hfree := (hx m hm).2.2.2.1.squarefree_of_dvd hdiv
  have hiff : ∀ n ∈ X, d ∣ n ↔ d.primeFactors ∈ O n := by
    intro n hn
    have hn0 : n ≠ 0 := (hx n hn).2.2.2.1.ne_zero
    have he := (hmain n hn).2.2
    constructor
    · intro hv
      have hh : d ∈ n.divisors.filter (fun x => x ≤ M) :=
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,hn0⟩,(mem_Icc.mp hd).2⟩
      rw [he] at hh
      obtain ⟨D,hD,heq⟩ := mem_image.mp hh
      rw [← heq, Nat.primeFactors_prod (s := D) (fun p hp =>
        Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp (mem_filter.mp hD).1 hp)).1)]
      exact hD
    · intro h
      have hsub : d.primeFactors ⊆ n.primeFactors :=
        (mem_powerset.mp (mem_filter.mp h).1).trans (filter_subset _ _)
      have hv := (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
      simpa only [id, Nat.prod_primeFactors_of_squarefree hfree] using hv
  have hc := (mem_filter.mp ((hiff m hm).mp hdiv)).2.1
  rw [← hz _ hc]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter, and_congr_right_iff]
  intro hn
  rw [hiff n hn]
  simp [O,hc]
