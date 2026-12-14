import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Defs

open scoped BigOperators
namespace R24
def pd (A : Finset ℕ) : ℕ := ∏ p ∈ A, p

lemma prime_pd_iff {P A : Finset ℕ} {p : ℕ} (hA : A ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (hp : p.Prime) : p ∣ pd A ↔ p ∈ A := by
  unfold pd
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have h := (Nat.dvd_prime (hP q (hA hq))).mp hpq
    rcases h with h | rfl
    · exact (hp.ne_one h).elim
    · exact hq
  · exact fun h => ⟨p, h, dvd_refl p⟩

lemma quotient_survivor {P A : Finset ℕ} {n m : ℕ} (hA : A ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (hn : n = pd A * m) :
    (∀ p ∈ P, ¬ p ∣ m) ↔
      A = P.filter (fun p => p ∣ n) ∧
        (∀ p ∈ P.filter (fun q => q ∣ n), ¬ p^2 ∣ n) := by
  classical
  constructor
  · intro hM
    have hEq : A = P.filter (fun p => p ∣ n) := by
      ext p
      rw [Finset.mem_filter]
      constructor
      · intro h
        have hp := hP p (hA h)
        refine ⟨hA h, ?_⟩
        rw [hn]
        exact dvd_mul_of_dvd_left ((prime_pd_iff hA hP hp).2 h) m
      · rintro ⟨hPp, hpN⟩
        have hp := hP p hPp
        rw [hn] at hpN
        rcases (hp.dvd_mul).1 hpN with h | h
        · exact (prime_pd_iff hA hP hp).1 h
        · exact (hM p hPp h).elim
    refine ⟨hEq, ?_⟩
    intro p hC hSq
    have hAp : p ∈ A := hEq.symm ▸ hC
    have hPp := hA hAp
    have hp := hP p hPp
    have hsplit : pd A = p * pd (A.erase p) := by
      unfold pd
      exact (Finset.mul_prod_erase A id hAp).symm
    rw [hn, hsplit, mul_assoc, pow_two] at hSq
    have hdiv : p ∣ pd (A.erase p) * m := Nat.dvd_of_mul_dvd_mul_left hp.pos hSq
    rcases hp.dvd_mul.mp hdiv with h | h
    · have hm := (prime_pd_iff ((Finset.erase_subset p A).trans hA) hP hp).1 h
      exact (Finset.notMem_erase p A) hm
    · exact hM p hPp h
  · rintro ⟨hEq, hSq⟩ p hpP hpm
    have hnP : p ∣ n := by
      rw [hn]
      exact dvd_mul_of_dvd_right hpm (pd A)
    have hcp : p ∈ P.filter (fun p => p ∣ n) := Finset.mem_filter.2 ⟨hpP, hnP⟩
    have hap : p ∈ A := hEq.symm ▸ hcp
    have hpa := (prime_pd_iff hA hP (hP p hpP)).2 hap
    apply hSq p hcp
    rw [hn, pow_two]
    exact Nat.mul_dvd_mul hpa hpm
end R24

namespace QLOT
lemma survivor {A P : Finset ℕ} {n : ℕ} (hAP : A ⊆ P)
    (hp : ∀ p ∈ P, p.Prime) (hn : 0 < n)
    (hA : (∏ p ∈ A, p) ∣ n) :
    (P.filter (fun p => (∏ q ∈ A, q) * p ∣ n)) = ∅ ↔
      A = P.filter (fun p => p ∣ n) ∧
      ∀ p ∈ P.filter (fun p => p ∣ n), ¬ p^2 ∣ n := by
  classical
  obtain ⟨m, hm⟩ := hA
  have hpA : 0 < ∏ q ∈ A, q := by
    by_contra! h
    have hz : (∏ q ∈ A, q) = 0 := Nat.eq_zero_of_le_zero h
    simp [hm, hz] at hn
  rw [← R24.quotient_survivor hAP hp hm]
  simp only [Finset.filter_eq_empty_iff]
  apply forall₂_congr
  intro p hpP
  rw [hm, Nat.mul_dvd_mul_iff_left hpA]
end QLOT

open Finset
namespace QLOT

def alt (X : Finset ℕ) (s : ℕ) : ℤ :=
  ∑ B ∈ X.powerset, if B.card ≤ s then (-1:ℤ)^B.card else 0

lemma alt_eq (X : Finset ℕ) (s : ℕ) (hs : s ≤ X.card) :
    alt X s = ∑ j ∈ range (s+1), ((-1:ℤ)^j * X.card.choose j) := by
  unfold alt
  rw [sum_powerset_apply_card (f := fun i => if i ≤ s then (-1:ℤ)^i else 0)]
  simp only [nsmul_eq_mul', ite_mul, zero_mul]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

lemma alt_full (X : Finset ℕ) {s : ℕ} (hs : X.card ≤ s) :
    alt X s = if X = ∅ then 1 else 0 := by
  unfold alt
  rw [← sum_powerset_neg_one_pow_card]
  exact sum_congr rfl fun B hB => ite_eq_left ((card_le_card (mem_powerset.mp hB)).trans hs)

lemma alt_sign (X : Finset ℕ) (s : ℕ) :
    (Odd s → alt X s ≤ if X = ∅ then 1 else 0) ∧
    (Even s → (if X = ∅ then 1 else 0) ≤ alt X s) := by
  by_cases hs : X.card ≤ s
  · rw [alt_full X hs]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  have hne : X ≠ ∅ := by intro h; simp [h] at hs
  rw [alt_eq X s (le_of_not_ge hs), ite_eq_right hne]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hne))
  rw [hm, Int.alternating_sum_range_choose_eq_choose]
  constructor
  · intro ho
    rw [ho.neg_one_pow, neg_one_mul]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  · intro he
    rw [he.neg_one_pow, one_mul]
    exact Int.natCast_nonneg _

def label (A : Finset ℕ) : ℕ := ∏ p ∈ A, p

def inner (n : ℕ) (P A : Finset ℕ) (s : ℕ) : ℤ :=
  ∑ B ∈ P.powerset, if B.card ≤ s ∧ label A * label B ∣ n then (-1:ℤ)^B.card else 0

lemma zero_inner {n : ℕ} {P A : Finset ℕ} (h : ¬label A ∣ n) (s : ℕ) :
    inner n P A s = 0 := by
  refine sum_eq_zero fun B _ => ite_eq_right ?_
  exact fun hh => h (dvd_of_mul_right_dvd hh.2)

lemma inner_eq {n : ℕ} {P A : Finset ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime) (h : label A ∣ n) (s : ℕ) :
    inner n P A s = alt (P.filter fun p => label A * p ∣ n) s := by
  obtain ⟨q, rfl⟩ := h
  have hpos : 0 < label A := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hn)
  let T := P.filter fun p => label A * p ∣ label A * q
  have ht : T.powerset = P.powerset.filter (fun B => label A * label B ∣ label A * q) := by
    ext B
    rw [mem_powerset, mem_filter, mem_powerset, Nat.mul_dvd_mul_iff_left hpos]
    constructor
    · intro hB
      exact ⟨fun p hbp => (mem_filter.mp (hB hbp)).1,
        prod_primes_dvd q (fun p hbp => (hp p (mem_filter.mp (hB hbp)).1).prime)
          fun p hbp => (Nat.mul_dvd_mul_iff_left hpos).mp (mem_filter.mp (hB hbp)).2⟩
    · rintro ⟨hBP, hd⟩ p hbp
      exact mem_filter.mpr ⟨hBP hbp, (Nat.mul_dvd_mul_iff_left hpos).mpr
        ((dvd_prod_of_mem (fun x => x) hbp).trans hd)⟩
  change inner _ _ _ _ = alt T _
  unfold inner alt
  rw [ht, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  by_cases hh : label A * label B ∣ label A * q <;> simp [hh]

lemma inner_sign {n : ℕ} {P A : Finset ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime) (s : ℕ) :
    (Odd s → inner n P A s ≤ inner n P A P.card) ∧
    (Even s → inner n P A P.card ≤ inner n P A s) := by
  by_cases h : label A ∣ n
  · rw [inner_eq hn hp h s, inner_eq hn hp h P.card,
      alt_full _ (card_filter_le _ _)]
    exact alt_sign _ s
  · rw [zero_inner h s, zero_inner h P.card]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

lemma inner_full {n : ℕ} {P A : Finset ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime) (hAP : A ⊆ P) :
    let C := P.filter fun p => p ∣ n
    inner n P A P.card = if A = C then (if ∀ p ∈ C, ¬ p^2 ∣ n then 1 else 0) else 0 := by
  intro C
  by_cases h : label A ∣ n
  · rw [inner_eq hn hp h P.card, alt_full _ (card_filter_le _ _)]
    have hh : (P.filter fun p => label A * p ∣ n) = ∅ ↔
        A = C ∧ ∀ p ∈ C, ¬p^2 ∣ n := survivor hAP hp hn h
    simp only [hh]
    by_cases he : A = C <;> simp [he]
  · have hne : A ≠ C := by
      intro he
      apply h
      rw [he]
      exact prod_primes_dvd n (fun p hm => (hp p (mem_filter.mp hm).1).prime)
        fun p hm => (mem_filter.mp hm).2
    rw [zero_inner h P.card, ite_eq_right hne]

end QLOT

open QLOT

theorem Conjectures.TwinPrimes.QuotientLabelOverlapTruncations : (by
  classical
  exact
    ∀ (n k : ℕ) (S P : Finset ℕ), 0 < n → 0 < k → S ⊆ P → (∀ p ∈ P, p.Prime) →
    let d := fun A : Finset ℕ => ∏ p ∈ A, p
    let F := fun s : ℕ => ∑ A ∈ S.powersetCard k, ∑ B ∈ P.powerset, if B.card ≤ s ∧ d A*d B ∣ n then (-1:ℤ)^B.card else 0
    let C := P.filter fun p => p ∣ n
    let b := if C.card = k ∧ C ⊆ S ∧ (∀ p ∈ C, ¬ p^2 ∣ n) then (1:ℤ) else 0
    F P.card = b ∧ ∀ s, (Odd s → F s ≤ b) ∧ (Even s → b ≤ F s)) := by
  intro n k S P hn _hk hSP hp d F C b
  have hfull : F P.card = b := by
    change (∑ A ∈ S.powersetCard k, inner n P A P.card) = b
    have hrow : (∑ A ∈ S.powersetCard k, inner n P A P.card) =
        ∑ A ∈ S.powersetCard k, if A = C then
          (if ∀ p ∈ C, ¬p^2 ∣ n then (1:ℤ) else 0) else 0 := by
      exact sum_congr rfl fun A hA =>
        inner_full hn hp ((mem_powersetCard.mp hA).1.trans hSP)
    rw [hrow, sum_ite_eq']
    simp only [mem_powersetCard]
    unfold b
    by_cases h₁ : C.card = k <;> by_cases h₂ : C ⊆ S <;> simp [h₁, h₂]
  refine ⟨hfull, ?_⟩
  intro s
  rw [← hfull]
  change (Odd s → (∑ A ∈ S.powersetCard k, inner n P A s) ≤
    ∑ A ∈ S.powersetCard k, inner n P A P.card) ∧
     (Even s → (∑ A ∈ S.powersetCard k, inner n P A P.card) ≤
       ∑ A ∈ S.powersetCard k, inner n P A s)
  exact ⟨fun ho => sum_le_sum fun A _ => (inner_sign (A := A) hn hp s).1 ho,
    fun he => sum_le_sum fun A _ => (inner_sign (A := A) hn hp s).2 he⟩
