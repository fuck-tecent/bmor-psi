import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

/-! Group the two squarefree sums by the least common multiple of their indices.
For small indices we first evaluate the sum over all divisors of a fixed modulus,
then recover the exact coefficient by induction over its proper divisors. -/

noncomputable section
namespace PrimeMid
open Finset

def bucket (R D l : ℕ) : Finset (ℕ × ℕ) :=
  ((Q R) ×ˢ (Q D)).filter (fun z => Nat.lcm z.1 z.2 = l)

theorem lcm_mem_Q {R D q d : ℕ} (hq : q ∈ Q R) (hd : d ∈ Q D) :
    Nat.lcm q d ∈ Q (R * D) := by
  obtain ⟨hq, sq⟩ := mem_filter.mp hq
  obtain ⟨hd, sd⟩ := mem_filter.mp hd
  obtain ⟨hq0, hqR⟩ := mem_Icc.mp hq
  obtain ⟨hd0, hdD⟩ := mem_Icc.mp hd
  have hpos := Nat.lcm_pos hq0 hd0
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, ?_⟩, ?_⟩
  · exact (Nat.le_of_dvd (Nat.mul_pos hq0 hd0) (Nat.lcm_dvd_mul q d)).trans
      (Nat.mul_le_mul hqR hdD)
  · refine Nat.squarefree_of_factorization_le_one hpos.ne' fun p => ?_
    rw [Nat.factorization_lcm sq.ne_zero sd.ne_zero, Finsupp.sup_apply]
    exact sup_le (sq.natFactorization_le_one p) (sd.natFactorization_le_one p)

theorem bucket_sum (R D : ℕ) (F : ℕ × ℕ → ℝ) :
    (∑ q ∈ Q R, ∑ d ∈ Q D, F (q,d)) =
      ∑ l ∈ Q (R * D), ∑ z ∈ bucket R D l, F z := by
  rw [← sum_product]
  refine (sum_fiberwise_of_maps_to (g := fun z => Nat.lcm z.1 z.2) ?_ F).symm
  intro z hz
  exact lcm_mem_Q (mem_product.mp hz).1 (mem_product.mp hz).2

theorem bucket_card_three {R D l : ℕ} (hl : Squarefree l) :
    (bucket R D l).card ≤ 3 ^ l.primeFactors.card := by
  rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← Nat.card_pair_lcm_eq hl]
  apply card_le_card
  intro z hz
  have he := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, he⟩
  · exact Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_left z.1 z.2, hl.ne_zero⟩
  · exact Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_right z.1 z.2, hl.ne_zero⟩

theorem bucket_card {R D l : ℕ} (hl : Squarefree l) :
    (bucket R D l).card ≤ 4 ^ l.primeFactors.card :=
  (bucket_card_three hl).trans (Nat.pow_le_pow_left (by decide) _)

private theorem divisor_mem_Q {T l n : ℕ} (hl : l ∈ Q T) (hn : n ∈ l.divisors) :
    n ∈ Q T := by
  obtain ⟨hl, sl⟩ := mem_filter.mp hl
  have hnl := Nat.dvd_of_mem_divisors hn
  obtain ⟨hl0, hlT⟩ := mem_Icc.mp hl
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn,
    (Nat.le_of_dvd hl0 hnl).trans hlT⟩, sl.squarefree_of_dvd hnl⟩

private theorem lcm_filter {R D l : ℕ} (hDR : D ≤ R) (hl : l ∈ Q D) :
    ((Q R) ×ˢ (Q D)).filter (fun z => Nat.lcm z.1 z.2 ∈ l.divisors) =
      l.divisors ×ˢ l.divisors := by
  obtain ⟨hlt, sl⟩ := mem_filter.mp hl
  have hlR : l ∈ Q R := mem_filter.mpr ⟨mem_Icc.mpr
    ⟨(mem_Icc.mp hlt).1, (mem_Icc.mp hlt).2.trans hDR⟩, sl⟩
  ext z
  rw [mem_filter, mem_product, mem_product]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨hq, hd⟩ := Nat.lcm_dvd_iff.mp (Nat.dvd_of_mem_divisors h)
    exact ⟨Nat.mem_divisors.mpr ⟨hq, sl.ne_zero⟩, Nat.mem_divisors.mpr ⟨hd, sl.ne_zero⟩⟩
  · rintro ⟨hq, hd⟩
    exact ⟨⟨divisor_mem_Q hlR hq, divisor_mem_Q hl hd⟩,
      Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
        ⟨Nat.dvd_of_mem_divisors hq, Nat.dvd_of_mem_divisors hd⟩, sl.ne_zero⟩⟩

/-- The divisors of a squarefree modulus correspond to subsets of its prime factors. -/
theorem sum_divisors_kp (F : ℕ → Ker) (a b : ℕ) {l : ℕ} (hl : Squarefree l) :
    (∑ d ∈ l.divisors, kp F d a b) = ∏ p ∈ l.primeFactors, (1 + F p a b) := by
  rw [prod_one_add]
  refine sum_bij' (fun d _ => d.primeFactors) (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hl.ne_zero)
  · intro s hs
    refine Nat.mem_divisors.mpr ⟨?_, hl.ne_zero⟩
    exact (prod_dvd_prod_of_subset s l.primeFactors id (mem_powerset.mp hs)).trans
      l.prod_primeFactors_dvd
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (hl.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro s hs
    exact Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp))
  · intro d _
    rfl

private theorem sum_divisors_bucket {R D l a b : ℕ} (hDR : D ≤ R) (hl : l ∈ Q D)
    (hlocal : ∀ p : ℕ, p.Prime → p ≤ D →
      V p a b + U p a b + V p a b * U p a b = K p a b) :
    (∑ n ∈ l.divisors, ∑ z ∈ bucket R D n, kp V z.1 a b * kp U z.2 a b) =
      ∑ n ∈ l.divisors, kp K n a b := by
  obtain ⟨hlD, sl⟩ := mem_filter.mp hl
  unfold bucket
  rw [sum_fiberwise_eq_sum_filter, lcm_filter hDR hl, sum_product,
    ← sum_mul_sum _ _ (fun q => kp V q a b) (fun d => kp U d a b),
    sum_divisors_kp V a b sl, sum_divisors_kp U a b sl, sum_divisors_kp K a b sl,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rw [← hlocal p (Nat.prime_of_mem_primeFactors hp)
    ((Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hlD).2)]
  ring

theorem bucket_eq_of_local {R D l a b : ℕ} (hDR : D ≤ R) (hl : l ∈ Q D)
    (hlocal : ∀ p : ℕ, p.Prime → p ≤ D →
      V p a b + U p a b + V p a b * U p a b = K p a b) :
    (∑ z ∈ bucket R D l, kp V z.1 a b * kp U z.2 a b) = kp K l a b := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    have sl := (mem_filter.mp hl).2
    have hmem := Nat.mem_divisors_self l sl.ne_zero
    have he := sum_divisors_bucket hDR hl hlocal
    rw [← sum_erase_add _ _ hmem, ← sum_erase_add l.divisors (fun n => kp K n a b) hmem] at he
    have hproper : (∑ n ∈ l.divisors.erase l, ∑ z ∈ bucket R D n, kp V z.1 a b * kp U z.2 a b) =
        ∑ n ∈ l.divisors.erase l, kp K n a b := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hne, hd⟩ := mem_erase.mp hn
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero sl.ne_zero) (Nat.dvd_of_mem_divisors hd)
      exact ih n (lt_of_le_of_ne hle hne) (divisor_mem_Q hl hd)
    rw [hproper] at he
    exact add_left_cancel he

end PrimeMid
