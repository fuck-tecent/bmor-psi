import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairMap
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhSingle
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhEllipse
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhDivisors
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairAvg
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairAvgMain
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhSieve
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLinearSieve

open scoped BigOperators Classical
open Finset Filter Topology ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997

noncomputable section

/-- Helper: real product monotonicity for nonnegative terms. -/
private lemma prod_le_prod_nn {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

private lemma prod_le_one_nn {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hf1 : ∀ x ∈ s, f x ≤ 1) :
    ∏ x ∈ s, f x ≤ 1 := by
  have := prod_le_prod_nn s f (fun _ => 1) hf0 hf1
  simpa using this

/-- Lower bounds `c / log z_sieve ≤ sieveV0 z_sieve` and `c / log z_sieve ≤ sieveV1 z_sieve`,
plus upper bounds `≤ 1`, directly from `gMertens_prod_lower`. -/
lemma sieveV_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ z_sieve : ℕ, 5 ≤ z_sieve →
      c / Real.log (z_sieve : ℝ) ≤ sieveV0 z_sieve ∧
      c / Real.log (z_sieve : ℝ) ≤ sieveV1 z_sieve ∧
      sieveV0 z_sieve ≤ 1 ∧ sieveV1 z_sieve ≤ 1 := by
  obtain ⟨c, hc, hlow⟩ := gMertens_prod_lower
  refine ⟨c, hc, fun z_sieve hz => ?_⟩
  set A := (gPrimaryPrimes (z_sieve - 1)).filter (fun p => 5 ≤ gnorm p)
  set P1 := (Finset.range z_sieve).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set P3 := (Finset.range z_sieve).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 < z_sieve)
  have hlow_z := hlow z_sieve (by omega)
  -- Every q ∈ A has factor (1 - 1 / (gnorm q - 1)) ∈ (0, 1]
  have hA_in : ∀ q ∈ A, 0 ≤ 1 - 1 / ((gnorm q : ℝ) - 1) ∧ 1 - 1 / ((gnorm q : ℝ) - 1) ≤ 1 := fun q hq => by
    have h5 : (5 : ℝ) ≤ (gnorm q : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hq).2
    have h1 : 1 / ((gnorm q : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 0 ≤ 1 / ((gnorm q : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    exact ⟨by linarith, by linarith⟩
  -- Compare sieveV0 and sieveV1 against ∏ q ∈ A, (1 - 1 / (gnorm q - 1)) via fibers over P1 ∪ P3!
  let fib1 : ℕ → Finset GaussianInt := fun p => A.filter (fun q => gnorm q = p)
  have hfib1_card : ∀ p ∈ P1, (fib1 p).card = 2 := fun p hp => by
    rcases Finset.mem_filter.1 hp with ⟨hlt, hpr, h4⟩
    have hlt' : p < z_sieve := Finset.mem_range.1 hlt
    have hp5 : 5 ≤ p := by have := hpr.two_le; omega
    have heq : fib1 p = (gPrimaryPrimes p).filter (fun q => gnorm q = p) := by
      ext q; simp only [fib1, A, Finset.mem_filter, mem_gPrimaryPrimes]
      constructor
      · rintro ⟨⟨⟨hqpp, _⟩, _⟩, hgn⟩; exact ⟨⟨hqpp, hgn.le⟩, hgn⟩
      · rintro ⟨⟨hqpp, _⟩, hgn⟩; exact ⟨⟨⟨hqpp, by omega⟩, by omega⟩, hgn⟩
    rw [heq]; exact card_primaryPrimes_with_gnorm_split hpr h4
  have hfib1_disj : ∀ p1 ∈ P1, ∀ p2 ∈ P1, p1 ≠ p2 → Disjoint (fib1 p1) (fib1 p2) :=
    fun p1 _ p2 _ hne => Finset.disjoint_left.2 fun q h1 h2 =>
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have hV1_ge : ∏ q ∈ A, (1 - 1 / ((gnorm q : ℝ) - 1)) ≤ sieveV1 z_sieve := by
    have hsub : P1.biUnion fib1 ⊆ A := Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _
    have h1 : ∏ q ∈ A, (1 - 1 / ((gnorm q : ℝ) - 1)) ≤ ∏ q ∈ P1.biUnion fib1, (1 - 1 / ((gnorm q : ℝ) - 1)) := by
      rw [← Finset.prod_sdiff hsub]
      have hsd : ∏ q ∈ A \ P1.biUnion fib1, (1 - 1 / ((gnorm q : ℝ) - 1)) ≤ 1 :=
        prod_le_one_nn _ _ (fun q hq => (hA_in q (Finset.mem_sdiff.1 hq).1).1)
          (fun q hq => (hA_in q (Finset.mem_sdiff.1 hq).1).2)
      have hnn : 0 ≤ ∏ q ∈ P1.biUnion fib1, (1 - 1 / ((gnorm q : ℝ) - 1)) :=
        Finset.prod_nonneg fun q hq => (hA_in q (hsub hq)).1
      nlinarith
    rw [Finset.prod_biUnion (fun a ha b hb hne => hfib1_disj a ha b hb hne)] at h1
    refine h1.trans ?_
    unfold sieveV1
    refine prod_le_prod_nn P1 _ _ (fun p hp => Finset.prod_nonneg fun q hq => (hA_in q (Finset.mem_filter.1 hq).1).1) fun p hp => ?_
    have hconst : ∀ q ∈ fib1 p, 1 - 1 / ((gnorm q : ℝ) - 1) = 1 - 1 / ((p : ℝ) - 1) :=
      fun q hq => by rw [(Finset.mem_filter.1 hq).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfib1_card p hp]
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
      have hpr := (Finset.mem_filter.1 hp).2.1; have h4 := (Finset.mem_filter.1 hp).2.2
      exact_mod_cast (by have := hpr.two_le; omega : 5 ≤ p)
    have h1' : (1 - 1 / ((p : ℝ) - 1)) ^ 2 = ((p : ℝ) - 2) ^ 2 / ((p : ℝ) - 1) ^ 2 := by
      field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
    have h2' : 1 - 2 / (p : ℝ) = ((p : ℝ) - 2) / (p : ℝ) := by field_simp [(show (p : ℝ) ≠ 0 by linarith)]
    rw [h1', h2', div_le_div_iff₀ (pow_pos (by linarith) 2) (by linarith)]
    nlinarith
  have hV0_ge : ∏ q ∈ A, (1 - 1 / ((gnorm q : ℝ) - 1)) ≤ sieveV0 z_sieve := by
    set U1 := P1.biUnion fib1
    set U3 := P3.image (fun q : ℕ => (q : GaussianInt))
    have hU1_sub : U1 ⊆ A := Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _
    have hU3_sub : U3 ⊆ A := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.1 hq with ⟨_, hpr, h3, hsq⟩
      have : Fact q.Prime := ⟨hpr⟩
      have hqpp : IsPrimaryPrime (q : GaussianInt) :=
        ⟨isPrimary_natCast hpr.pos, GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q h3⟩
      have hq3 : 3 ≤ q := by have := hpr.two_le; omega
      refine Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hqpp, by rw [gnorm_natCast]; omega⟩, by rw [gnorm_natCast]; nlinarith⟩
    have hdisj : Disjoint U1 U3 := Finset.disjoint_left.2 fun x h1 h3 => by
      rcases Finset.mem_biUnion.1 h1 with ⟨p, hp, hxf⟩
      rcases Finset.mem_image.1 h3 with ⟨q, _, rfl⟩
      have hgn : q ^ 2 = p := by rw [← gnorm_natCast q, (Finset.mem_filter.1 hxf).2]
      exact (Finset.mem_filter.1 hp).2.1.not_isSquare ⟨q, by rw [← hgn, sq]⟩
    have hsub : U1 ∪ U3 ⊆ A := Finset.union_subset hU1_sub hU3_sub
    have h1 : ∏ q ∈ A, (1 - 1 / ((gnorm q : ℝ) - 1)) ≤ ∏ q ∈ U1 ∪ U3, (1 - 1 / ((gnorm q : ℝ) - 1)) := by
      rw [← Finset.prod_sdiff hsub]
      have hsd : ∏ q ∈ A \ (U1 ∪ U3), (1 - 1 / ((gnorm q : ℝ) - 1)) ≤ 1 :=
        prod_le_one_nn _ _ (fun q hq => (hA_in q (Finset.mem_sdiff.1 hq).1).1)
          (fun q hq => (hA_in q (Finset.mem_sdiff.1 hq).1).2)
      have hnn : 0 ≤ ∏ q ∈ U1 ∪ U3, (1 - 1 / ((gnorm q : ℝ) - 1)) :=
        Finset.prod_nonneg fun q hq => (hA_in q (hsub hq)).1
      nlinarith
    rw [Finset.prod_union hdisj, Finset.prod_biUnion (fun a ha b hb hne => hfib1_disj a ha b hb hne)] at h1
    have hinj3 : Set.InjOn (fun q : ℕ => (q : GaussianInt)) (P3 : Set ℕ) :=
      fun a _ b _ h => by have := congrArg Zsqrtd.re h; simpa using this
    rw [Finset.prod_image hinj3] at h1
    refine h1.trans ?_
    unfold sieveV0
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun q hq => (hA_in (q : GaussianInt) (hU3_sub (Finset.mem_image_of_mem _ hq))).1)
      (Finset.prod_nonneg fun p hp => by
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          have := (Finset.mem_filter.1 hp).2; exact_mod_cast (by have := this.1.two_le; omega : 5 ≤ p)
        have : 1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by
          field_simp [(show (p : ℝ) ≠ 0 by linarith)]; ring
        rw [this]; positivity)
    · refine prod_le_prod_nn P1 _ _ (fun p hp => Finset.prod_nonneg fun q hq => (hA_in q (Finset.mem_filter.1 hq).1).1) fun p hp => ?_
      have hconst : ∀ q ∈ fib1 p, 1 - 1 / ((gnorm q : ℝ) - 1) = 1 - 1 / ((p : ℝ) - 1) :=
        fun q hq => by rw [(Finset.mem_filter.1 hq).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfib1_card p hp]
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.1 hp).2; exact_mod_cast (by have := this.1.two_le; omega : 5 ≤ p)
      have h1' : (1 - 1 / ((p : ℝ) - 1)) ^ 2 = ((p : ℝ) - 2) ^ 2 / ((p : ℝ) - 1) ^ 2 := by
        field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
      have h2' : 1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by
        field_simp [(show (p : ℝ) ≠ 0 by linarith)]; ring
      rw [h1', h2', div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
      nlinarith
    · refine prod_le_prod_nn P3 _ _ (fun q hq => (hA_in (q : GaussianInt) (hU3_sub (Finset.mem_image_of_mem _ hq))).1) fun q hq => ?_
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
        have := (Finset.mem_filter.1 hq).2; exact_mod_cast (by have := this.1.two_le; omega : 3 ≤ q)
      rw [gnorm_natCast, Nat.cast_pow]
      have : 1 / (q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) ^ 2 - 1) := one_div_le_one_div_of_le (by nlinarith) (by linarith)
      linarith
  have hV0_le1 : sieveV0 z_sieve ≤ 1 := by
    unfold sieveV0
    have h1 : ∏ p ∈ P1, (1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)) ≤ 1 :=
      prod_le_one_nn _ _ (fun p hp => by
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          have := (Finset.mem_filter.1 hp).2; exact_mod_cast (by have := this.1.two_le; omega : 5 ≤ p)
        have : 1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by field_simp [(show (p : ℝ) ≠ 0 by linarith)]; ring
        rw [this]; positivity) (fun p hp => by
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          have := (Finset.mem_filter.1 hp).2; exact_mod_cast (by have := this.1.two_le; omega : 5 ≤ p)
        have : 1 - (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by field_simp [(show (p : ℝ) ≠ 0 by linarith)]; ring
        rw [this, div_le_one (pow_pos (by linarith) 2)]; nlinarith)
    have h3 : ∏ q ∈ P3, (1 - 1 / (q : ℝ) ^ 2) ≤ 1 :=
      prod_le_one_nn _ _ (fun q hq => by
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
          have := (Finset.mem_filter.1 hq).2; exact_mod_cast (by have := this.1.two_le; omega : 3 ≤ q)
        have : 1 / (q : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (pow_pos (by linarith) 2)]; nlinarith
        linarith) (fun q _ => by
          have : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
          linarith)
    exact mul_le_one₀ h1 (Finset.prod_nonneg fun q hq => by
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
        have := (Finset.mem_filter.1 hq).2; exact_mod_cast (by have := this.1.two_le; omega : 3 ≤ q)
      have : 1 / (q : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (pow_pos (by linarith) 2)]; nlinarith
      linarith) h3
  have hV1_le1 : sieveV1 z_sieve ≤ 1 := by
    unfold sieveV1
    exact prod_le_one_nn _ _ (fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.1 hp).2; exact_mod_cast (by have := this.1.two_le; omega : 5 ≤ p)
      have : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith) (fun p _ => by
        have : 0 ≤ 2 / (p : ℝ) := by positivity
        linarith)
  exact ⟨hlow_z.trans hV0_ge, hlow_z.trans hV1_ge, hV0_le1, hV1_le1⟩

/-- Helper: every `d ∈ subProds 1 (sieveListII z_sieve)` is squarefree with prime factors in `sievePrimesII z_sieve`
and `gnorm d = ∏ π ∈ gPrimeFactors d, gnorm π`, and `d ↦ gnorm d` is injective on `subProds 1 (sieveListII z_sieve)`. -/
lemma subProds_sieveListII_spec {z_sieve : ℕ} {d : GaussianInt}
    (hd : d ∈ subProds 1 (sieveListII z_sieve)) :
    IsPrimary d ∧ gPrimeFactors d ⊆ sievePrimesII z_sieve ∧
      (∀ π ∈ gPrimeFactors d, gVal d π = 1) ∧
      gnorm d = ∏ π ∈ gPrimeFactors d, gnorm π := by
  have hLp : ∀ p ∈ sieveListII z_sieve, IsPrimaryPrime p := fun p hp =>
    (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).1
  have hmem := mem_subProds_iff 1 isPrimary_one (sieveListII z_sieve) hLp d hd
  have hpf_sub : gPrimeFactors d ⊆ sievePrimesII z_sieve := by
    intro p hp; have h1 := hmem.2.2 hp
    unfold sieveListII at h1
    rwa [gPrimeFactors_one, Finset.empty_union, List.mem_toFinset, sortPrimaryPrimes_mem] at h1
  have hsf : ∀ p ∈ gPrimeFactors d, gVal d p = 1 := by
    have hgen : ∀ (L : List GaussianInt) (d0 : GaussianInt), IsPrimary d0 →
        (∀ p ∈ L, IsPrimaryPrime p) → L.Nodup → (∀ p ∈ L, p ∉ gPrimeFactors d0) →
        (∀ p ∈ gPrimeFactors d0, gVal d0 p = 1) →
        ∀ x ∈ subProds d0 L, ∀ p ∈ gPrimeFactors x, gVal x p = 1 := by
      intro L; induction L with
      | nil => intro d0 _ _ _ _ h x hx; simp only [subProds, Finset.mem_singleton] at hx; subst hx; exact h
      | cons q L ih =>
        intro d0 hd0 hL hnd hdisj h x hx
        simp only [subProds, Finset.mem_union] at hx
        have hq := hL q (by simp)
        have hL' : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => hL p (by simp [hp])
        have hnd' := (List.nodup_cons.1 hnd).2
        have hq_not_L := (List.nodup_cons.1 hnd).1
        have hdisj' : ∀ p ∈ L, p ∉ gPrimeFactors d0 := fun p hp => hdisj p (by simp [hp])
        rcases hx with h1 | h2
        · exact ih d0 hd0 hL' hnd' hdisj' h x h1
        · have hd0q := isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) hq.2.ne_zero)
          have hpf_d0q : gPrimeFactors (primary (d0 * q)) = insert q (gPrimeFactors d0) := by
            rw [gPrimeFactors_primary, gPrimeFactors_mul (isPrimary_ne_zero hd0) hq.2.ne_zero,
              gPrimeFactors_prime hq, Finset.union_singleton]
          have hdisj_q : ∀ p ∈ L, p ∉ gPrimeFactors (primary (d0 * q)) := fun p hp hm => by
            rw [hpf_d0q, Finset.mem_insert] at hm
            rcases hm with rfl | hm0
            · exact hq_not_L hp
            · exact hdisj' p hp hm0
          have hsf_q : ∀ p ∈ gPrimeFactors (primary (d0 * q)), gVal (primary (d0 * q)) p = 1 := fun p hp => by
            rw [hpf_d0q, Finset.mem_insert] at hp
            have hmul_ne : d0 * q ≠ 0 := mul_ne_zero (isPrimary_ne_zero hd0) hq.2.ne_zero
            rcases hp with rfl | hp0
            · rw [gVal_primary hmul_ne hq.2, gVal_mul (isPrimary_ne_zero hd0) hq.2.ne_zero hq.2,
                gVal_eq_zero_of_not_mem (isPrimary_ne_zero hd0) hq (hdisj p (by simp)),
                gVal_self_of_prime hq.2, zero_add]
            · have hp_pp := (mem_gPrimeFactors.1 hp0).2.1
              have hp_not_q : p ∉ gPrimeFactors q := by
                rw [gPrimeFactors_prime hq, Finset.mem_singleton]
                exact fun heq => hdisj q (by simp) (heq ▸ hp0)
              rw [gVal_primary hmul_ne hp_pp.2, gVal_mul (isPrimary_ne_zero hd0) hq.2.ne_zero hp_pp.2,
                h p hp0, gVal_eq_zero_of_not_mem hq.2.ne_zero hp_pp hp_not_q, add_zero]
          exact ih (primary (d0 * q)) hd0q hL' hnd' hdisj_q hsf_q x h2
    exact hgen (sieveListII z_sieve) 1 isPrimary_one hLp
      ((sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _))
      (fun _ _ h => by simp [gPrimeFactors_one] at h)
      (fun _ h => by simp [gPrimeFactors_one] at h) d hd
  have hgn : gnorm d = ∏ π ∈ gPrimeFactors d, gnorm π := by
    rw [gnorm_eq_prod_gPrimeFactors (isPrimary_ne_zero hmem.1)]
    exact Finset.prod_congr rfl fun π hπ => by rw [hsf π hπ, pow_one]
  exact ⟨hmem.1, hpf_sub, hsf, hgn⟩

lemma subProds_sieveListII_inj_gnorm (z_sieve : ℕ) :
    Set.InjOn gnorm (subProds 1 (sieveListII z_sieve) : Set GaussianInt) := by
  intro d1 hd1 d2 hd2 hgn_eq
  have hs1 := subProds_sieveListII_spec hd1
  have hs2 := subProds_sieveListII_spec hd2
  have hpf_eq : gPrimeFactors d1 = gPrimeFactors d2 := by
    ext π; constructor <;> intro hπ
    · have hπP := hs1.2.1 hπ
      have hdv : gnorm π ∣ ∏ q ∈ gPrimeFactors d2, gnorm q := by
        rw [← hs2.2.2.2, ← hgn_eq, hs1.2.2.2]; exact Finset.dvd_prod_of_mem gnorm hπ
      have hpr_p : ∃ p, Nat.Prime p ∧ p ∣ gnorm π := by
        rcases (mem_sievePrimesII_spec hπP).2.2.2.2 with ⟨hp, _, _⟩ | ⟨q, hq, _, _, _, hgn⟩
        · exact ⟨gnorm π, hp, dvd_rfl⟩
        · exact ⟨q, hq, hgn ▸ dvd_pow_self q (by norm_num)⟩
      rcases hpr_p with ⟨p, hp, hpdv⟩
      have hp_prod : p ∣ ∏ q ∈ gPrimeFactors d2, gnorm q := hpdv.trans hdv
      have hex : ∃ q ∈ gPrimeFactors d2, p ∣ gnorm q := by
        have hind : ∀ s : Finset GaussianInt, p ∣ ∏ q ∈ s, gnorm q → ∃ q ∈ s, p ∣ gnorm q := by
          intro s; induction s using Finset.induction_on with
          | empty => intro h; simp at h; exact absurd h hp.ne_one
          | @insert a t ha ih =>
            intro h; rw [Finset.prod_insert ha] at h
            rcases hp.dvd_mul.1 h with h1 | h2
            · exact ⟨a, Finset.mem_insert_self a t, h1⟩
            · rcases ih h2 with ⟨q, hqt, hqp⟩; exact ⟨q, Finset.mem_insert_of_mem hqt, hqp⟩
        exact hind _ hp_prod
      rcases hex with ⟨q, hq2, hpq⟩
      by_cases heq : π = q
      · exact heq ▸ hq2
      · exfalso
        have hcop := sievePrimesII_coprime_gnorm hπP (hs2.2.1 hq2) heq
        exact hp.not_dvd_one (Nat.dvd_gcd hpdv hpq |>.trans (by rw [hcop.gcd_eq_one]))
    · have hπP := hs2.2.1 hπ
      have hdv : gnorm π ∣ ∏ q ∈ gPrimeFactors d1, gnorm q := by
        rw [← hs1.2.2.2, hgn_eq, hs2.2.2.2]; exact Finset.dvd_prod_of_mem gnorm hπ
      have hpr_p : ∃ p, Nat.Prime p ∧ p ∣ gnorm π := by
        rcases (mem_sievePrimesII_spec hπP).2.2.2.2 with ⟨hp, _, _⟩ | ⟨q, hq, _, _, _, hgn⟩
        · exact ⟨gnorm π, hp, dvd_rfl⟩
        · exact ⟨q, hq, hgn ▸ dvd_pow_self q (by norm_num)⟩
      rcases hpr_p with ⟨p, hp, hpdv⟩
      have hp_prod : p ∣ ∏ q ∈ gPrimeFactors d1, gnorm q := hpdv.trans hdv
      have hex : ∃ q ∈ gPrimeFactors d1, p ∣ gnorm q := by
        have hind : ∀ s : Finset GaussianInt, p ∣ ∏ q ∈ s, gnorm q → ∃ q ∈ s, p ∣ gnorm q := by
          intro s; induction s using Finset.induction_on with
          | empty => intro h; simp at h; exact absurd h hp.ne_one
          | @insert a t ha ih =>
            intro h; rw [Finset.prod_insert ha] at h
            rcases hp.dvd_mul.1 h with h1 | h2
            · exact ⟨a, Finset.mem_insert_self a t, h1⟩
            · rcases ih h2 with ⟨q, hqt, hqp⟩; exact ⟨q, Finset.mem_insert_of_mem hqt, hqp⟩
        exact hind _ hp_prod
      rcases hex with ⟨q, hq1, hpq⟩
      by_cases heq : π = q
      · exact heq ▸ hq1
      · exfalso
        have hcop := sievePrimesII_coprime_gnorm hπP (hs1.2.1 hq1) heq
        exact hp.not_dvd_one (Nat.dvd_gcd hpdv hpq |>.trans (by rw [hcop.gcd_eq_one]))
  have h1 := associated_prod_gPrimeFactors d1 (isPrimary_ne_zero hs1.1)
  have h2 := associated_prod_gPrimeFactors d2 (isPrimary_ne_zero hs2.1)
  have hp1 : ∏ π ∈ gPrimeFactors d1, π ^ gVal d1 π = ∏ π ∈ gPrimeFactors d1, π :=
    Finset.prod_congr rfl fun π hπ => by rw [hs1.2.2.1 π hπ, pow_one]
  have hp2 : ∏ π ∈ gPrimeFactors d2, π ^ gVal d2 π = ∏ π ∈ gPrimeFactors d2, π :=
    Finset.prod_congr rfl fun π hπ => by rw [hs2.2.2.1 π hπ, pow_one]
  rw [hp1] at h1; rw [hp2, ← hpf_eq] at h2
  exact primary_unique hs1.1 hs2.1 (h1.trans h2.symm)

lemma card_subProds_lt_le (z_sieve : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    (((subProds 1 (sieveListII z_sieve)).filter (fun d => (gnorm d : ℝ) < R)).card : ℝ) ≤ R := by
  set S := (subProds 1 (sieveListII z_sieve)).filter (fun d => (gnorm d : ℝ) < R)
  have hinj : Set.InjOn gnorm (S : Set GaussianInt) :=
    (subProds_sieveListII_inj_gnorm z_sieve).mono (Finset.filter_subset _ _)
  have hsub : S.image gnorm ⊆ Finset.Icc 1 ⌊R⌋₊ := by
    intro n hn
    rcases Finset.mem_image.1 hn with ⟨d, hd, rfl⟩
    rcases Finset.mem_filter.1 hd with ⟨hdS, hlt⟩
    have hd_pos : 1 ≤ gnorm d := (gnorm_pos_iff d).2 (isPrimary_ne_zero (subProds_sieveListII_spec hdS).1)
    exact Finset.mem_Icc.2 ⟨hd_pos, Nat.le_floor hlt.le⟩
  have hcard : S.card ≤ ⌊R⌋₊ := by
    calc S.card = (S.image gnorm).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 ⌊R⌋₊).card := Finset.card_le_card hsub
      _ = ⌊R⌋₊ := by rw [Nat.card_Icc]; omega
  exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ (⌊R⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))

/-- Inclusion-exclusion congruence count on `oddEvenBall M` for `d ∈ subProds 1 (sieveListII z_sieve)`:
`|#{w ∈ oddEvenBall M : gnorm d ∣ gnorm w} - (π M / 4) * multOfLocal omega0Local d| ≤ 3^{ω(d)} * (10 √M + 29)`. -/
lemma oddEvenBall_dvd_gnorm_card_err (M z_sieve : ℕ) {d : GaussianInt}
    (hd : d ∈ subProds 1 (sieveListII z_sieve)) :
    |(((oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w)).card : ℝ) -
      (Real.pi * (M : ℝ) / 4) * multOfLocal omega0Local d| ≤
      (3 : ℝ) ^ (gPrimeFactors d).card * (10 * Real.sqrt (M : ℝ) + 29) := by
  have hs := subProds_sieveListII_spec hd
  set T1 := (gPrimeFactors d).filter (fun π => Nat.Prime (gnorm π))
  set T3 := (gPrimeFactors d).filter (fun π => ¬ Nat.Prime (gnorm π))
  have hT_part : gPrimeFactors d = T1 ∪ T3 := by ext π; simp only [T1, T3, Finset.mem_union, Finset.mem_filter]; tauto
  have hT_disj : Disjoint T1 T3 := Finset.disjoint_left.2 fun π h1 h3 =>
    (Finset.mem_filter.1 h3).2 (Finset.mem_filter.1 h1).2
  set d3 : GaussianInt := ∏ q ∈ T3, q
  have hd3_ne : d3 ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq =>
    (mem_sievePrimesII_spec (hs.2.1 (Finset.mem_filter.1 hq).1)).1.2.ne_zero
  have hd3_gn : gnorm d3 = ∏ q ∈ T3, gnorm q := gnorm_prod T3 id
  have hd3_cop2 : IsCoprime (2 : GaussianInt) d3 := IsCoprime.prod_right fun q hq => by
    have hsp := mem_sievePrimesII_spec (hs.2.1 (Finset.mem_filter.1 hq).1)
    have h2n : Nat.Coprime 2 (gnorm q) := Nat.coprime_two_left.2 (Nat.odd_iff.2 hsp.2.2.2.1)
    exact (isCoprime_oddEven_natCast (by norm_num : 1 ≤ 2) h2n.symm).symm
  have hd3_iff : ∀ w : GaussianInt, d3 ∣ w ↔ (∏ q ∈ T3, gnorm q) ∣ gnorm w := by
    intro w
    have hind : ∀ s : Finset GaussianInt, s ⊆ T3 →
        ((∏ q ∈ s, q) ∣ w ↔ (∏ q ∈ s, gnorm q) ∣ gnorm w) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hsub
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_mem := Finset.mem_filter.1 (hsub (Finset.mem_insert_self a t))
        have ha_sp := mem_sievePrimesII_spec (hs.2.1 ha_mem.1)
        rcases ha_sp.2.2.2.2 with ⟨hpr, _, _⟩ | ⟨q, hq, hq3, _, hqeq, hqgn⟩
        · exact absurd hpr ha_mem.2
        · have ha_iff : a ∣ w ↔ gnorm a ∣ gnorm w := by
            rw [hqeq, gnorm_natCast]; constructor
            · rintro ⟨r, rfl⟩; rw [gnorm_mul, gnorm_natCast]; exact dvd_mul_right _ _
            · intro hq2
              have ⟨hre, him⟩ := inert_prime_dvd_re_im hq hq3 (dvd_trans (dvd_pow_self q (by norm_num)) hq2)
              rcases hre with ⟨x, hx⟩; rcases him with ⟨y, hy⟩
              exact ⟨⟨x, y⟩, by ext <;> simp [gmul_re, gmul_im, hx, hy]⟩
          have hcop_g : IsCoprime a (∏ r ∈ t, r) := IsCoprime.prod_right fun r hr => by
            have hr_sp := mem_sievePrimesII_spec (hs.2.1 (Finset.mem_filter.1 (hsub (Finset.mem_insert_of_mem hr))).1)
            rw [← gCoprime_iff_isCoprime ha_sp.1.2.ne_zero hr_sp.1.2.ne_zero]
            refine ⟨ha_sp.1.2.ne_zero, hr_sp.1.2.ne_zero, ?_⟩
            rw [gPrimeFactors_prime ha_sp.1, gPrimeFactors_prime hr_sp.1, Finset.disjoint_singleton]
            exact fun h => ha (h ▸ hr)
          have hcop_n : Nat.Coprime (gnorm a) (∏ r ∈ t, gnorm r) := Nat.Coprime.prod_right fun r hr =>
            sievePrimesII_coprime_gnorm (hs.2.1 ha_mem.1)
              (hs.2.1 (Finset.mem_filter.1 (hsub (Finset.mem_insert_of_mem hr))).1) (fun h => ha (h ▸ hr))
          constructor
          · intro h
            exact hcop_n.mul_dvd_of_dvd_of_dvd (ha_iff.1 (dvd_trans (dvd_mul_right _ _) h))
              ((ih (fun r hr => hsub (Finset.mem_insert_of_mem hr))).1 (dvd_trans (dvd_mul_left _ _) h))
          · intro h
            exact hcop_g.mul_dvd (ha_iff.2 (dvd_trans (dvd_mul_right _ _) h))
              ((ih (fun r hr => hsub (Finset.mem_insert_of_mem hr))).2 (dvd_trans (dvd_mul_left _ _) h))
    exact hind T3 Subset.rfl
  -- General induction on S ⊆ T1 with any base odd Gaussian modulus g0 coprime to all π, star π (π ∈ S)!
  have hind_T1 : ∀ (S : Finset GaussianInt), S ⊆ T1 →
      ∀ (g0 : GaussianInt), g0 ≠ 0 → IsCoprime (2 : GaussianInt) g0 →
        (∀ π ∈ S, Nat.Coprime (gnorm g0) (gnorm π)) →
        |(((oddEvenBall M).filter (fun w => g0 ∣ w ∧ (∏ π ∈ S, gnorm π) ∣ gnorm w)).card : ℝ) -
          (Real.pi * (M : ℝ) / 4) / (gnorm g0 : ℝ) *
            ∏ π ∈ S, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2)| ≤
          (3 : ℝ) ^ S.card * (10 * Real.sqrt (M : ℝ) + 29) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _ g0 hg0 hcop2 _
      simp only [Finset.prod_empty, one_dvd, and_true, mul_one, Finset.card_empty, pow_zero, one_mul]
      have h1 := oddEvenBall_congruence_card M hg0 hcop2
      have hgn1 : (1 : ℝ) ≤ (gnorm g0 : ℝ) := by exact_mod_cast (gnorm_pos_iff g0).2 hg0
      have hsq : Real.sqrt ((M : ℝ) / (gnorm g0 : ℝ)) ≤ Real.sqrt (M : ℝ) :=
        Real.sqrt_le_sqrt (div_le_self (by positivity) hgn1)
      linarith
    | @insert a t ha ih =>
      intro hsub g0 hg0 hcop2 hcop_g0
      have ha_mem := Finset.mem_filter.1 (hsub (Finset.mem_insert_self a t))
      have ha_sp := mem_sievePrimesII_spec (hs.2.1 ha_mem.1)
      have ha_pr_n : Nat.Prime (gnorm a) := ha_mem.2
      have ha_pr : Prime a := ha_sp.1.2
      have hsa_pr : Prime (star a) := prime_of_natPrime_gnorm (by rw [gnorm_star]; exact ha_pr_n)
      have ha_cop_sa : IsCoprime a (star a) := by
        by_contra hnc
        have hdvd : a ∣ star a := by
          have h1 := ha_pr.irreducible.coprime_iff_not_dvd.not.1 hnc; push_neg at h1; exact h1
        have hass : Associated a (star a) := by
          obtain ⟨u, hu⟩ := hdvd
          have hgnu : gnorm u = 1 := by
            have := congrArg gnorm hu; rw [gnorm_star, gnorm_mul] at this; nlinarith [ha_pr_n.pos]
          rcases (isUnit_iff_gnorm_eq_one u).2 hgnu with ⟨v, rfl⟩; exact ⟨v, hu.symm⟩
        have h4 : gnorm a % 4 = 1 := ha_sp.2.2.2.2.elim (fun h => h.2.1) (fun ⟨q, _, _, _, _, hgn⟩ =>
          absurd ⟨q, by rw [hgn, sq]⟩ ha_pr_n.not_isSquare)
        rcases hass with ⟨u, hu⟩
        have hu_mem := (mem_gUnits_iff _).2 u.isUnit
        simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hu_mem
        have hre : 0 < a.re := ha_sp.1.1.1; have him : 0 ≤ a.im := ha_sp.1.1.2
        have hgnZ : a.re ^ 2 + a.im ^ 2 = (gnorm a : ℤ) := (gnorm_eq_int a).symm
        rcases hu_mem with h | h | h | h
        · rw [h, mul_one] at hu; have : a.im = -a.im := by simpa using congrArg Zsqrtd.im hu
          have : a.im = 0 := by omega
          rw [this, zero_pow (by norm_num), add_zero] at hgnZ
          have hsqn : a.re.natAbs ^ 2 = gnorm a := by
            have : (a.re.natAbs : ℤ) ^ 2 = (gnorm a : ℤ) := by rw [Int.natAbs_sq, hgnZ]
            exact_mod_cast this
          exact ha_pr_n.not_isSquare ⟨a.re.natAbs, by rw [← hsqn, sq]⟩
        · rw [h, mul_neg, mul_one] at hu
          have : -a.re = a.re := by simpa using congrArg Zsqrtd.re hu
          omega
        · rw [h] at hu; have : -a.im = a.re := by have := congrArg Zsqrtd.re hu; simp [gi] at this; linarith
          omega
        · rw [h] at hu; have : a.im = a.re := by have := congrArg Zsqrtd.re hu; simp [gi] at this; linarith
          rw [this] at hgnZ; omega
      have hcop_g0_a : IsCoprime g0 a := by
        have h1 := gCoprime_natCast_of_coprime ((gnorm_pos_iff g0).2 hg0) ha_pr_n.one_lt.le (hcop_g0 a (Finset.mem_insert_self a t))
        have h2 := (gCoprime_iff_isCoprime (by exact_mod_cast ((gnorm_pos_iff g0).2 hg0).ne') (by exact_mod_cast ha_pr_n.ne_zero)).1 h1
        rw [← mul_star_eq_gnorm g0, ← mul_star_eq_gnorm a] at h2
        exact h2.of_mul_left_left.of_mul_right_left
      have hcop_g0_sa : IsCoprime g0 (star a) := by
        have h1 := gCoprime_natCast_of_coprime ((gnorm_pos_iff g0).2 hg0) ha_pr_n.one_lt.le (hcop_g0 a (Finset.mem_insert_self a t))
        have h2 := (gCoprime_iff_isCoprime (by exact_mod_cast ((gnorm_pos_iff g0).2 hg0).ne') (by exact_mod_cast ha_pr_n.ne_zero)).1 h1
        rw [← mul_star_eq_gnorm g0, ← mul_star_eq_gnorm a] at h2
        exact h2.of_mul_left_left.of_mul_right_right
      have hcop_a_t : Nat.Coprime (gnorm a) (∏ π ∈ t, gnorm π) := Nat.Coprime.prod_right fun π hπ =>
        sievePrimesII_coprime_gnorm (hs.2.1 ha_mem.1) (hs.2.1 (Finset.mem_filter.1 (hsub (Finset.mem_insert_of_mem hπ))).1)
          (fun h => ha (h ▸ hπ))
      -- Inclusion-exclusion cardinality identity on oddEvenBall M!
      set Base := (oddEvenBall M).filter (fun w => g0 ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)
      have hcard_ie : (((oddEvenBall M).filter (fun w => g0 ∣ w ∧ (∏ π ∈ insert a t, gnorm π) ∣ gnorm w)).card : ℝ) =
          (((oddEvenBall M).filter (fun w => (g0 * a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) +
          (((oddEvenBall M).filter (fun w => (g0 * star a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) -
          (((oddEvenBall M).filter (fun w => (g0 * (a * star a)) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) := by
        have hEqU : (oddEvenBall M).filter (fun w => g0 ∣ w ∧ (∏ π ∈ insert a t, gnorm π) ∣ gnorm w) =
            (oddEvenBall M).filter (fun w => (g0 * a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w) ∪
            (oddEvenBall M).filter (fun w => (g0 * star a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.prod_insert ha]
          constructor
          · rintro ⟨hwB, hg0w, hmul⟩
            have ha_gn : gnorm a ∣ gnorm w := dvd_trans (dvd_mul_right _ _) hmul
            have ht_gn : (∏ π ∈ t, gnorm π) ∣ gnorm w := dvd_trans (dvd_mul_left _ _) hmul
            have ha_w_or : a ∣ w ∨ star a ∣ w := by
              have h1 : a ∣ w * star w := by
                rw [mul_star_eq_gnorm]
                have ha_gn_g : ((gnorm a : ℕ) : GaussianInt) ∣ ((gnorm w : ℕ) : GaussianInt) := by
                  rcases ha_gn with ⟨k, hk⟩; exact ⟨(k : GaussianInt), by exact_mod_cast hk⟩
                exact dvd_trans ⟨star a, (mul_star_eq_gnorm a).symm⟩ ha_gn_g
              rcases ha_pr.dvd_or_dvd h1 with h | h
              · exact Or.inl h
              · rcases h with ⟨q, hq⟩; refine Or.inr ⟨star q, ?_⟩
                have := congrArg star hq; rwa [star_star, star_mul, mul_comm] at this
            rcases ha_w_or with haw | hsaw
            · exact Or.inl ⟨hwB, hcop_g0_a.mul_dvd hg0w haw, ht_gn⟩
            · exact Or.inr ⟨hwB, hcop_g0_sa.mul_dvd hg0w hsaw, ht_gn⟩
          · rintro (⟨hwB, hga, ht⟩ | ⟨hwB, hgsa, ht⟩)
            · refine ⟨hwB, dvd_trans (dvd_mul_right _ _) hga, hcop_a_t.mul_dvd_of_dvd_of_dvd ?_ ht⟩
              exact gnorm_dvd_of_dvd (dvd_trans (dvd_mul_left _ _) hga)
            · refine ⟨hwB, dvd_trans (dvd_mul_right _ _) hgsa, hcop_a_t.mul_dvd_of_dvd_of_dvd ?_ ht⟩
              have := gnorm_dvd_of_dvd (dvd_trans (dvd_mul_left _ _) hgsa); rwa [gnorm_star] at this
        have hEqI : ((oddEvenBall M).filter (fun w => (g0 * a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)) ∩
            ((oddEvenBall M).filter (fun w => (g0 * star a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)) =
            (oddEvenBall M).filter (fun w => (g0 * (a * star a)) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w) := by
          ext w; simp only [Finset.mem_inter, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hwB, h1, ht⟩, ⟨_, h2, _⟩⟩
            have hg0w := dvd_trans (dvd_mul_right _ _) h1
            have haw := dvd_trans (dvd_mul_left _ _) h1
            have hsaw := dvd_trans (dvd_mul_left _ _) h2
            exact ⟨hwB, (hcop_g0_a.mul_right hcop_g0_sa).mul_dvd hg0w (ha_cop_sa.mul_dvd haw hsaw), ht⟩
          · rintro ⟨hwB, h3, ht⟩
            exact ⟨⟨hwB, dvd_trans ⟨star a, by ring⟩ h3, ht⟩, ⟨hwB, dvd_trans ⟨a, by ring⟩ h3, ht⟩⟩
        have hnat := Finset.card_union_add_card_inter
          ((oddEvenBall M).filter (fun w => (g0 * a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w))
          ((oddEvenBall M).filter (fun w => (g0 * star a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w))
        rw [← hEqU, hEqI] at hnat
        have hR : (((oddEvenBall M).filter (fun w => g0 ∣ w ∧ (∏ π ∈ insert a t, gnorm π) ∣ gnorm w)).card : ℝ) +
            (((oddEvenBall M).filter (fun w => (g0 * (a * star a)) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) =
            (((oddEvenBall M).filter (fun w => (g0 * a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) +
            (((oddEvenBall M).filter (fun w => (g0 * star a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hcop2_a : IsCoprime (2 : GaussianInt) a :=
        (isCoprime_oddEven_natCast (by norm_num : 1 ≤ 2) (Nat.coprime_two_left.2 (Nat.odd_iff.2 ha_sp.2.2.2.1)).symm).symm
      have hcop2_sa : IsCoprime (2 : GaussianInt) (star a) :=
        (isCoprime_oddEven_natCast (by norm_num : 1 ≤ 2) (by rw [gnorm_star]; exact (Nat.coprime_two_left.2 (Nat.odd_iff.2 ha_sp.2.2.2.1)).symm)).symm
      have ht_sub : t ⊆ T1 := fun π hπ => hsub (Finset.mem_insert_of_mem hπ)
      have hih1 := ih ht_sub (g0 * a) (mul_ne_zero hg0 ha_pr.ne_zero) (hcop2.mul_right hcop2_a) fun π hπ => by
        rw [gnorm_mul]; exact (hcop_g0 π (Finset.mem_insert_of_mem hπ)).mul_left
          (sievePrimesII_coprime_gnorm (hs.2.1 ha_mem.1) (hs.2.1 (Finset.mem_filter.1 (ht_sub hπ)).1) (fun h => ha (h ▸ hπ)))
      have hih2 := ih ht_sub (g0 * star a) (mul_ne_zero hg0 hsa_pr.ne_zero) (hcop2.mul_right hcop2_sa) fun π hπ => by
        rw [gnorm_mul, gnorm_star]; exact (hcop_g0 π (Finset.mem_insert_of_mem hπ)).mul_left
          (sievePrimesII_coprime_gnorm (hs.2.1 ha_mem.1) (hs.2.1 (Finset.mem_filter.1 (ht_sub hπ)).1) (fun h => ha (h ▸ hπ)))
      have hih3 := ih ht_sub (g0 * (a * star a)) (mul_ne_zero hg0 (mul_ne_zero ha_pr.ne_zero hsa_pr.ne_zero))
        (hcop2.mul_right (hcop2_a.mul_right hcop2_sa)) fun π hπ => by
        rw [gnorm_mul, gnorm_mul, gnorm_star]
        have h1 := sievePrimesII_coprime_gnorm (hs.2.1 ha_mem.1) (hs.2.1 (Finset.mem_filter.1 (ht_sub hπ)).1) (fun h => ha (h ▸ hπ))
        exact (hcop_g0 π (Finset.mem_insert_of_mem hπ)).mul_left (h1.mul_left h1)
      have hmain : (Real.pi * (M : ℝ) / 4) / (gnorm (g0 * a) : ℝ) *
            (∏ π ∈ t, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2)) +
          (Real.pi * (M : ℝ) / 4) / (gnorm (g0 * star a) : ℝ) *
            (∏ π ∈ t, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2)) -
          (Real.pi * (M : ℝ) / 4) / (gnorm (g0 * (a * star a)) : ℝ) *
            (∏ π ∈ t, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2)) =
          (Real.pi * (M : ℝ) / 4) / (gnorm g0 : ℝ) *
            ∏ π ∈ insert a t, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2) := by
        rw [Finset.prod_insert ha, gnorm_mul, gnorm_mul, gnorm_mul, gnorm_mul, gnorm_star]
        push_cast; ring
      rw [hcard_ie, ← hmain, Finset.card_insert_of_notMem ha, pow_succ]
      set e1 := (((oddEvenBall M).filter (fun w => (g0 * a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) -
        (Real.pi * (M : ℝ) / 4) / (gnorm (g0 * a) : ℝ) * ∏ π ∈ t, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2)
      set e2 := (((oddEvenBall M).filter (fun w => (g0 * star a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) -
        (Real.pi * (M : ℝ) / 4) / (gnorm (g0 * star a) : ℝ) * ∏ π ∈ t, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2)
      set e3 := (((oddEvenBall M).filter (fun w => (g0 * (a * star a)) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) -
        (Real.pi * (M : ℝ) / 4) / (gnorm (g0 * (a * star a)) : ℝ) * ∏ π ∈ t, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2)
      have hsub_eq : (((oddEvenBall M).filter (fun w => (g0 * a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) +
          (((oddEvenBall M).filter (fun w => (g0 * star a) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) -
          (((oddEvenBall M).filter (fun w => (g0 * (a * star a)) ∣ w ∧ (∏ π ∈ t, gnorm π) ∣ gnorm w)).card : ℝ) -
          ((Real.pi * (M : ℝ) / 4) / (gnorm (g0 * a) : ℝ) * (∏ π ∈ t, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2)) +
           (Real.pi * (M : ℝ) / 4) / (gnorm (g0 * star a) : ℝ) * (∏ π ∈ t, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2)) -
           (Real.pi * (M : ℝ) / 4) / (gnorm (g0 * (a * star a)) : ℝ) * (∏ π ∈ t, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2))) =
          e1 + e2 - e3 := by dsimp only [e1, e2, e3]; ring
      rw [hsub_eq]
      have htri : |e1 + e2 - e3| ≤ |e1| + |e2| + |e3| := by
        linarith only [abs_sub (e1 + e2) e3, abs_add_le e1 e2]
      linarith only [htri, hih1, hih2, hih3]
  -- Specialize hind_T1 to S = T1 and g0 = d3!
  have hres := hind_T1 T1 Subset.rfl d3 hd3_ne hd3_cop2 fun π hπ => by
    rw [hd3_gn]; exact Nat.Coprime.prod_left fun q hq =>
      sievePrimesII_coprime_gnorm (hs.2.1 (Finset.mem_filter.1 hq).1) (hs.2.1 (Finset.mem_filter.1 hπ).1)
        (fun h => (Finset.mem_filter.1 hq).2 (h ▸ (Finset.mem_filter.1 hπ).2))
  have hfilt_eq : (oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w) =
      (oddEvenBall M).filter (fun w => d3 ∣ w ∧ (∏ π ∈ T1, gnorm π) ∣ gnorm w) := by
    ext w; simp only [Finset.mem_filter, hs.2.2.2, hT_part, Finset.prod_union hT_disj, hd3_iff]
    have hcop13 : Nat.Coprime (∏ π ∈ T1, gnorm π) (∏ q ∈ T3, gnorm q) :=
      Nat.Coprime.prod_left fun π hπ => Nat.Coprime.prod_right fun q hq =>
        sievePrimesII_coprime_gnorm (hs.2.1 (Finset.mem_filter.1 hπ).1) (hs.2.1 (Finset.mem_filter.1 hq).1)
          (fun h => (Finset.mem_filter.1 hq).2 (h ▸ (Finset.mem_filter.1 hπ).2))
    constructor
    · rintro ⟨hwB, hmul⟩; exact ⟨hwB, dvd_trans (dvd_mul_left _ _) hmul, dvd_trans (dvd_mul_right _ _) hmul⟩
    · rintro ⟨hwB, h3, h1⟩; exact ⟨hwB, hcop13.mul_dvd_of_dvd_of_dvd h1 h3⟩
  have hmain_eq : (Real.pi * (M : ℝ) / 4) / (gnorm d3 : ℝ) *
        ∏ π ∈ T1, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2) =
      (Real.pi * (M : ℝ) / 4) * multOfLocal omega0Local d := by
    unfold multOfLocal; rw [hT_part, Finset.prod_union hT_disj, hd3_gn, Nat.cast_prod]
    have hT1_eq : ∏ π ∈ T1, omega0Local π = ∏ π ∈ T1, (2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2) :=
      Finset.prod_congr rfl fun π hπ => by
        unfold omega0Local; exact ite_eq_left_iff.2 fun h => absurd (Finset.mem_filter.1 hπ).2 h
    have hT3_eq : ∏ q ∈ T3, omega0Local q = (∏ q ∈ T3, (gnorm q : ℝ))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun q hq => ?_
      unfold omega0Local; rw [ite_eq_right_iff.2 fun h => absurd h (Finset.mem_filter.1 hq).2, one_div]
    rw [hT1_eq, hT3_eq, div_eq_mul_inv]; ring
  rw [hfilt_eq, ← hmain_eq]
  have hpow : (3 : ℝ) ^ T1.card ≤ (3 : ℝ) ^ (gPrimeFactors d).card :=
    pow_le_pow_right₀ (by norm_num) (Finset.card_le_card (Finset.filter_subset _ _))
  exact hres.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

/-- Helper: `(3 : ℝ) ^ (gPrimeFactors d).card ≤ ((Nat.divisors (gnorm d)).card : ℝ) ^ 2` for every
`d ∈ subProds 1 (sieveListII z_sieve)`. -/
lemma three_pow_gPrimeFactors_le_divisors_sq {z_sieve : ℕ} {d : GaussianInt}
    (hd : d ∈ subProds 1 (sieveListII z_sieve)) :
    (3 : ℝ) ^ (gPrimeFactors d).card ≤ ((Nat.divisors (gnorm d)).card : ℝ) ^ 2 := by
  have hs := subProds_sieveListII_spec hd
  have hgn_pos : 1 ≤ gnorm d := (gnorm_pos_iff d).2 (isPrimary_ne_zero hs.1)
  have h2_le : 2 ^ (gPrimeFactors d).card ≤ (Nat.divisors (gnorm d)).card := by
    have hcard_pf : (gPrimeFactors d).card ≤ (gnorm d).primeFactors.card := by
      -- Each π ∈ gPrimeFactors d gives a distinct prime factor of gnorm d!
      let pick : GaussianInt → ℕ := fun π =>
        if Nat.Prime (gnorm π) then gnorm π else Nat.sqrt (gnorm π)
      have hmaps : ∀ π ∈ gPrimeFactors d, pick π ∈ (gnorm d).primeFactors := fun π hπ => by
        have hsp := mem_sievePrimesII_spec (hs.2.1 hπ)
        have hdv : gnorm π ∣ gnorm d := hs.2.2.2 ▸ Finset.dvd_prod_of_mem gnorm hπ
        rcases hsp.2.2.2.2 with ⟨hp, _, _⟩ | ⟨q, hq, _, _, _, hgn⟩
        · dsimp only [pick]; rw [ite_eq_left_iff.2 (fun h => absurd hp h)]
          exact Nat.mem_primeFactors.2 ⟨hp, hdv, by omega⟩
        · dsimp only [pick]; rw [ite_eq_right_iff.2 (fun h => absurd ⟨q, by rw [hgn, sq]⟩ h.not_isSquare)]
          rw [hgn, Nat.sqrt_eq']
          exact Nat.mem_primeFactors.2 ⟨hq, dvd_trans (dvd_pow_self q (by norm_num)) (hgn ▸ hdv), by omega⟩
      have hinj : Set.InjOn pick (gPrimeFactors d : Set GaussianInt) := by
        intro a ha b hb heq
        by_contra hne
        have hcop := sievePrimesII_coprime_gnorm (hs.2.1 ha) (hs.2.1 hb) hne
        have ha_pr := Nat.prime_of_mem_primeFactors (hmaps a ha)
        have ha_dv : pick a ∣ gnorm a := by
          rcases (mem_sievePrimesII_spec (hs.2.1 ha)).2.2.2.2 with ⟨hp, _, _⟩ | ⟨q, _, _, _, _, hgn⟩
          · dsimp only [pick]; rw [ite_eq_left_iff.2 (fun h => absurd hp h)]
          · dsimp only [pick]; rw [ite_eq_right_iff.2 (fun h => absurd ⟨q, by rw [hgn, sq]⟩ h.not_isSquare)]
            rw [hgn, Nat.sqrt_eq']; exact dvd_pow_self q (by norm_num)
        have hb_dv : pick b ∣ gnorm b := by
          rcases (mem_sievePrimesII_spec (hs.2.1 hb)).2.2.2.2 with ⟨hp, _, _⟩ | ⟨q, _, _, _, _, hgn⟩
          · dsimp only [pick]; rw [ite_eq_left_iff.2 (fun h => absurd hp h)]
          · dsimp only [pick]; rw [ite_eq_right_iff.2 (fun h => absurd ⟨q, by rw [hgn, sq]⟩ h.not_isSquare)]
            rw [hgn, Nat.sqrt_eq']; exact dvd_pow_self q (by norm_num)
        rw [← heq] at hb_dv
        exact ha_pr.not_dvd_one ((Nat.dvd_gcd ha_dv hb_dv).trans (by rw [hcop.gcd_eq_one]))
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (Finset.image_subset_iff.2 hmaps)
    rw [Nat.card_divisors (by omega)]
    calc 2 ^ (gPrimeFactors d).card ≤ 2 ^ (gnorm d).primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard_pf
      _ = ∏ _p ∈ (gnorm d).primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ (gnorm d).primeFactors, ((gnorm d).factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).1
              (Nat.dvd_of_mem_primeFactors hp)
            omega
  have h2R : (2 : ℝ) ^ (gPrimeFactors d).card ≤ ((Nat.divisors (gnorm d)).card : ℝ) := by exact_mod_cast h2_le
  calc (3 : ℝ) ^ (gPrimeFactors d).card ≤ (4 : ℝ) ^ (gPrimeFactors d).card :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((2 : ℝ) ^ (gPrimeFactors d).card) ^ 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    _ ≤ ((Nat.divisors (gnorm d)).card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2R 2

/-- **Case 0 (`siftedBall` upper bound)**:
`|(siftedBall M z_sieve).card| ≤ (π M / 4) * sieveV0 z_sieve * (1 + sievePhi s + C (log R)^{-1/10} sieveHPlus s) + C R^{6/5} √M`. -/
theorem siftedBall_card_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M z_sieve : ℕ) (R : ℝ),
      16 ≤ M → 5 ≤ z_sieve → (z_sieve : ℝ) ≤ R →
      let s := Real.log R / Real.log (z_sieve : ℝ)
      ((siftedBall M z_sieve).card : ℝ) ≤
        (Real.pi * (M : ℝ) / 4) * sieveV0 z_sieve *
          (1 + sievePhi s + C * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) +
        C * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) := by
  obtain ⟨LM, hLM, hmert⟩ := mertens_sieveListII
  obtain ⟨Cs, hCs, hlin⟩ := linear_sieve_main_bounds LM hLM
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 10) (by norm_num)
  refine ⟨max Cs (40 * Cd ^ 2), le_trans hCs (le_max_left _ _), fun M z_sieve R hM hz hzR => ?_⟩
  intro s
  have hz2 : (2 : ℝ) ≤ (z_sieve : ℝ) := by exact_mod_cast (by omega : 2 ≤ z_sieve)
  have hR1 : 1 < R := by linarith
  set L := sieveListII z_sieve
  have hLp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).1
  have hLnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _)
  have hLdisj : ∀ p ∈ L, p ∉ gPrimeFactors 1 := fun _ _ h => by simp [gPrimeFactors_one] at h
  have hLpair : L.Pairwise (fun a b => gnorm b ≤ gnorm a) := sortPrimaryPrimes_pairwise _
  -- Apply sieveUpperLower_sift_bounds + linear + eq_mul_G + abs_sieveUpperLower_le!
  set ω := multOfLocal omega0Local
  set X0 : ℝ := Real.pi * (M : ℝ) / 4
  let A_cnt : GaussianInt → ℝ := fun d => ∑ _w ∈ (oddEvenBall M).filter (fun w => d ∣ elemII z_sieve w), (1 : ℝ)
  let r : GaussianInt → ℝ := fun d => A_cnt d - X0 * ω d
  have hA_eq : A_cnt = fun d => X0 * ω d + r d := by ext d; dsimp only [r]; ring
  have hsift := (sieveUpperLower_sift_bounds (oddEvenBall M) (fun _ => (1 : ℝ)) (fun _ _ => by norm_num)
    (elemII z_sieve) R 1 isPrimary_one L hLp hLnd hLdisj).1
  rw [← siftedBall_eq_filter_elemII M z_sieve, Finset.sum_const, nsmul_eq_mul, mul_one] at hsift
  change ((siftedBall M z_sieve).card : ℝ) ≤ sieveUpperSum A_cnt R 1 L at hsift
  rw [hA_eq, (sieveUpperLower_linear X0 ω r R 1 L).1,
    (sieveUpperLower_eq_mul_G ω (multOfLocal_mul omega0Local) R 1 isPrimary_one L hLp hLnd hLdisj).1] at hsift
  rw [show ω 1 = 1 from multOfLocal_one _, one_mul] at hsift
  have hω_bd : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := fun p hp => by
    have hmem := (sortPrimaryPrimes_mem _).1 hp
    have hsp := mem_sievePrimesII_spec hmem
    dsimp only [ω]
    rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega0Local; split_ifs
    · have h1 : 1 / (gnorm p : ℝ) ^ 2 ≤ 2 / (gnorm p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
      have h2 : 2 / (gnorm p : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
      exact ⟨by linarith, by linarith [show 0 ≤ 1 / (gnorm p : ℝ) ^ 2 by positivity]⟩
    · have h1 : 1 / (gnorm p : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5
      exact ⟨by positivity, by linarith⟩
  have hmert_ω : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + LM / Real.log w₁) := by
    refine hmert z_sieve ω fun π hπ => ?_
    have hsp := mem_sievePrimesII_spec hπ
    dsimp only [ω]
    rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega0Local; split_ifs with hpr
    · have h1 : 1 / (gnorm π : ℝ) ^ 2 ≤ 2 / (gnorm π : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
      have h2 : 2 / (gnorm π : ℝ) ≤ 2 / ((gnorm π : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      exact ⟨by linarith, by linarith [show 0 ≤ 1 / (gnorm π : ℝ) ^ 2 by positivity]⟩
    · exact ⟨by positivity, le_rfl⟩
  have hmain_sieve := (hlin ω L (fun p hp => by have := (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).2.2.1; omega)
    hω_bd hLpair hmert_ω R (z_sieve : ℝ) hz2 hzR
    (fun p hp => by exact_mod_cast (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).2.1.le)).1
  have hV_eq := (sieveV_omega_eq z_sieve 1).1
  have hG_le : sieveGPlus ω R L ≤ sieveV0 z_sieve * (1 + sievePhi s + Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
    unfold sieveAPlus at hmain_sieve; rw [hV_eq] at hmain_sieve; linarith
  have hrem := (abs_sieveUpperLower_le r R hR1 1 isPrimary_one L hLp hLnd hLdisj).1
  rw [gnorm_one, Nat.cast_one, one_mul] at hrem
  have hrem_bd : |sieveUpperSum r R 1 L| ≤ 40 * Cd ^ 2 * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) := by
    have hpt : ∀ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < R),
        |r d| ≤ 40 * Cd ^ 2 * R ^ (1 / 5 : ℝ) * Real.sqrt (M : ℝ) := by
      intro d hd
      rcases Finset.mem_filter.1 hd with ⟨hdS, hlt⟩
      have hA_d : A_cnt d = (((oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w)).card : ℝ) := by
        dsimp only [A_cnt]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext w; simp only [Finset.mem_filter, subProds_dvd_elemII_iff hdS]
      have herr := oddEvenBall_dvd_gnorm_card_err M z_sieve hdS
      have hr_eq : r d = (((oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w)).card : ℝ) -
          (Real.pi * (M : ℝ) / 4) * multOfLocal omega0Local d := by dsimp only [r, X0, ω]; rw [hA_d]
      rw [hr_eq]
      have hgn_pos : 1 ≤ gnorm d := (gnorm_pos_iff d).2 (isPrimary_ne_zero (subProds_sieveListII_spec hdS).1)
      have h3le := three_pow_gPrimeFactors_le_divisors_sq hdS
      have hdiv_d := hdiv (gnorm d) hgn_pos
      have htau_sq : ((Nat.divisors (gnorm d)).card : ℝ) ^ 2 ≤ Cd ^ 2 * R ^ (1 / 5 : ℝ) := by
        calc ((Nat.divisors (gnorm d)).card : ℝ) ^ 2
            ≤ (Cd * (gnorm d : ℝ) ^ (1 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv_d 2
          _ = Cd ^ 2 * ((gnorm d : ℝ) ^ (1 / 10 : ℝ)) ^ 2 := by ring
          _ = Cd ^ 2 * (gnorm d : ℝ) ^ (1 / 5 : ℝ) := by
              congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ Cd ^ 2 * R ^ (1 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlt.le (by norm_num)) (by positivity)
      have hMsq : 10 * Real.sqrt (M : ℝ) + 29 ≤ 40 * Real.sqrt (M : ℝ) := by
        have : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ M)
        linarith
      calc _ ≤ (3 : ℝ) ^ (gPrimeFactors d).card * (10 * Real.sqrt (M : ℝ) + 29) := herr
        _ ≤ (Cd ^ 2 * R ^ (1 / 5 : ℝ)) * (40 * Real.sqrt (M : ℝ)) :=
            mul_le_mul (h3le.trans htau_sq) hMsq (by positivity) (by positivity)
        _ = 40 * Cd ^ 2 * R ^ (1 / 5 : ℝ) * Real.sqrt (M : ℝ) := by ring
    calc |sieveUpperSum r R 1 L|
        ≤ ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < R), |r d| := hrem
      _ ≤ ∑ _d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < R), (40 * Cd ^ 2 * R ^ (1 / 5 : ℝ) * Real.sqrt (M : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (((subProds 1 L).filter (fun d => (gnorm d : ℝ) < R)).card : ℝ) * (40 * Cd ^ 2 * R ^ (1 / 5 : ℝ) * Real.sqrt (M : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ R * (40 * Cd ^ 2 * R ^ (1 / 5 : ℝ) * Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (card_subProds_lt_le z_sieve R hR1.le) (by positivity)
      _ = 40 * Cd ^ 2 * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) := by
          have hRpow : R * R ^ (1 / 5 : ℝ) = R ^ (6 / 5 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one R]
            rw [← Real.rpow_add (by linarith)]; norm_num
          calc R * (40 * Cd ^ 2 * R ^ (1 / 5 : ℝ) * Real.sqrt (M : ℝ))
              = 40 * Cd ^ 2 * (R * R ^ (1 / 5 : ℝ)) * Real.sqrt (M : ℝ) := by ring
            _ = _ := by rw [hRpow]
  have hC1 : Cs ≤ max Cs (40 * Cd ^ 2) := le_max_left _ _
  have hC2 : 40 * Cd ^ 2 ≤ max Cs (40 * Cd ^ 2) := le_max_right _ _
  have hH_nn : 0 ≤ sieveHPlus s := by
    have hs1 : 1 ≤ s := (one_le_div (Real.log_pos (by linarith))).2 (Real.log_le_log (by linarith) hzR)
    exact (sieveHPlus_pos hs1).le
  have hrem_le : sieveUpperSum r R 1 L ≤ max Cs (40 * Cd ^ 2) * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) :=
    (le_abs_self _).trans (hrem_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity)) (by positivity)))
  have hmain_le : X0 * sieveGPlus ω R L ≤
      X0 * sieveV0 z_sieve * (1 + sievePhi s + max Cs (40 * Cd ^ 2) * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
    calc X0 * sieveGPlus ω R L
        ≤ X0 * (sieveV0 z_sieve * (1 + sievePhi s + Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s)) :=
          mul_le_mul_of_nonneg_left hG_le (by dsimp only [X0]; positivity)
      _ = X0 * sieveV0 z_sieve * (1 + sievePhi s + Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by ring
      _ ≤ X0 * sieveV0 z_sieve * (1 + sievePhi s + max Cs (40 * Cd ^ 2) * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by dsimp only [X0]; positivity) (sieveV0_pos z_sieve).le)
          have h0 : 0 ≤ (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
            mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hR1.le) _) hH_nn
          nlinarith only [hC1, h0]
  linarith only [hsift, hmain_le, hrem_le]

/-- Dichotomy for `d ∈ subProds 1 (sieveListII z_sieve)`:
either `d` has an inert prime factor `q ≡ 3 (4)` (so `ω_1(d) = ω_2(d) = 0` and `q ∣ w.re ∧ q ∣ w.im`
whenever `gnorm d ∣ gnorm w`), OR `gnorm d` is a good modulus with exact `ω_1`, `ω_2` matches! -/
lemma subProds_split_or_inert {z_sieve : ℕ} {d : GaussianInt}
    (hd : d ∈ subProds 1 (sieveListII z_sieve)) (Δ : ℕ) :
    (∃ q : ℕ, Nat.Prime q ∧ q % 4 = 3 ∧ q ∣ gnorm d ∧
      multOfLocal omega1Local d = 0 ∧ multOfLocal (omega2Local Δ) d = 0) ∨
    (IsGoodModulus (gnorm d) ∧
      (rhoSqNegOne (gnorm d) : ℝ) / (gnorm d : ℝ) = multOfLocal omega1Local d ∧
      omegaPair Δ (gnorm d) = multOfLocal (omega2Local Δ) d) := by
  have hs := subProds_sieveListII_spec hd
  by_cases hall : ∀ π ∈ gPrimeFactors d, Nat.Prime (gnorm π)
  · right
    have hgn_pos : 1 ≤ gnorm d := (gnorm_pos_iff d).2 (isPrimary_ne_zero hs.1)
    have hinj : Set.InjOn gnorm (gPrimeFactors d : Set GaussianInt) := fun a ha b hb heq => by
      by_contra hne
      have hcop := sievePrimesII_coprime_gnorm (hs.2.1 ha) (hs.2.1 hb) hne
      rw [heq, Nat.coprime_self] at hcop
      have := (mem_sievePrimesII_spec (hs.2.1 hb)).2.2.1; omega
    have hpf_eq : (gnorm d).primeFactors = (gPrimeFactors d).image gnorm := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_image]
      constructor
      · rintro ⟨hp, hpd, _⟩
        rw [hs.2.2.2] at hpd
        have hind : ∀ s : Finset GaussianInt, s ⊆ gPrimeFactors d → p ∣ ∏ π ∈ s, gnorm π → ∃ π ∈ s, p = gnorm π := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _ h; simp at h; exact absurd h hp.ne_one
          | @insert a t ha ih =>
            intro hsub h; rw [Finset.prod_insert ha] at h
            rcases hp.dvd_mul.1 h with h1 | h2
            · have ha_pr := hall a (hsub (Finset.mem_insert_self a t))
              exact ⟨a, Finset.mem_insert_self a t, ((Nat.dvd_prime ha_pr).1 h1).resolve_left hp.ne_one⟩
            · rcases ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)) h2 with ⟨π, hπt, hpeq⟩
              exact ⟨π, Finset.mem_insert_of_mem hπt, hpeq⟩
        rcases hind (gPrimeFactors d) Subset.rfl hpd with ⟨π, hπ, rfl⟩
        exact ⟨π, hπ, rfl⟩
      · rintro ⟨π, hπ, rfl⟩
        exact ⟨hall π hπ, hs.2.2.2 ▸ Finset.dvd_prod_of_mem gnorm hπ, by omega⟩
    have hsf_n : Squarefree (gnorm d) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hpd : p ∣ gnorm d := dvd_trans (dvd_mul_right p p) hp2
      have hpmem : p ∈ (gPrimeFactors d).image gnorm := by
        rw [← hpf_eq]; exact Nat.mem_primeFactors.2 ⟨hp, hpd, by omega⟩
      rcases Finset.mem_image.1 hpmem with ⟨π, hπ, rfl⟩
      have hsplit : gnorm d = gnorm π * ∏ q ∈ (gPrimeFactors d).erase π, gnorm q := by
        rw [hs.2.2.2, Finset.mul_prod_erase _ gnorm hπ]
      rw [hsplit] at hp2
      have hrest : gnorm π ∣ ∏ q ∈ (gPrimeFactors d).erase π, gnorm q := (mul_dvd_mul_iff_left hp.ne_zero).1 hp2
      have hcop : Nat.Coprime (gnorm π) (∏ q ∈ (gPrimeFactors d).erase π, gnorm q) :=
        Nat.Coprime.prod_right fun q hq =>
          sievePrimesII_coprime_gnorm (hs.2.1 hπ) (hs.2.1 (Finset.mem_of_mem_erase hq)) (Finset.mem_erase.1 hq).1.symm
      exact hp.not_dvd_one ((Nat.dvd_gcd dvd_rfl hrest).trans (by rw [hcop.gcd_eq_one]))
    have hgood : IsGoodModulus (gnorm d) := by
      refine ⟨hgn_pos, hsf_n, fun p hp hpd => ?_⟩
      have hpmem : p ∈ (gPrimeFactors d).image gnorm := by
        rw [← hpf_eq]; exact Nat.mem_primeFactors.2 ⟨hp, hpd, by omega⟩
      rcases Finset.mem_image.1 hpmem with ⟨π, hπ, rfl⟩
      rcases (mem_sievePrimesII_spec (hs.2.1 hπ)).2.2.2.2 with ⟨_, h4, _⟩ | ⟨q, _, _, _, _, hgn⟩
      · exact h4
      · exact absurd ⟨q, by rw [hgn, sq]⟩ hp.not_isSquare
    refine ⟨hgood, ?_, ?_⟩
    · rw [rhoSqNegOne_eq_two_pow hgood, hpf_eq, hs.2.2.2, Finset.card_image_of_injOn hinj]
      unfold multOfLocal
      have h2prod : ((2 ^ (gPrimeFactors d).card : ℕ) : ℝ) = ∏ _π ∈ gPrimeFactors d, (2 : ℝ) := by
        rw [Finset.prod_const]; push_cast; rfl
      rw [h2prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun π hπ => ?_
      unfold omega1Local; rw [ite_eq_left_iff.2 fun h => absurd (hall π hπ) h]
    · unfold omegaPair multOfLocal
      rw [hpf_eq, Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun π hπ => ?_
      unfold omega2Local; rw [ite_eq_left_iff.2 fun h => absurd (hall π hπ) h]
  · left
    push_neg at hall
    rcases hall with ⟨π, hπ, hnp⟩
    rcases (mem_sievePrimesII_spec (hs.2.1 hπ)).2.2.2.2 with ⟨hpr, _, _⟩ | ⟨q, hq, hq3, _, _, hgn⟩
    · exact absurd hpr hnp
    · refine ⟨q, hq, hq3, ?_, ?_, ?_⟩
      · exact dvd_trans (hgn ▸ dvd_pow_self q (by norm_num)) (hs.2.2.2 ▸ Finset.dvd_prod_of_mem gnorm hπ)
      · unfold multOfLocal; refine Finset.prod_eq_zero hπ ?_
        unfold omega1Local; exact ite_eq_right_iff.2 fun h => absurd h hnp
      · unfold multOfLocal; refine Finset.prod_eq_zero hπ ?_
        unfold omega2Local; exact ite_eq_right_iff.2 fun h => absurd h hnp

private lemma rhoSqNegOne_le_card_divisors_local {n : ℕ} (hn : IsGoodModulus n) :
    rhoSqNegOne n ≤ (Nat.divisors n).card := by
  have hn0 : n ≠ 0 := by have := hn.1; omega
  rw [rhoSqNegOne_eq_two_pow hn, Nat.card_divisors hn0]
  have h1 : 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by
    rw [Finset.prod_const]
  rw [h1]
  refine Finset.prod_le_prod' fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p := (hpr.dvd_iff_one_le_factorization hn0).1 hpd
  omega

set_option maxHeartbeats 800000 in
/-- **Case 1 (`siftedBall` single-prime lower bound)**:
For any `z ∈ oddEvenPrimes N0 N1` with `R ≤ N0` and `5 ≤ z_sieve ≤ R`:
`∑_{w ∈ siftedBall M z_sieve} Λ(|(w * z).re|) ≥ (π M / 2) * sieveV1 z_sieve * (1 - sievePsi s - C (log R)^{-1/10} sieveHMinus s) - C R^{11/10} * (M^{3/4} (log MN)^2 + √(MN) log(MN))`. -/
theorem siftedBall_single_z_lower :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M z_sieve N0 N1 : ℕ) (R : ℝ) (z : GaussianInt),
      16 ≤ M → 5 ≤ z_sieve → (z_sieve : ℝ) ≤ R → R ≤ (N0 : ℝ) →
      z ∈ oddEvenPrimes N0 N1 →
      let s := Real.log R / Real.log (z_sieve : ℝ)
      let Xmn : ℝ := ((M * gnorm z : ℕ) : ℝ)
      (Real.pi / 2) * (M : ℝ) * sieveV1 z_sieve *
          (1 - sievePsi s - C * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) -
        C * R ^ (11 / 10 : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 +
          Real.sqrt Xmn * Real.log Xmn + (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) ≤
        ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z).re.natAbs := by
  obtain ⟨LM, hLM, hmert⟩ := mertens_sieveListII
  obtain ⟨Cs, hCs, hlin⟩ := linear_sieve_main_bounds LM hLM
  obtain ⟨C1, hC1, hsing⟩ := single_z_congruence_asymp
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 20) (by norm_num)
  let Ctot : ℝ := max Cs (Cd ^ 2 * (C1 + 20) + 20 * Cd + 20)
  refine ⟨Ctot, le_trans hCs (le_max_left _ _), fun M z_sieve N0 N1 R z hM hz hzR hRN0 hzZ => ?_⟩
  intro s Xmn
  have hz2 : (2 : ℝ) ≤ (z_sieve : ℝ) := by exact_mod_cast (by omega : 2 ≤ z_sieve)
  have hR1 : 1 < R := by linarith
  have hz_info := mem_oddEvenPrimes.1 hzZ
  have hz_5 := oddEvenPrimes_gnorm_ge_five hzZ
  set L := sieveListII z_sieve
  have hLp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).1
  have hLnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _)
  have hLdisj : ∀ p ∈ L, p ∉ gPrimeFactors 1 := fun _ _ h => by simp [gPrimeFactors_one] at h
  have hLpair : L.Pairwise (fun a b => gnorm b ≤ gnorm a) := sortPrimaryPrimes_pairwise _
  set ω := multOfLocal omega1Local
  set X1 : ℝ := (Real.pi / 2) * (M : ℝ)
  let A1 : GaussianInt → ℝ := fun d => ∑ w ∈ (oddEvenBall M).filter (fun w => d ∣ elemII z_sieve w),
    vonMangoldt (w * z).re.natAbs
  let r : GaussianInt → ℝ := fun d => A1 d - X1 * ω d
  have hA_eq : A1 = fun d => X1 * ω d + r d := by ext d; dsimp only [r]; ring
  have hsift := (sieveUpperLower_sift_bounds (oddEvenBall M) (fun w => vonMangoldt (w * z).re.natAbs)
    (fun _ _ => vonMangoldt_nonneg) (elemII z_sieve) R 1 isPrimary_one L hLp hLnd hLdisj).2
  rw [← siftedBall_eq_filter_elemII M z_sieve] at hsift
  change sieveLowerSum A1 R 1 L ≤ ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z).re.natAbs at hsift
  rw [hA_eq, (sieveUpperLower_linear X1 ω r R 1 L).2,
    (sieveUpperLower_eq_mul_G ω (multOfLocal_mul omega1Local) R 1 isPrimary_one L hLp hLnd hLdisj).2] at hsift
  rw [show ω 1 = 1 from multOfLocal_one _, one_mul] at hsift
  have hω_bd : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := fun p hp => by
    have hsp := mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)
    dsimp only [ω]
    rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega1Local; split_ifs
    · have : 2 / (gnorm p : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
      exact ⟨by positivity, by linarith⟩
    · norm_num
  have hmert_ω : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + LM / Real.log w₁) := by
    refine hmert z_sieve ω fun π hπ => ?_
    have hsp := mem_sievePrimesII_spec hπ
    dsimp only [ω]
    rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega1Local; split_ifs
    · exact ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)⟩
    · exact ⟨le_rfl, by positivity⟩
  have hmain_sieve := (hlin ω L (fun p hp => by have := (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).2.2.1; omega)
    hω_bd hLpair hmert_ω R (z_sieve : ℝ) hz2 hzR
    (fun p hp => by exact_mod_cast (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).2.1.le)).2
  have hV_eq := (sieveV_omega_eq z_sieve 1).2.1
  have hG_ge : sieveV1 z_sieve * (1 - sievePsi s - Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) ≤
      sieveGMinus ω R L := by
    unfold sieveAMinus at hmain_sieve; rw [hV_eq] at hmain_sieve; linarith
  -- Bound remainder |sieveLowerSum r R 1 L| using subProds_split_or_inert + single_z_congruence_asymp + single_bad_prime_sum_le!
  have hrem := (abs_sieveUpperLower_le r R hR1 1 isPrimary_one L hLp hLnd hLdisj).2
  rw [gnorm_one, Nat.cast_one, one_mul] at hrem
  have hlogY_le : Real.log ((max 2 (Nat.sqrt (M * gnorm z)) : ℕ) : ℝ) ≤ Real.log Xmn := by
    have hle : max 2 (Nat.sqrt (M * gnorm z)) ≤ M * gnorm z := max_le (by nlinarith [hM, hz_5.1]) (Nat.sqrt_le_self _)
    dsimp only [Xmn]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hle)
  have hXmn_ge80 : (80 : ℝ) ≤ Xmn := by
    dsimp only [Xmn]; exact_mod_cast (by nlinarith [hM, hz_5.1] : 80 ≤ M * gnorm z)
  have hlogX_pos : 0 < Real.log Xmn := Real.log_pos (by linarith)
  have hpt : ∀ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < R),
      |r d| ≤ (Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) *
        ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 +
          Real.sqrt Xmn * Real.log Xmn + (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) := by
    intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hdS, hlt⟩
    have hgn_pos : 1 ≤ gnorm d := (gnorm_pos_iff d).2 (isPrimary_ne_zero (subProds_sieveListII_spec hdS).1)
    have hAd_eq : A1 d = ∑ w ∈ (oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w), vonMangoldt (w * z).re.natAbs := by
      dsimp only [A1]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp only [Finset.mem_filter, subProds_dvd_elemII_iff hdS]
    have hR10_ge1 : (1 : ℝ) ≤ R ^ (1 / 10 : ℝ) := Real.one_le_rpow hR1.le (by norm_num)
    have hE_nn1 : 0 ≤ (M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 := by positivity
    have hE_nn2 : 0 ≤ Real.sqrt Xmn * Real.log Xmn := by positivity
    have hE_nn3 : 0 ≤ (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn := by positivity
    rcases subProds_split_or_inert hdS 1 with ⟨q, hq, hq3, hq_dvd, hω0, _⟩ | ⟨hgood, hω1, _⟩
    · have hr_eq : r d = ∑ w ∈ (oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w), vonMangoldt (w * z).re.natAbs := by
        dsimp only [r, ω]; rw [hAd_eq, hω0, mul_zero, sub_zero]
      have hsub_q : (oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w) ⊆
          (oddEvenBall M).filter (fun w => (q : ℤ) ∣ w.re ∧ (q : ℤ) ∣ w.im) := fun w hw => by
        rcases Finset.mem_filter.1 hw with ⟨hwB, hdv⟩
        exact Finset.mem_filter.2 ⟨hwB, inert_prime_dvd_re_im hq hq3 (hq_dvd.trans hdv)⟩
      have hle_bad := (Finset.sum_le_sum_of_subset_of_nonneg hsub_q fun _ _ _ => vonMangoldt_nonneg).trans
        (single_bad_prime_sum_le M z q (by omega) hz_info.2.2.2.1 hq)
      rw [hr_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg)]
      have hbd1 : (4 * Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 6) * Real.log ((max 2 (Nat.sqrt (M * gnorm z)) : ℕ) : ℝ) ≤
          6 * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) := by
        have h1 : 4 * Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 6 ≤ 6 * (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) := by
          have : 0 ≤ Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) := Real.sqrt_nonneg _; linarith
        calc _ ≤ (6 * (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1)) * Real.log Xmn :=
              mul_le_mul h1 hlogY_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ max 2 (Nat.sqrt (M * gnorm z))))) (by positivity)
          _ = _ := by ring
      have hC_ge6 : (6 : ℝ) ≤ (Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) := by
        have h20 : (20 : ℝ) ≤ Cd ^ 2 * (C1 + 20) + 20 * Cd + 20 := by nlinarith only [sq_nonneg Cd, hCd, hC1]
        nlinarith only [h20, hR10_ge1]
      nlinarith only [hle_bad, hbd1, hC_ge6, hE_nn1, hE_nn2, hE_nn3]
    · set dn := gnorm d
      set Rts := (Finset.range dn).filter (fun t => (t ^ 2 + 1) % dn = 0)
      have hcop_dz : Nat.Coprime dn (gnorm z) := by
        have hdn_lt : dn < gnorm z := by
          have h1 : (dn : ℝ) < (gnorm z : ℝ) := lt_of_lt_of_le (hlt.trans_le hRN0) (by exact_mod_cast hz_info.2.1.le)
          exact_mod_cast h1
        exact ((Nat.Prime.coprime_iff_not_dvd hz_info.2.2.2.1).2 fun h => by
          have := Nat.le_of_dvd hgn_pos h; omega).symm
      have hdec := oddEvenBall_dvd_gnorm_decomp M dn hgood (fun w => vonMangoldt (w * z).re.natAbs)
        (fun _ => vonMangoldt_nonneg)
      have hbad_sum : ∑ p ∈ dn.primeFactors,
          ∑ w ∈ (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im), vonMangoldt (w * z).re.natAbs ≤
          (dn.primeFactors.card : ℝ) * (6 * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn)) := by
        calc _ ≤ ∑ _p ∈ dn.primeFactors, (6 * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn)) :=
              Finset.sum_le_sum fun p hp => by
                have h1 := single_bad_prime_sum_le M z p (by omega) hz_info.2.2.2.1 (Nat.prime_of_mem_primeFactors hp)
                have h2 : (4 * Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 6) * Real.log ((max 2 (Nat.sqrt (M * gnorm z)) : ℕ) : ℝ) ≤
                    6 * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) := by
                  have : 4 * Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 6 ≤ 6 * (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) := by
                    have := Real.sqrt_nonneg ((M : ℝ) / (gnorm z : ℝ)); linarith
                  calc _ ≤ (6 * (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1)) * Real.log Xmn :=
                        mul_le_mul this hlogY_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ max 2 (Nat.sqrt (M * gnorm z))))) (by positivity)
                    _ = _ := by ring
                exact h1.trans h2
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hmain_t : X1 * ω d = ∑ _t ∈ Rts, (Real.pi / 2) * (M : ℝ) / (dn : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change X1 * multOfLocal omega1Local d = (rhoSqNegOne dn : ℝ) * ((Real.pi / 2) * (M : ℝ) / (dn : ℝ))
        rw [← hω1]; dsimp only [X1]; ring
      have hcong_err : |(∑ t ∈ Rts, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
            vonMangoldt (w * z).re.natAbs) - X1 * ω d| ≤
          (rhoSqNegOne dn : ℝ) * (C1 * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 + Real.sqrt Xmn * Real.log Xmn)) := by
        rw [hmain_t, ← Finset.sum_sub_distrib]
        calc _ ≤ ∑ t ∈ Rts, |(∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
                vonMangoldt (w * z).re.natAbs) - (Real.pi / 2) * (M : ℝ) / (dn : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ Rts, (C1 * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 + Real.sqrt Xmn * Real.log Xmn)) := by
              refine Finset.sum_le_sum fun t ht => ?_
              rcases Finset.mem_filter.1 ht with ⟨htlt, htsq⟩
              have h1 := hsing M dn t z hM hgood (Finset.mem_range.1 htlt) htsq hz_info.2.2.2.1 hz_info.2.2.2.2 hz_5.1 hcop_dz
              have hden1 : (1 : ℝ) ≤ (dn : ℝ) * (gnorm z : ℝ) ^ (1 / 4 : ℝ) := by
                have hd1 : (1 : ℝ) ≤ (dn : ℝ) := by exact_mod_cast hgn_pos
                have hz1 : (1 : ℝ) ≤ (gnorm z : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast hz_5.1.trans' (by norm_num : 1 ≤ 5)) (by norm_num)
                nlinarith only [hd1, hz1]
              have hdiv_le : (M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 / ((dn : ℝ) * (gnorm z : ℝ) ^ (1 / 4 : ℝ)) ≤
                  (M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 := div_le_self (by positivity) hden1
              exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC1.le)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      have hrho_le : (rhoSqNegOne dn : ℝ) ≤ Cd * R ^ (1 / 20 : ℝ) := by
        have h1 : (rhoSqNegOne dn : ℝ) ≤ ((Nat.divisors dn).card : ℝ) := by exact_mod_cast rhoSqNegOne_le_card_divisors_local hgood
        have h2 := hdiv dn hgn_pos
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlt.le (by norm_num)) hCd.le))
      have hpf_le : (dn.primeFactors.card : ℝ) ≤ (rhoSqNegOne dn : ℝ) := by
        rw [rhoSqNegOne_eq_two_pow hgood]
        have hnat : dn.primeFactors.card ≤ 2 ^ dn.primeFactors.card := Nat.le_of_lt (Nat.lt_two_pow_self)
        exact_mod_cast hnat
      have hrho_ge1 : (1 : ℝ) ≤ (rhoSqNegOne dn : ℝ) := by
        rw [rhoSqNegOne_eq_two_pow hgood]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ dn.primeFactors.card)
      have hprod_pf : ((rhoSqNegOne dn : ℝ) + 1) * (dn.primeFactors.card : ℝ) ≤ 2 * Cd ^ 2 * R ^ (1 / 10 : ℝ) := by
        have hsq : (rhoSqNegOne dn : ℝ) ^ 2 ≤ Cd ^ 2 * R ^ (1 / 10 : ℝ) := by
          calc (rhoSqNegOne dn : ℝ) ^ 2 ≤ (Cd * R ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hrho_le 2
            _ = Cd ^ 2 * (R ^ (1 / 20 : ℝ)) ^ 2 := by ring
            _ = Cd ^ 2 * R ^ (1 / 10 : ℝ) := by
                congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hR1])]; norm_num
        nlinarith only [hpf_le, hrho_ge1, hsq]
      have hR20_le : R ^ (1 / 20 : ℝ) ≤ R ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1.le (by norm_num)
      have htri : |r d| ≤ |(∑ w ∈ (oddEvenBall M).filter (fun w => dn ∣ gnorm w), vonMangoldt (w * z).re.natAbs) -
            ∑ t ∈ Rts, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
              vonMangoldt (w * z).re.natAbs| +
          |(∑ t ∈ Rts, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
              vonMangoldt (w * z).re.natAbs) - X1 * ω d| := by
        dsimp only [r]; rw [hAd_eq]; exact abs_sub_le _ _ _
      have hdec_bd : |(∑ w ∈ (oddEvenBall M).filter (fun w => dn ∣ gnorm w), vonMangoldt (w * z).re.natAbs) -
            ∑ t ∈ Rts, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
              vonMangoldt (w * z).re.natAbs| ≤
          12 * Cd ^ 2 * R ^ (1 / 10 : ℝ) * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) := by
        calc _ ≤ ((rhoSqNegOne dn : ℝ) + 1) * ((dn.primeFactors.card : ℝ) *
                  (6 * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn))) :=
              hdec.trans (mul_le_mul_of_nonneg_left hbad_sum (by positivity))
          _ = (((rhoSqNegOne dn : ℝ) + 1) * (dn.primeFactors.card : ℝ)) *
                (6 * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn)) := by ring
          _ ≤ (2 * Cd ^ 2 * R ^ (1 / 10 : ℝ)) * (6 * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn)) :=
              mul_le_mul_of_nonneg_right hprod_pf (by positivity)
          _ = _ := by ring
      have hcong_bd : |(∑ t ∈ Rts, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
            vonMangoldt (w * z).re.natAbs) - X1 * ω d| ≤
          Cd * C1 * R ^ (1 / 10 : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 + Real.sqrt Xmn * Real.log Xmn) := by
        have hrho_10 : (rhoSqNegOne dn : ℝ) ≤ Cd * R ^ (1 / 10 : ℝ) :=
          hrho_le.trans (mul_le_mul_of_nonneg_left hR20_le hCd.le)
        calc _ ≤ (Cd * R ^ (1 / 10 : ℝ)) * (C1 * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 + Real.sqrt Xmn * Real.log Xmn)) :=
              hcong_err.trans (mul_le_mul_of_nonneg_right hrho_10 (by positivity))
          _ = _ := by ring
      have hCd1 : 1 ≤ Cd := by simpa using hdiv 1 le_rfl
      have hCd_le : Cd * C1 ≤ Cd ^ 2 * (C1 + 20) + 20 * Cd + 20 := by
        have hcc : Cd * C1 ≤ Cd ^ 2 * C1 := mul_le_mul_of_nonneg_right (by nlinarith only [hCd1]) hC1.le
        nlinarith only [hcc, sq_nonneg Cd, hCd, hC1]
      have h12_le : 12 * Cd ^ 2 ≤ Cd ^ 2 * (C1 + 20) + 20 * Cd + 20 := by
        have hcc2 : 0 ≤ Cd ^ 2 * C1 := by positivity
        nlinarith only [hcc2, hCd, hC1, sq_nonneg Cd]
      have hR10_nn : 0 ≤ R ^ (1 / 10 : ℝ) := by positivity
      have hpart1 : Cd * C1 * R ^ (1 / 10 : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 + Real.sqrt Xmn * Real.log Xmn) ≤
          (Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 + Real.sqrt Xmn * Real.log Xmn) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCd_le hR10_nn) (by linarith only [hE_nn1, hE_nn2])
      have hpart2 : 12 * Cd ^ 2 * R ^ (1 / 10 : ℝ) * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) ≤
          (Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12_le hR10_nn) hE_nn3
      linarith only [htri, hdec_bd, hcong_bd, hpart1, hpart2,
        show (Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) *
            ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 + Real.sqrt Xmn * Real.log Xmn +
              (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) =
          (Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 + Real.sqrt Xmn * Real.log Xmn) +
          (Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) * ((Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) by ring]
  have hrem_bd : |sieveLowerSum r R 1 L| ≤
      (Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (11 / 10 : ℝ) *
        ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 +
          Real.sqrt Xmn * Real.log Xmn + (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) := by
    have hRpow : R * R ^ (1 / 10 : ℝ) = R ^ (11 / 10 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one R]
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc |sieveLowerSum r R 1 L|
        ≤ ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < R), |r d| := hrem
      _ ≤ ∑ _d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < R),
            ((Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) *
              ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 +
                Real.sqrt Xmn * Real.log Xmn + (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn)) :=
          Finset.sum_le_sum hpt
      _ = (((subProds 1 L).filter (fun d => (gnorm d : ℝ) < R)).card : ℝ) *
            ((Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) *
              ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 +
                Real.sqrt Xmn * Real.log Xmn + (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ R * ((Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) *
              ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 +
                Real.sqrt Xmn * Real.log Xmn + (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn)) :=
          mul_le_mul_of_nonneg_right (card_subProds_lt_le z_sieve R hR1.le) (by positivity)
      _ = _ := by
          calc R * ((Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * R ^ (1 / 10 : ℝ) *
                  ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 +
                    Real.sqrt Xmn * Real.log Xmn + (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn))
              = (Cd ^ 2 * (C1 + 20) + 20 * Cd + 20) * (R * R ^ (1 / 10 : ℝ)) *
                  ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 +
                    Real.sqrt Xmn * Real.log Xmn + (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) := by ring
            _ = _ := by rw [hRpow]
  have hC1_le : Cs ≤ Ctot := le_max_left _ _
  have hC2_le : Cd ^ 2 * (C1 + 20) + 20 * Cd + 20 ≤ Ctot := le_max_right _ _
  have hH_nn : 0 ≤ sieveHMinus s := by unfold sieveHMinus; positivity
  have hmain_ge : X1 * sieveV1 z_sieve * (1 - sievePsi s - Ctot * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) ≤
      X1 * sieveGMinus ω R L := by
    calc X1 * sieveV1 z_sieve * (1 - sievePsi s - Ctot * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s)
        ≤ X1 * sieveV1 z_sieve * (1 - sievePsi s - Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by dsimp only [X1]; positivity) (sieveV1_pos z_sieve).le)
          have h0 : 0 ≤ (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s :=
            mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hR1.le) _) hH_nn
          nlinarith only [hC1_le, h0]
      _ = X1 * (sieveV1 z_sieve * (1 - sievePsi s - Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s)) := by ring
      _ ≤ X1 * sieveGMinus ω R L := mul_le_mul_of_nonneg_left hG_ge (by dsimp only [X1]; positivity)
  have hrem_ge : -(Ctot * R ^ (11 / 10 : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 +
        Real.sqrt Xmn * Real.log Xmn + (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn)) ≤
      sieveLowerSum r R 1 L := by
    have hneg := (abs_le.1 hrem_bd).1
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_le (by positivity : 0 ≤ R ^ (11 / 10 : ℝ)))
      (by positivity : 0 ≤ (M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 + Real.sqrt Xmn * Real.log Xmn +
        (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn)
    linarith only [hneg, hmul]
  linarith only [hsift, hmain_ge, hrem_ge]

/-- Elementary 10-line lower bound on Euler's totient: `n ≤ n.totient * (Nat.divisors n).card` for all `n ≥ 1`. -/
lemma nat_le_totient_mul_divisors {n : ℕ} (hn : 1 ≤ n) :
    n ≤ n.totient * (Nat.divisors n).card := by
  have h1 : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
    have h0 := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    simp only [Finsupp.prod, Nat.support_factorization] at h0
    exact h0.symm
  have htot : n.totient = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) := by
    rw [Nat.totient_eq_prod_factorization (by omega : n ≠ 0)]
    rfl
  have hdiv : (Nat.divisors n).card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors (by omega : n ≠ 0)
  rw [htot, hdiv, ← Finset.prod_mul_distrib]
  conv_lhs => rw [h1]
  refine Finset.prod_le_prod fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p := ((hpr.dvd_iff_one_le_factorization (by omega)).1 hpd)
  have hpow : p ^ n.factorization p = p ^ (n.factorization p - 1) * p := by
    conv_lhs => rw [show n.factorization p = (n.factorization p - 1) + 1 by omega, pow_succ]
  have h2 : p ≤ (p - 1) * (n.factorization p + 1) := by
    have := hpr.two_le; nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p), he]
  rw [hpow, mul_assoc]
  exact Nat.mul_le_mul_left _ h2

set_option maxHeartbeats 800000 in
/-- **Case 2 (`siftedBall` pair upper bound)**:
For any `z1, z2 ∈ oddEvenPrimes N0 N1` with `Δ = |u1 v2 - v1 u2| ≥ 1`, `R ≤ N0`, `5 ≤ z_sieve ≤ R`, `K ≥ 1`:
`∑_{w ∈ siftedBall M z_sieve} Λ(|(w * z1).re|) Λ(|(w * z2).re|)`
`≤ π M * pairSingSeries Δ * pairV2 z_sieve Δ * (1 + sievePhi s + C (log R)^{-1/10} sieveHPlus s)`
`  + C * R^{1 + 1/1000} * (2 Δ R)^{1/4000} * (M √(N1 N2) / (K Δ) + K Y^{3/2} (log(4 Δ R Y))^2 / Δ + K Y (log(4 Δ R Y))^4)`. -/
theorem siftedBall_pair_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M z_sieve N0 N1 K : ℕ) (R : ℝ) (z1 z2 : GaussianInt),
      16 ≤ M → 5 ≤ z_sieve → (z_sieve : ℝ) ≤ R → R ≤ (N0 : ℝ) → 1 ≤ K →
      z1 ∈ oddEvenPrimes N0 N1 → z2 ∈ oddEvenPrimes N0 N1 →
      z1.re * z2.im - z1.im * z2.re ≠ 0 →
      let s := Real.log R / Real.log (z_sieve : ℝ)
      let Δ := (z1.re * z2.im - z1.im * z2.re).natAbs
      let Y := max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2)))
      let Lq := Real.log (4 * (Δ : ℝ) * R * (Y : ℝ))
      ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
        Real.pi * (M : ℝ) * pairSingSeries Δ * pairV2 z_sieve Δ *
          (1 + sievePhi s + C * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) +
        C * R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) *
          ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
            (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) +
            (K : ℝ) * (Y : ℝ) * Lq ^ 4) := by
  obtain ⟨LM, hLM, hmert⟩ := mertens_sieveListII
  obtain ⟨Cs, hCs, hlin⟩ := linear_sieve_main_bounds LM hLM
  obtain ⟨C2, hC2, hpair⟩ := pair_congruence_asymp
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 4000) (by norm_num)
  let Ctot : ℝ := max Cs (Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20)
  refine ⟨Ctot, le_trans hCs (le_max_left _ _), fun M z_sieve N0 N1 K R z1 z2 hM hz hzR hRN0 hK hz1 hz2 hΔ_ne => ?_⟩
  intro s Δ Y Lq
  have hz2_R : (2 : ℝ) ≤ (z_sieve : ℝ) := by exact_mod_cast (by omega : 2 ≤ z_sieve)
  have hR1 : 1 < R := by linarith
  have hz1_info := mem_oddEvenPrimes.1 hz1
  have hz2_info := mem_oddEvenPrimes.1 hz2
  have hz1_5 := oddEvenPrimes_gnorm_ge_five hz1
  have hz2_5 := oddEvenPrimes_gnorm_ge_five hz2
  have hΔ_pos : 1 ≤ Δ := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hΔ_ne)
  have hΔ_even : Δ % 2 = 0 := by
    rcases hz1_info.2.2.2.2 with ⟨q1, hq1⟩; rcases hz2_info.2.2.2.2 with ⟨q2, hq2⟩
    have hre1 : z1.re = 1 + 2 * q1.re := by have := congrArg Zsqrtd.re hq1; simp at this; omega
    have him1 : z1.im = 2 * q1.im := by have := congrArg Zsqrtd.im hq1; simp at this; omega
    have hre2 : z2.re = 1 + 2 * q2.re := by have := congrArg Zsqrtd.re hq2; simp at this; omega
    have him2 : z2.im = 2 * q2.im := by have := congrArg Zsqrtd.im hq2; simp at this; omega
    have hZ : (2 : ℤ) ∣ z1.re * z2.im - z1.im * z2.re := ⟨(1 + 2 * q1.re) * q2.im - q1.im * (1 + 2 * q2.re), by rw [hre1, him1, hre2, him2]; ring⟩
    exact Nat.dvd_iff_mod_eq_zero.1 (Int.natCast_dvd.1 hZ)
  set L := sieveListII z_sieve
  have hLp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).1
  have hLnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _)
  have hLdisj : ∀ p ∈ L, p ∉ gPrimeFactors 1 := fun _ _ h => by simp [gPrimeFactors_one] at h
  have hLpair : L.Pairwise (fun a b => gnorm b ≤ gnorm a) := sortPrimaryPrimes_pairwise _
  set ω := multOfLocal (omega2Local Δ)
  set X2 : ℝ := Real.pi * (M : ℝ) * pairSingSeries Δ
  have hX2_nn : 0 ≤ X2 := by
    dsimp only [X2]; refine mul_nonneg (by positivity) ?_
    unfold pairSingSeries
    refine Finset.prod_nonneg fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    exact div_nonneg (by linarith) (by linarith)
  let A2 : GaussianInt → ℝ := fun d => ∑ w ∈ (oddEvenBall M).filter (fun w => d ∣ elemII z_sieve w),
    vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs
  let r : GaussianInt → ℝ := fun d => A2 d - X2 * ω d
  have hA_eq : A2 = fun d => X2 * ω d + r d := by ext d; dsimp only [r]; ring
  have hsift := (sieveUpperLower_sift_bounds (oddEvenBall M)
    (fun w => vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs)
    (fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
    (elemII z_sieve) R 1 isPrimary_one L hLp hLnd hLdisj).1
  rw [← siftedBall_eq_filter_elemII M z_sieve] at hsift
  change ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
    sieveUpperSum A2 R 1 L at hsift
  rw [hA_eq, (sieveUpperLower_linear X2 ω r R 1 L).1,
    (sieveUpperLower_eq_mul_G ω (multOfLocal_mul (omega2Local Δ)) R 1 isPrimary_one L hLp hLnd hLdisj).1] at hsift
  rw [show ω 1 = 1 from multOfLocal_one _, one_mul] at hsift
  have hω_bd : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := fun p hp => by
    have hsp := mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)
    dsimp only [ω]
    rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega2Local; split_ifs
    · have : 2 / (gnorm p : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
      exact ⟨by positivity, by linarith⟩
    · have : 2 / ((gnorm p : ℝ) - 1) ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      exact ⟨div_nonneg (by norm_num) (by linarith), by linarith⟩
    · norm_num
  have hmert_ω : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + LM / Real.log w₁) := by
    refine hmert z_sieve ω fun π hπ => ?_
    have hsp := mem_sievePrimesII_spec hπ
    dsimp only [ω]
    rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega2Local; split_ifs
    · exact ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)⟩
    · exact ⟨div_nonneg (by norm_num) (by linarith), le_rfl⟩
    · exact ⟨le_rfl, by positivity⟩
  have hmain_sieve := (hlin ω L (fun p hp => by have := (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).2.2.1; omega)
    hω_bd hLpair hmert_ω R (z_sieve : ℝ) hz2_R hzR
    (fun p hp => by exact_mod_cast (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).2.1.le)).1
  have hV_eq := (sieveV_omega_eq z_sieve Δ).2.2
  have hG_le : sieveGPlus ω R L ≤ pairV2 z_sieve Δ * (1 + sievePhi s + Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
    unfold sieveAPlus at hmain_sieve; rw [hV_eq] at hmain_sieve; linarith
  -- Bound remainder |sieveUpperSum r R 1 L| using subProds_split_or_inert + pair_congruence_asymp + pair_bad_prime_sum_le!
  have hrem := (abs_sieveUpperLower_le r R hR1 1 isPrimary_one L hLp hLnd hLdisj).1
  rw [gnorm_one, Nat.cast_one, one_mul] at hrem
  have hY2 : 2 ≤ Y := le_max_left 2 _
  have hLq_ge1 : (1 : ℝ) ≤ Lq := by
    have h4 : (4 : ℝ) ≤ 4 * (Δ : ℝ) * R * (Y : ℝ) := by
      have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
      have hY1 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
      have hΔR : (1 : ℝ) ≤ (Δ : ℝ) * R := by nlinarith
      nlinarith
    have hl4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    exact hl4.trans (Real.log_le_log (by norm_num) h4)
  have hlogY_le_Lq : Real.log (Y : ℝ) ≤ Lq := by
    have h1 : (Y : ℝ) ≤ 4 * (Δ : ℝ) * R * (Y : ℝ) := by
      have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
      have hY1 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
      have hΔR : (1 : ℝ) ≤ (Δ : ℝ) * R := by nlinarith
      nlinarith
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) h1
  set ErrBox : ℝ := (M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
    (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) + (K : ℝ) * (Y : ℝ) * Lq ^ 4
  have hErrBox_nn : 0 ≤ ErrBox := by dsimp only [ErrBox]; positivity
  have hlogY2_le_Err : (Real.log (Y : ℝ)) ^ 2 ≤ ErrBox := by
    have h1 : (Real.log (Y : ℝ)) ^ 2 ≤ Lq ^ 2 := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))) hlogY_le_Lq 2
    have h2 : Lq ^ 2 ≤ Lq ^ 4 := by
      have hsq1 : (1 : ℝ) ≤ Lq ^ 2 := one_le_pow₀ hLq_ge1
      have h4 : Lq ^ 4 = Lq ^ 2 * Lq ^ 2 := by ring
      nlinarith
    have hKY : (1 : ℝ) ≤ (K : ℝ) * (Y : ℝ) := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hY1 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
      nlinarith
    have h3 : Lq ^ 4 ≤ (K : ℝ) * (Y : ℝ) * Lq ^ 4 := le_mul_of_one_le_left (by positivity) hKY
    have hnn1 : 0 ≤ (M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) := by positivity
    have hnn2 : 0 ≤ (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) := by positivity
    dsimp only [ErrBox]; linarith
  have hpt : ∀ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < R),
      |r d| ≤ (Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20) * R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox := by
    intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hdS, hlt⟩
    have hgn_pos : 1 ≤ gnorm d := (gnorm_pos_iff d).2 (isPrimary_ne_zero (subProds_sieveListII_spec hdS).1)
    have hAd_eq : A2 d = ∑ w ∈ (oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w),
        vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs := by
      dsimp only [A2]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp only [Finset.mem_filter, subProds_dvd_elemII_iff hdS]
    have hR1000_ge1 : (1 : ℝ) ≤ R ^ (1 / 1000 : ℝ) := Real.one_le_rpow hR1.le (by norm_num)
    have h2ΔR_ge1 : (1 : ℝ) ≤ (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) :=
      Real.one_le_rpow (by
        have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
        nlinarith) (by norm_num)
    rcases subProds_split_or_inert hdS Δ with ⟨q, hq, hq3, hq_dvd, _, hω0⟩ | ⟨hgood, _, hω2⟩
    · have hr_eq : r d = ∑ w ∈ (oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w),
          vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs := by
        dsimp only [r, ω]; rw [hAd_eq, hω0, mul_zero, sub_zero]
      have hsub_q : (oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w) ⊆
          (oddEvenBall M).filter (fun w => (q : ℤ) ∣ w.re ∧ (q : ℤ) ∣ w.im) := fun w hw => by
        rcases Finset.mem_filter.1 hw with ⟨hwB, hdv⟩
        exact Finset.mem_filter.2 ⟨hwB, inert_prime_dvd_re_im hq hq3 (hq_dvd.trans hdv)⟩
      have hle_bad := (Finset.sum_le_sum_of_subset_of_nonneg hsub_q fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg).trans
        (pair_bad_prime_sum_le M q z1 z2 hM hq hΔ_ne)
      rw [hr_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)]
      have h4_le : (4 : ℝ) ≤ (Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20) * R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) := by
        have hC20 : (20 : ℝ) ≤ Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20 := by nlinarith [sq_nonneg Cd, hCd, hC2]
        nlinarith [mul_le_mul hR1000_ge1 h2ΔR_ge1 (by norm_num) (by positivity)]
      calc _ ≤ 4 * (Real.log (Y : ℝ)) ^ 2 := hle_bad
        _ ≤ 4 * ErrBox := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right h4_le hErrBox_nn
    · set dn := gnorm d
      set Rts := (Finset.range dn).filter (fun t => (t ^ 2 + 1) % dn = 0)
      have hcop1 : Nat.Coprime dn (gnorm z1) := by
        have hdn_lt : dn < gnorm z1 := by
          exact_mod_cast (lt_of_lt_of_le (hlt.trans_le hRN0) (by exact_mod_cast hz1_info.2.1.le) : (dn : ℝ) < (gnorm z1 : ℝ))
        exact ((Nat.Prime.coprime_iff_not_dvd hz1_info.2.2.2.1).2 fun h => by have := Nat.le_of_dvd hgn_pos h; omega).symm
      have hcop2 : Nat.Coprime dn (gnorm z2) := by
        have hdn_lt : dn < gnorm z2 := by
          exact_mod_cast (lt_of_lt_of_le (hlt.trans_le hRN0) (by exact_mod_cast hz2_info.2.1.le) : (dn : ℝ) < (gnorm z2 : ℝ))
        exact ((Nat.Prime.coprime_iff_not_dvd hz2_info.2.2.2.1).2 fun h => by have := Nat.le_of_dvd hgn_pos h; omega).symm
      have hdec := oddEvenBall_dvd_gnorm_decomp M dn hgood
        (fun w => vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs)
        (fun _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      have hbad_sum : ∑ p ∈ dn.primeFactors,
          ∑ w ∈ (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im),
            vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
          (dn.primeFactors.card : ℝ) * (4 * ErrBox) := by
        calc _ ≤ ∑ _p ∈ dn.primeFactors, (4 * ErrBox) := Finset.sum_le_sum fun p hp =>
              (pair_bad_prime_sum_le M p z1 z2 hM (Nat.prime_of_mem_primeFactors hp) hΔ_ne).trans (by linarith)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      set q := 2 * Δ * dn
      have hq_pos : 1 ≤ q := by dsimp only [q]; nlinarith [hΔ_pos, hgn_pos]
      have hmain_t : X2 * ω d = ∑ _t ∈ Rts, Real.pi * (M : ℝ) * (Δ : ℝ) / (q.totient : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change X2 * multOfLocal (omega2Local Δ) d = (rhoSqNegOne dn : ℝ) * (Real.pi * (M : ℝ) * (Δ : ℝ) / (q.totient : ℝ))
        dsimp only [X2, q]
        rw [← hω2, ← totient_two_mul_mul_good hΔ_pos hgood, ← nat_div_totient_two_mul hΔ_pos hΔ_even]
        have htot_ne : ((2 * Δ).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (by omega : 0 < 2 * Δ)).ne'
        field_simp [htot_ne]
      have htot_inv : 1 / (q.totient : ℝ) ≤ Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) / (Δ : ℝ) := by
        have hq_le : (q : ℝ) ≤ 2 * (Δ : ℝ) * R := by
          dsimp only [q]; push_cast
          exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
        have hdiv_q := hdiv q hq_pos
        have hnat_q : (q : ℝ) ≤ (q.totient : ℝ) * ((Nat.divisors q).card : ℝ) := by
          exact_mod_cast nat_le_totient_mul_divisors hq_pos
        have hqt_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega : 0 < q)
        have hq_ge_Δ : (Δ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by dsimp only [q]; nlinarith [hΔ_pos, hgn_pos] : Δ ≤ q)
        have h1 : 1 / (q.totient : ℝ) ≤ ((Nat.divisors q).card : ℝ) / (q : ℝ) := by
          rw [div_le_div_iff₀ hqt_pos (by exact_mod_cast (by omega : 0 < q))]; linarith
        have h2 : ((Nat.divisors q).card : ℝ) / (q : ℝ) ≤ Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) / (Δ : ℝ) := by
          calc ((Nat.divisors q).card : ℝ) / (q : ℝ)
              ≤ (Cd * (q : ℝ) ^ (1 / 4000 : ℝ)) / (q : ℝ) := div_le_div_of_nonneg_right hdiv_q (by positivity)
            _ ≤ (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ)) / (Δ : ℝ) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hq_le (by norm_num)) hCd.le)
                  (by exact_mod_cast hΔ_pos) hq_ge_Δ
        exact h1.trans h2
      have hlogq_le : Real.log (2 * (q : ℝ) * (Y : ℝ)) ≤ Lq := by
        have h1 : 2 * (q : ℝ) * (Y : ℝ) ≤ 4 * (Δ : ℝ) * R * (Y : ℝ) := by
          dsimp only [q]; push_cast
          have := mul_le_mul_of_nonneg_left hlt.le (show 0 ≤ 4 * (Δ : ℝ) * (Y : ℝ) by positivity)
          linarith
        exact Real.log_le_log (by positivity) h1
      have hcong_err : |(∑ t ∈ Rts, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
            vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) - X2 * ω d| ≤
          (rhoSqNegOne dn : ℝ) * (C2 * (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) * ErrBox) := by
        rw [hmain_t, ← Finset.sum_sub_distrib]
        calc _ ≤ ∑ t ∈ Rts, |(∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
                vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) -
                Real.pi * (M : ℝ) * (Δ : ℝ) / (q.totient : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ Rts, (C2 * (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) * ErrBox) := by
              refine Finset.sum_le_sum fun t ht => ?_
              rcases Finset.mem_filter.1 ht with ⟨htlt, htsq⟩
              have h1 := hpair M dn t K z1 z2 hM hgood (Finset.mem_range.1 htlt) htsq hK
                hz1_info.2.2.2.1 hz1_info.2.2.2.2 hz1_5.1 hz2_info.2.2.2.1 hz2_info.2.2.2.2 hz2_5.1 hcop1 hcop2 hΔ_ne
              have hlogq_nn : 0 ≤ Real.log (2 * (q : ℝ) * (Y : ℝ)) := by
                refine Real.log_nonneg ?_
                have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
                have hY1 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
                nlinarith
              have hF : Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) ≤ Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1 := by linarith
              have ht1 : (M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (q.totient : ℝ)) ≤
                  (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) *
                    ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ))) := by
                have hrew : (M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (q.totient : ℝ)) =
                    ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / (K : ℝ)) * (1 / (q.totient : ℝ)) := by ring
                rw [hrew]
                calc _ ≤ ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / (K : ℝ)) *
                      (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) / (Δ : ℝ)) :=
                      mul_le_mul_of_nonneg_left htot_inv (by positivity)
                  _ = (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ)) *
                        ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ))) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right hF (by positivity)
              have ht2 : (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) ≤
                  (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) * ((K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ)) := by
                have hl2 : (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 ≤ Lq ^ 2 := pow_le_pow_left₀ hlogq_nn hlogq_le 2
                have hrew : (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) =
                    ((K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2) * (1 / (q.totient : ℝ)) := by ring
                rw [hrew]
                calc _ ≤ ((K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2) * (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) / (Δ : ℝ)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hl2 (by positivity)) htot_inv (by positivity) (by positivity)
                  _ = (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ)) * ((K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ)) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right hF (by positivity)
              have ht3 : (K : ℝ) * (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4 ≤
                  (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) * ((K : ℝ) * (Y : ℝ) * Lq ^ 4) := by
                have hl4 : (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4 ≤ Lq ^ 4 := pow_le_pow_left₀ hlogq_nn hlogq_le 4
                have hF1 : (1 : ℝ) ≤ Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1 := by
                  have : 0 ≤ Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) := by positivity
                  linarith
                calc _ ≤ (K : ℝ) * (Y : ℝ) * Lq ^ 4 := mul_le_mul_of_nonneg_left hl4 (by positivity)
                  _ ≤ _ := le_mul_of_one_le_left (by positivity) hF1
              have hsum3 : (M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (q.totient : ℝ)) +
                  (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) +
                  (K : ℝ) * (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4 ≤
                  (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) * ErrBox := by
                dsimp only [ErrBox]; linarith only [ht1, ht2, ht3,
                  show (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) *
                    ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
                      (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) + (K : ℝ) * (Y : ℝ) * Lq ^ 4) =
                    (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) * ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ))) +
                    (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) * ((K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ)) +
                    (Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) * ((K : ℝ) * (Y : ℝ) * Lq ^ 4) by ring]
              calc _ ≤ C2 * ((Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1) * ErrBox) :=
                    h1.trans (mul_le_mul_of_nonneg_left hsum3 hC2.le)
                _ = _ := by ring
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      have hrho_le : (rhoSqNegOne dn : ℝ) ≤ Cd * R ^ (1 / 4000 : ℝ) := by
        have h1 : (rhoSqNegOne dn : ℝ) ≤ ((Nat.divisors dn).card : ℝ) := by exact_mod_cast rhoSqNegOne_le_card_divisors_local hgood
        exact h1.trans ((hdiv dn hgn_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlt.le (by norm_num)) hCd.le))
      have hpf_le : (dn.primeFactors.card : ℝ) ≤ (rhoSqNegOne dn : ℝ) := by
        rw [rhoSqNegOne_eq_two_pow hgood]; exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      have hrho_ge1 : (1 : ℝ) ≤ (rhoSqNegOne dn : ℝ) := by
        rw [rhoSqNegOne_eq_two_pow hgood]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ dn.primeFactors.card)
      have hprod_pf : ((rhoSqNegOne dn : ℝ) + 1) * (dn.primeFactors.card : ℝ) ≤ 2 * Cd ^ 2 * R ^ (1 / 1000 : ℝ) := by
        have hsq : (rhoSqNegOne dn : ℝ) ^ 2 ≤ Cd ^ 2 * R ^ (1 / 1000 : ℝ) := by
          calc (rhoSqNegOne dn : ℝ) ^ 2 ≤ (Cd * R ^ (1 / 4000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hrho_le 2
            _ = Cd ^ 2 * (R ^ (1 / 4000 : ℝ)) ^ 2 := by ring
            _ = Cd ^ 2 * R ^ (1 / 2000 : ℝ) := by congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hR1])]; norm_num
            _ ≤ Cd ^ 2 * R ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1.le (by norm_num)) (by positivity)
        nlinarith only [hpf_le, hrho_ge1, hsq]
      have hrho_1000 : (rhoSqNegOne dn : ℝ) ≤ Cd * R ^ (1 / 1000 : ℝ) :=
        hrho_le.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1.le (by norm_num)) hCd.le)
      have htri : |r d| ≤ |(∑ w ∈ (oddEvenBall M).filter (fun w => dn ∣ gnorm w),
              vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) -
            ∑ t ∈ Rts, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
              vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs| +
          |(∑ t ∈ Rts, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
              vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) - X2 * ω d| := by
        dsimp only [r]; rw [hAd_eq]; exact abs_sub_le _ _ _
      have hdec_bd : |(∑ w ∈ (oddEvenBall M).filter (fun w => dn ∣ gnorm w),
              vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) -
            ∑ t ∈ Rts, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
              vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs| ≤
          8 * Cd ^ 2 * R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox := by
        calc _ ≤ ((rhoSqNegOne dn : ℝ) + 1) * ((dn.primeFactors.card : ℝ) * (4 * ErrBox)) :=
              hdec.trans (mul_le_mul_of_nonneg_left hbad_sum (by positivity))
          _ = (((rhoSqNegOne dn : ℝ) + 1) * (dn.primeFactors.card : ℝ)) * (4 * ErrBox) := by ring
          _ ≤ (2 * Cd ^ 2 * R ^ (1 / 1000 : ℝ)) * (4 * ErrBox) := mul_le_mul_of_nonneg_right hprod_pf (by positivity)
          _ = (8 * Cd ^ 2 * R ^ (1 / 1000 : ℝ) * ErrBox) * 1 := by ring
          _ ≤ (8 * Cd ^ 2 * R ^ (1 / 1000 : ℝ) * ErrBox) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) :=
              mul_le_mul_of_nonneg_left h2ΔR_ge1 (by positivity)
          _ = _ := by ring
      have hcong_bd : |(∑ t ∈ Rts, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (dn : ℤ) = 0),
            vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) - X2 * ω d| ≤
          (Cd ^ 2 * C2 + Cd * C2) * R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox := by
        have hF_bd : Cd * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) + 1 ≤ (Cd + 1) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) := by
          linarith only [h2ΔR_ge1]
        calc _ ≤ (Cd * R ^ (1 / 1000 : ℝ)) * (C2 * ((Cd + 1) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ)) * ErrBox) :=
              hcong_err.trans (mul_le_mul hrho_1000
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF_bd hC2.le) hErrBox_nn)
                (by positivity) (by positivity))
          _ = _ := by ring
      have hCd1 : 1 ≤ Cd := by simpa using hdiv 1 le_rfl
      have hcoef : 8 * Cd ^ 2 + (Cd ^ 2 * C2 + Cd * C2) ≤ Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20 := by
        have hcc : Cd * C2 ≤ Cd ^ 2 * C2 := mul_le_mul_of_nonneg_right (by nlinarith only [hCd1]) hC2.le
        nlinarith only [hcc, hCd, hC2, sq_nonneg Cd]
      have hfactor_nn : 0 ≤ R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox := by positivity
      calc |r d| ≤ (8 * Cd ^ 2 + (Cd ^ 2 * C2 + Cd * C2)) * (R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox) := by
            linarith only [htri, hdec_bd, hcong_bd,
              show 8 * Cd ^ 2 * R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox +
                (Cd ^ 2 * C2 + Cd * C2) * R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox =
                (8 * Cd ^ 2 + (Cd ^ 2 * C2 + Cd * C2)) * (R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox) by ring]
        _ ≤ (Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20) * (R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox) :=
            mul_le_mul_of_nonneg_right hcoef hfactor_nn
        _ = _ := by ring
  have hrem_bd : |sieveUpperSum r R 1 L| ≤
      (Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20) * R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox := by
    have hRpow : R * R ^ (1 / 1000 : ℝ) = R ^ (1001 / 1000 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one R]
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc |sieveUpperSum r R 1 L|
        ≤ ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < R), |r d| := hrem
      _ ≤ ∑ _d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < R),
            ((Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20) * R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox) :=
          Finset.sum_le_sum hpt
      _ = (((subProds 1 L).filter (fun d => (gnorm d : ℝ) < R)).card : ℝ) *
            ((Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20) * R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ R * ((Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20) * R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox) :=
          mul_le_mul_of_nonneg_right (card_subProds_lt_le z_sieve R hR1.le) (by positivity)
      _ = _ := by
          calc R * ((Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20) * R ^ (1 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox)
              = (Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20) * (R * R ^ (1 / 1000 : ℝ)) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox := by ring
            _ = _ := by rw [hRpow]
  have hC1_le : Cs ≤ Ctot := le_max_left _ _
  have hC2_le : Cd ^ 2 * (2 * C2 + 20) + 20 * Cd + 20 ≤ Ctot := le_max_right _ _
  have hH_nn : 0 ≤ sieveHPlus s := by
    have hs1 : 1 ≤ s := (one_le_div (Real.log_pos (by linarith))).2 (Real.log_le_log (by linarith) hzR)
    exact (sieveHPlus_pos hs1).le
  have hV2_nn : 0 ≤ pairV2 z_sieve Δ := by
    unfold pairV2; refine Finset.prod_nonneg fun p hp => ?_
    have hpr := (Finset.mem_filter.1 hp).2.1; have h4 := (Finset.mem_filter.1 hp).2.2
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hpr.two_le; omega : 5 ≤ p)
    split_ifs
    · have : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · have : 2 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
  have hmain_le : X2 * sieveGPlus ω R L ≤
      X2 * pairV2 z_sieve Δ * (1 + sievePhi s + Ctot * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
    calc X2 * sieveGPlus ω R L
        ≤ X2 * (pairV2 z_sieve Δ * (1 + sievePhi s + Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s)) :=
          mul_le_mul_of_nonneg_left hG_le hX2_nn
      _ = X2 * pairV2 z_sieve Δ * (1 + sievePhi s + Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by ring
      _ ≤ X2 * pairV2 z_sieve Δ * (1 + sievePhi s + Ctot * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hX2_nn hV2_nn)
          have h0 : 0 ≤ (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s :=
            mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hR1.le) _) hH_nn
          nlinarith only [hC1_le, h0]
  have hrem_le : sieveUpperSum r R 1 L ≤ Ctot * R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ (1 / 4000 : ℝ) * ErrBox :=
    (le_abs_self _).trans (hrem_bd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_le (by positivity)) (by positivity)) hErrBox_nn))
  linarith only [hsift, hmain_le, hrem_le]

end

end FouvryIwaniec1997
