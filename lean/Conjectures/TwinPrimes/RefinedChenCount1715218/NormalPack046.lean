import Conjectures.TwinPrimes.RefinedChenCount1715218.NormalPack021
import Conjectures.TwinPrimes.RefinedChenCount1715218.ProfilePack045
import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack028
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows

section PartNormalSeed

noncomputable section
namespace Chen1715.Normal

open Chen1715.Base ChenCore Dyadic2k.RI BuchstabSwitching Filter Finset Real
open TwinSwitch.Sieve (seedLevel smallThreshold largePrimes)
open TwinSwitch.Sieve.Cost (large_spec V_pos)
open scoped Topology

open private TwinSwitch.Sieve.threshold_iff TwinSwitch.Sieve.mul_prime_support
  from Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows

theorem small_iff {X p : ℕ} (hX : 1 < (X:ℝ)) (u : ℝ) :
    p ∈ small X u ↔ (p:ℝ) < (X:ℝ)^u ∧ p.Prime ∧ 2 < p ∧ ¬ p ∣ 2 := by
  have ht := (TwinSwitch.Sieve.threshold_iff (u := u) (M := 1) hX).1
  simp only [small, oddCoprimePrimesUpTo, oddPrimesUpTo, mem_filter, mem_range,
    Nat.lt_succ_iff, ht]
  constructor
  · rintro ⟨⟨hp,h,ho⟩,hnd⟩
    exact ⟨hp,h,lt_of_le_of_ne h.two_le (fun e => hnd (by rw [e])),hnd⟩
  · rintro ⟨hp,h,hl,hnd⟩
    exact ⟨⟨hp,h,h.odd_of_ne_two hl.ne'⟩,hnd⟩

theorem disjoint {X : ℕ} (hX : 1 < (X:ℝ)) (u : ℝ) :
    Disjoint (small X u) (large X u) := by
  rw [disjoint_left]
  exact fun _ hq hp => (not_le.mpr ((small_iff hX u).mp hq).1) (mem_filter.mp hp).2

theorem primes_eq {X : ℕ} {u : ℝ} (hX : 1 < (X:ℝ)) (hu : u ≤ z) :
    small X u ∪ large X u = allPrimes X := by
  ext p
  rw [mem_union,small_iff hX u]
  simp only [large, allPrimes, largePrimes, siftPrimes, mem_filter, mem_range, Nat.lt_ceil, mul_one]
  constructor
  · rintro (h|h)
    · exact ⟨h.1.trans_le (rpow_le_rpow_of_exponent_le hX.le hu),h.2⟩
    · exact h.1
  · intro h
    rcases lt_or_ge (p:ℝ) ((X:ℝ)^u) with hp|hp
    · exact Or.inl ⟨hp,h.2⟩
    · exact Or.inr ⟨h,hp⟩

theorem V_eq {X : ℕ} {u : ℝ} (hX : 1 < (X:ℝ)) (hu : u ≤ z) :
    sieveV chenG (small X u) * sieveV chenG (large X u) = sieveV chenG (allPrimes X) := by
  unfold sieveV
  rw [← prod_union (disjoint hX u),primes_eq hX hu]

theorem large_info (X : ℕ) (u : ℝ) (p : ℕ) (hp : p ∈ large X u) :
    p.Prime ∧ 2 < p := ⟨(large_spec hp).1,(large_spec hp).2.1⟩

theorem large_odd (X : ℕ) (u : ℝ) (p : ℕ) (hp : p ∈ large X u) :
    p.Prime ∧ Odd p :=
  ⟨(large_spec hp).1,(large_spec hp).1.odd_of_ne_two (large_spec hp).2.1.ne'⟩

theorem large_bound {X D : ℕ} (u : ℝ) (hD : (X:ℝ)^z ≤ D) (p : ℕ)
    (hp : p ∈ large X u) : p < D :=
  Nat.cast_lt.mp ((large_spec hp).2.2.trans_le hD)

theorem rosser_support (X D : ℕ) (u : ℝ) (t : Bool) :
    HasPrimeSupport (large X u) (rosserArithmeticWeight (large X u) D t) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (large_odd X u) hn).2.2.2

theorem rosser_range (X D : ℕ) (u : ℝ) (t : Bool) :
    ∀ n, ¬ (Odd n ∧ n ≤ D) → rosserArithmeticWeight (large X u) D t n = 0 := by
  intro n h
  by_contra hn
  have hs := rosserArithmeticWeight_support _ _ _ (large_odd X u) hn
  exact h ⟨hs.2.1,hs.2.2.1.le⟩

structure SeedPair (e u : ℝ) (X U : ℕ) (l h : ArithmeticFunction ℝ) : Prop where
  low : Seed u X U l
  high : Seed u X U h
  point : ∀ m, m ≠ 0 → divisorSum l m ≤ sieveSetIndicator (small X u) m ∧
    sieveSetIndicator (small X u) m ≤ divisorSum h m
  lowV : sieveV chenG (small X u) * (1 - e * exp e) ≤ oddTotientMass U l
  highV : oddTotientMass U h ≤ sieveV chenG (small X u) * exp e
  main : sieveV chenG (small X u) ≤ oddTotientMass U h
  order : oddTotientMass U l ≤ oddTotientMass U h

theorem seed_pair {e : ℝ} (he : 0 < e) :
    ∃ M : ℕ, 0 < M ∧ ∀ u : ℝ, 0 < u → ∀ᶠ X : ℕ in atTop,
      ∃ l h : ArithmeticFunction ℝ, SeedPair e u X (seedLevel X M u) l h := by
  obtain ⟨M,hM,hseed⟩ := exists_smallPrime_coprime_sieve_weights e he
  refine ⟨M,hM,?_⟩
  intro u hu
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    ((tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (2:ℝ))] with X hX huX
  change 1 < (X:ℝ) at hX
  have hzt := TwinSwitch.Sieve.threshold_iff (u := u) (M := M) hX
  have hz : 2 ≤ smallThreshold X u := (hzt.1 _).mpr (by simpa using huX)
  obtain ⟨l,h,hr,hb,hs,_,hp,hL,hU,hv,ho⟩ := hseed 2 _ _ hz hzt.2
  have hV : (∏ p ∈ small X u, (1 - 1 / ((p:ℝ) - 1))) = sieveV chenG (small X u) := by
    refine prod_congr rfl ?_
    intro p hp
    rw [chenG,ite_eq_left ((small_iff hX u).mp hp).2.2.1]
  refine ⟨l,h,⟨fun n hn => (hr n hn).1,fun n => (hb n).1,?_⟩,
    ⟨fun n hn => (hr n hn).2,fun n => (hb n).2,?_⟩,hp,?_,?_,?_,ho⟩
  · exact fun n hn p hnp => by_contra fun hm => hn (hs n p hnp hm).1
  · exact fun n hn p hnp => by_contra fun hm => hn (hs n p hnp hm).2
  · rw [← hV]; exact hL
  · rw [← hV]; exact hU
  · rw [← hV]; exact hv

theorem combined_support {u : ℝ} {X U : ℕ} {seed largeW : ArithmeticFunction ℝ}
    (hX : 1 < (X:ℝ)) (hu : u ≤ z) (hs : Seed u X U seed)
    (hw : HasPrimeSupport (large X u) largeW) :
    HasPrimeSupport (allPrimes X) (seed * largeW) := by
  rw [← primes_eq hX hu]
  exact TwinSwitch.Sieve.mul_prime_support hs.support hw

end Chen1715.Normal
end

end PartNormalSeed

section PartNormalExpand

noncomputable section
namespace Chen1715.Normal

open Chen1715.Base ChenCore Dyadic2k.RI BuchstabSwitching Finset Real

theorem logWeight_nonneg (p : ℕ) : 0 ≤ Prime.logPrimeWeight p := by
  unfold Prime.logPrimeWeight
  split
  · next h => exact log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

theorem divisor_odd {D m : ℕ} {w : ArithmeticFunction ℝ}
    (hw : ∀ n, ¬ (Odd n ∧ n ≤ D) → w n = 0) (hm : m ≠ 0) :
    divisorSum w m = ∑ d ∈ oddModuli D, if d ∣ m then w d else 0 := by
  rw [← sum_filter]
  symm
  apply sum_subset
  · exact fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hm⟩
  · intro d hd hn
    apply hw
    rintro ⟨ho,hD⟩
    exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd,hD⟩,ho⟩,(Nat.mem_divisors.mp hd).1⟩)

def direct (X : ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ range (X+1), Prime.logPrimeWeight n * divisorSum w (n+2)

theorem direct_expand (X D : ℕ) {w : ArithmeticFunction ℝ}
    (hw : ∀ n, ¬ (Odd n ∧ n ≤ D) → w n = 0) :
    direct X w = (X:ℝ) * oddTotientMass D w +
        ∑ d ∈ oddModuli D, w d * Prime.logError X d := by
  have hsum : direct X w = ∑ d ∈ oddModuli D, w d * Prime.logMass X d := by
    unfold direct
    have he (n : ℕ) := divisor_odd hw (show n+2 ≠ 0 by omega)
    simp_rw [he,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [Prime.logMass,sum_filter,mul_sum]
    apply sum_congr rfl
    intro n _
    split <;> ring
  rw [hsum,oddTotientMass,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  unfold Prime.logError
  ring

def markedDirect (X : ℕ) (R : Finset ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ range (X+1), Prime.logPrimeWeight n *
    ∑ r ∈ R, if r ∣ n+2 then divisorSum w (n+2) else 0

theorem marked_expand (X D : ℕ) (R : Finset ℕ) {w : ArithmeticFunction ℝ}
    (hw : ∀ n, ¬ (Odd n ∧ n ≤ D) → w n = 0)
    (hc : ∀ r ∈ R, ∀ d, w d ≠ 0 → r.Coprime d) :
    markedDirect X R w =
      (X:ℝ) * (∑ r ∈ R, (r.totient:ℝ)⁻¹) * oddTotientMass D w +
      ∑ q ∈ Prime.productModuli R (oddModuli D),
        Prime.markCoefficient R (oddModuli D) w q * Prime.logError X q := by
  have hsum : markedDirect X R w =
      ∑ r ∈ R, ∑ d ∈ oddModuli D, w d * Prime.logMass X (r*d) := by
    have hs (n r : ℕ) :
        (if r ∣ n+2 then divisorSum w (n+2) else 0) =
        ∑ d ∈ oddModuli D, if r ∣ n+2 ∧ d ∣ n+2 then w d else 0 := by
      by_cases h : r ∣ n+2
      · simpa only [h,ite_true,true_and] using divisor_odd hw (show n+2 ≠ 0 by omega)
      · simp [h]
    unfold markedDirect
    simp_rw [hs,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r hr
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [Prime.logMass,sum_filter,mul_sum]
    apply sum_congr rfl
    intro n _
    by_cases hd : w d = 0
    · simp [hd]
    have hiff : r*d ∣ n+2 ↔ r ∣ n+2 ∧ d ∣ n+2 :=
      ⟨fun h => ⟨(dvd_mul_right r d).trans h,(dvd_mul_left d r).trans h⟩,
        fun h => (hc r hr d hd).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [← hiff]
    split <;> ring
  rw [hsum,Prime.sum_markCoefficient,mul_sum,sum_mul,oddTotientMass,← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  by_cases hd : w d = 0
  · simp [hd]
  rw [Prime.logError,Nat.totient_mul (hc r hr d hd),Nat.cast_mul]
  ring

theorem mark_coprime {X r : ℕ} {w : ArithmeticFunction ℝ} (hr : r ∈ marks X)
    (hw : HasPrimeSupport (allPrimes X) w) (d : ℕ) (hd : w d ≠ 0) :
    r.Coprime d := by
  have hp := (mem_filter.mp (mem_filter.mp hr).1).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hrd
  have hr' := hw d hd (Nat.mem_primeFactors.mpr ⟨hp,hrd,fun he => hd (by simp [he])⟩)
  have hrlt : (r:ℝ) < (X:ℝ)^z := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr').1)
  exact hrlt.not_ge (mem_filter.mp hr).2

end Chen1715.Normal
end

end PartNormalExpand
