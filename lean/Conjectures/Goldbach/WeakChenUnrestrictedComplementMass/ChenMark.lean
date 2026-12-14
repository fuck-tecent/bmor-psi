import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenMarkDefs
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Sieve

/- Adapted from Goldbach-Proofs, Apache-2.0,
PortWangSieveS7ThirdBandSingleMarkUpper/Mark.lean, in turn based on
PortWangSieveS4S5S6SingleMarkUpperPremises/Selection.lean.
Support, coprimality and the pointwise comparison are made uniform
for every roughness exponent below the marked interval. -/
noncomputable section
namespace ChenMass
open Finset Filter WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt_nonneg)

namespace Ordinary

variable {N k q : ℕ} {z x y d η : ℝ} {seed : ArithmeticFunction ℝ}

theorem mark_support : Supported ⌊(N:ℝ)^y⌋₊ (markWeight N x y) := by
  intro p hp
  by_contra h
  have hm := mem_marks.mp (markWeight_mem h)
  exact hp ⟨hm.2.2.1,Nat.le_floor hm.2.2.2.2.2.le⟩

theorem mark_mass (N : ℕ) (x y : ℝ) :
    oddTotientMass ⌊(N:ℝ)^y⌋₊ (markWeight N x y) = ∑ q ∈ marks N x y, phiWeight q := by
  unfold oddTotientMass
  trans ∑ q ∈ marks N x y, markWeight N x y q / (q.totient : ℝ)
  · symm
    apply sum_subset
    · intro p hp
      obtain ⟨_,hpr,ho,_,_,hu⟩ := mem_marks.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,Nat.le_floor hu.le⟩,ho⟩
    intro p _ hp
    rw [markWeight_apply,ite_eq_right hp,zero_div]
  refine sum_congr rfl (fun q hq => ?_)
  have hpr := (mem_marks.mp hq).2.1
  rw [markWeight_apply,ite_eq_left hq,Nat.totient_prime hpr,
    Nat.cast_sub hpr.pos,Nat.cast_one,phiWeight]

theorem mark_sum_nonneg (N : ℕ) (x y : ℝ) : 0 ≤ ∑ q ∈ marks N x y, phiWeight q := by
  refine sum_nonneg fun q hq => ?_
  have h := mem_marks.mp hq
  exact (phiWeight_bounds (h.2.1.odd_iff.mp h.2.2.1)).1

theorem upper_budget (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ d)
    (h : y+d ≤ 56495/100000) :
    ⌊(N:ℝ)^y⌋₊ * (smallLevel N * ⌊(N:ℝ)^d⌋₊) ≤ ChenMass.totalLevel k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hg (r : ℝ) (hr : 0 ≤ r) : (⌊(N:ℝ)^r⌋₊ : ℝ) ≤ ((2^k:ℕ):ℝ)^r :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr)
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul]
  refine le_trans (mul_le_mul (hg _ hy)
    (mul_le_mul (hg _ (by norm_num : (0:ℝ) ≤ 1/100000)) (hg _ hz)
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add h0, ← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [h])

theorem tail_support (hs : Seed η N seed) (d : ℝ) :
    Supported (smallLevel N * ⌊(N:ℝ)^d⌋₊)
      (seed * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) :=
  oddSupport_convolution le_rfl hs.support
    (rosser_support (fun _ h => band_info h) le_rfl)

theorem upper_support (hs : Seed η N seed) (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ d)
    (h : y+d ≤ 56495/100000) :
    Supported (ChenMass.totalLevel k) (upperWeight η z x y d N seed) :=
  oddSupport_convolution (upper_budget hu hy hz h) mark_support (tail_support (z := z) hs d)

theorem rosser_large_prime (η z : ℝ) (N D : ℕ) :
    HasPrimeSupport (band η z N) (rosserArithmeticWeight (band η z N) D true) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ h => band_info h) hn).2.2.2

theorem upper_inner_prime (hs : Seed η N seed) (hη : η ≤ z) (hN : 1 ≤ N) (D : ℕ) :
    HasPrimeSupport (primeSet z N)
      (seed * rosserArithmeticWeight (band η z N) D true) := by
  rw [← band_union hN hη]
  exact prime_support_mul (prime_support_le hs.prime subset_union_left)
    (prime_support_le (rosser_large_prime η z N D) subset_union_right)

theorem mark_prime_coprime (hN : 1 < N) (hx : z < x) (hm : q ∈ marks N x y)
    {f : ArithmeticFunction ℝ} (hf : HasPrimeSupport (primeSet z N) f)
    {r : ℕ} (hr : f r ≠ 0) : q.Coprime r := by
  have hp := (mem_marks.mp hm).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hs := hf _ hr (Nat.mem_primeFactors.mpr ⟨hp,hd,fun h => hr (by simp [h])⟩)
  exact (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN : (1:ℝ) < N) hx).not_ge
    ((mem_marks.mp hm).2.2.2.2.1.trans (primeSet_mem.mp hs).2.2.2)

theorem mass_identity (hs : Seed η N seed) (hη : η ≤ z) (hN : 1 < N)
    (hu : N ≤ 2^k) (hx : z < x) (hy : 0 ≤ y) (hz : 0 ≤ d)
    (h : y+d ≤ 56495/100000) :
    oddTotientMass (ChenMass.totalLevel k) (upperWeight η z x y d N seed) =
      (∑ q ∈ marks N x y, phiWeight q) *
        (oddTotientMass (smallLevel N) seed *
          oddTotientMass ⌊(N:ℝ)^d⌋₊ (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)) := by
  rw [upperWeight, oddTotientMass_convolution (upper_budget hu hy hz h)
    mark_support (tail_support (z := z) hs d)
    (fun _ _ hq hr => mark_prime_coprime hN hx (markWeight_mem hq)
      (upper_inner_prime hs hη hN.le _) hr),
    mark_mass, oddTotientMass_convolution (g := rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)
      le_rfl hs.support
      (rosser_support (fun _ h => band_info h) le_rfl)
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η z N)
        hs.prime (rosser_large_prime η z N _))]

end Ordinary

namespace Point

variable {η e z x y d : ℝ} {N k : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem sieve_nn (Q : Finset ℕ) (m : ℕ) : 0 ≤ sieveSetIndicator Q m := by
  unfold sieveSetIndicator
  split <;> norm_num

theorem target_le (hN : 1 < N) (hη : η ≤ z) (hs : SeedPair η e N aL aU)
    (hx : z < x) {f : ArithmeticFunction ℝ} (hf : HasPrimeSupport (band η z N) f)
    (hu : ∀ m : ℕ, m ≠ 0 → sieveSetIndicator (band η z N) m ≤ divisorSum f m) :
    targetSum N z x y ≤ FIGold.upperSum N (markWeight N x y * (aU*f)) := by
  have hp : HasPrimeSupport (primeSet z N) (aU*f) := by
    rw [← band_union hN.le hη]
    exact prime_support_mul (prime_support_le hs.upper.prime subset_union_left)
      (prime_support_le hf subset_union_right)
  have hzero : HasPrimeSupport (band η z N) 0 := fun _ h => False.elim (h rfl)
  unfold targetSum FIGold.upperSum
  refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
  have hm : N-n ≠ 0 := Nat.sub_ne_zero_of_lt (mem_Ico.mp (mem_filter.mp hn).1).2
  have hg : 0 ≤ divisorSum (markWeight N x y) (N-n) :=
    sum_nonneg fun q _ => by rw [markWeight_apply]; split <;> norm_num
  rw [divisorSum_convolution_of_coprime (f := markWeight N x y) (g := aU*f)
    (fun _ _ hq hr => Ordinary.mark_prime_coprime hN hx (markWeight_mem hq) hp hr) hm]
  apply mul_le_mul_of_nonneg_left _ hg
  have hz : divisorSum (0 : ArithmeticFunction ℝ) (N-n) ≤ sieveSetIndicator (band η z N) (N-n) :=
    by simpa [divisorSum] using sieve_nn (band η z N) (N-n)
  have ht := (presievedRosser_pointwise (band_disjoint η z N) aL aU 0 f
    hs.lower.prime hs.upper.prime hzero hf hm (hs.pointwise _ hm) ⟨hz,hu _ hm⟩).2
  rw [band_union hN.le hη] at ht
  exact ht

theorem ordinary (hN : 1 < N) (hη : η ≤ z) (hs : SeedPair η e N aL aU)
    (hx : z < x) (hD : 1 < ⌊(N:ℝ)^d⌋₊) (hcut : ∀ p ∈ band η z N, p < ⌊(N:ℝ)^d⌋₊) :
    targetSum N z x y ≤ FIGold.upperSum N (upperWeight η z x y d N aU) :=
  target_le hN hη hs hx (Ordinary.rosser_large_prime η z N _)
    (fun _ hm => (rosser_divisor_sum_sandwich _ _ hm
      (fun _ h => (band_info h).1) hcut hD).2)

theorem level_ready {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∀ᶠ N : ℕ in atTop, ∀ η z : ℝ, b ≤ z →
      1 < ⌊(N:ℝ)^z⌋₊ ∧ ∀ p ∈ band η a N, p < ⌊(N:ℝ)^z⌋₊ := by
  filter_upwards [cut_level ha zero_lt_one (by simpa using hb : a*1 < b),
    (floor_power_tendsto (ha.trans_lt hb)).eventually_ge_atTop 2,
    eventually_gt_atTop 1] with N hcut h2 hN η z hz
  rw [div_one,Real.rpow_one] at hcut
  have hl := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN.le : (1:ℝ) ≤ N) hz)
  exact ⟨h2.trans hl,fun p hp => lt_of_lt_of_le
    ((Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)) hl⟩

end Point

end ChenMass
end
