import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Price
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MainTerm

/- Marked prime comparison and mass identity adapted from
PortWangSieveS4S5S6SingleMarkUpperPremises.Selection (Goldbach-Proofs,
Apache-2.0). Only the unpruned upper sieve is required for S7. -/
section

/-! The marked factor lies in a half-open interval of powers. -/
noncomputable section
namespace WangS7
open Finset WangSieve

def marks (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b

def markWeight (N : ℕ) (a b : ℝ) : ArithmeticFunction ℝ :=
  ∑ q ∈ marks N a b, mark q

def totalLevel (k : ℕ) := ⌊((2^k:ℕ):ℝ) ^ (565/1000:ℝ)⌋₊

variable {N q : ℕ} {a b : ℝ}

theorem mem_marks : q ∈ marks N a b ↔ q ≤ N ∧ q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b := by
  simp only [marks,mem_filter,mem_range,Nat.lt_succ_iff]

theorem markWeight_apply (N : ℕ) (a b : ℝ) (r : ℕ) :
    markWeight N a b r = if r ∈ marks N a b then 1 else 0 := by
  rw [markWeight,arith_sum_apply]
  by_cases h : r ∈ marks N a b
  · have h₀ := (mem_marks.mp h).2.1.ne_zero
    simp [mark_apply,h₀,h]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun q hq => by
      rw [mark_apply,ite_eq_right]
      exact fun he => h (he.1.symm ▸ hq)

theorem markWeight_bound (N : ℕ) (a b : ℝ) (r : ℕ) : |markWeight N a b r| ≤ 1 := by
  rw [markWeight_apply]
  split <;> norm_num

theorem markWeight_mem (h : markWeight N a b q ≠ 0) : q ∈ marks N a b := by
  by_contra hn
  exact h (by rw [markWeight_apply,ite_eq_right hn])

end WangS7

end
end
section

/-! The ordinary term is kept separate from the exceptional corrections. -/
noncomputable section
namespace WangS7
open WangSieve Dyadic2k.RI

def upperWeight (η a b d : ℝ) (N : ℕ) (seed : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  markWeight N a b * (seed * rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^d⌋₊ true)

end WangS7

end
end

section

/-!
The marked prime is larger than every sieve prime. Hence the three
totient masses multiply without a diagonal or a coprimality loss.
-/
noncomputable section
namespace WangS7.Ordinary
open Finset WangSieve Dyadic2k.RI

variable {N k q : ℕ} {x y z η : ℝ} {seed : ArithmeticFunction ℝ}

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

theorem upper_budget (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 56495/100000) :
    ⌊(N:ℝ)^y⌋₊ * (smallLevel N * ⌊(N:ℝ)^z⌋₊) ≤ WangS7.totalLevel k := by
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

theorem tail_support (hs : Seed η N seed) (z : ℝ) :
    Supported (smallLevel N * ⌊(N:ℝ)^z⌋₊)
      (seed * rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true) :=
  oddSupport_convolution le_rfl hs.support
    (rosser_support (fun _ h => band_info h) le_rfl)

theorem upper_support (hs : Seed η N seed) (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 56495/100000) :
    Supported (WangS7.totalLevel k) (upperWeight η x y z N seed) :=
  oddSupport_convolution (upper_budget hu hy hz h) mark_support (tail_support hs z)

theorem rosser_large_prime (η : ℝ) (N D : ℕ) :
    HasPrimeSupport (largeQ η N) (rosserArithmeticWeight (largeQ η N) D true) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ h => band_info h) hn).2.2.2

theorem upper_inner_prime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N) (D : ℕ) :
    HasPrimeSupport (primeSet (9/100) N)
      (seed * rosserArithmeticWeight (largeQ η N) D true) := by
  rw [← band_union hN hη]
  exact prime_support_mul (prime_support_le hs.prime subset_union_left)
    (prime_support_le (rosser_large_prime η N D) subset_union_right)

theorem mark_prime_coprime (hN : 1 < N) (hx : 9/100 < x) (hm : q ∈ marks N x y)
    {f : ArithmeticFunction ℝ} (hf : HasPrimeSupport (primeSet (9/100) N) f)
    {r : ℕ} (hr : f r ≠ 0) : q.Coprime r := by
  have hp := (mem_marks.mp hm).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hs := hf _ hr (Nat.mem_primeFactors.mpr ⟨hp,hd,fun h => hr (by simp [h])⟩)
  exact (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN : (1:ℝ) < N) hx).not_ge
    ((mem_marks.mp hm).2.2.2.2.1.trans (primeSet_mem.mp hs).2.2.2)

theorem mass_identity (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 < N)
    (hu : N ≤ 2^k) (hx : 9/100 < x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 56495/100000) :
    oddTotientMass (WangS7.totalLevel k) (upperWeight η x y z N seed) =
      (∑ q ∈ marks N x y, phiWeight q) *
        (oddTotientMass (smallLevel N) seed *
          oddTotientMass ⌊(N:ℝ)^z⌋₊ (rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true)) := by
  rw [upperWeight, oddTotientMass_convolution (upper_budget hu hy hz h)
    mark_support (tail_support hs z)
    (fun _ _ hq hr => mark_prime_coprime hN hx (markWeight_mem hq)
      (upper_inner_prime hs hη hN.le _) hr),
    mark_mass, oddTotientMass_convolution (g := rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true)
      le_rfl hs.support
      (rosser_support (fun _ h => band_info h) le_rfl)
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η (9/100) N)
        hs.prime (rosser_large_prime η N _))]

end WangS7.Ordinary

end
end

section

/-! The three marked odd von Mangoldt sums used in the upper bound. -/
noncomputable section
namespace WangS7
open Finset Filter WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt)

def targetSum (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ Ico 1 N with Odd n, vonMangoldt n *
    (divisorSum (markWeight N x y) (N-n) * sieveSetIndicator (primeSet (9/100) N) (N-n))


theorem a_step (j : ℕ) : b j - a j = 587/2000000 := by unfold a b; ring

theorem targetSum_add {N : ℕ} (hN : 1 ≤ N) {x y z : ℝ} (h : x ≤ y) (h' : y ≤ z) :
    targetSum N x z = targetSum N x y + targetSum N y z := by
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hx := Real.rpow_le_rpow_of_exponent_le h1 h
  have hy := Real.rpow_le_rpow_of_exponent_le h1 h'
  have hw (q : ℕ) :
      markWeight N x z q = markWeight N x y q + markWeight N y z q := by
    simp only [markWeight_apply,mem_marks]
    by_cases hp : q ≤ N ∧ q.Prime ∧ Odd q ∧ ¬ q ∣ N
    · obtain ⟨hq,hp,ho,hd⟩ := hp
      simp only [hq,hp,ho,hd,not_false_eq_true,true_and]
      split_ifs <;> norm_num <;> grind
    · have hn (r s : ℝ) : ¬(q ≤ N ∧ q.Prime ∧ Odd q ∧ ¬q ∣ N ∧
          (N:ℝ)^r ≤ q ∧ (q:ℝ) < (N:ℝ)^s) := by tauto
      simp only [ite_eq_right (hn _ _),add_zero]
  unfold targetSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold divisorSum
  simp only [hw,sum_add_distrib,add_mul,mul_add]

theorem targetSum_initial {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    targetSum N (a 0) (a r) = ∑ j ∈ range r, targetSum N (a j) (b j) := by
  induction r with
  | zero =>
    have hz (q : ℕ) : markWeight N (a 0) (a 0) q = 0 := by
      rw [markWeight_apply,ite_eq_right]
      intro h
      have ht := (mem_marks.mp h).2.2.2.2
      exact not_lt_of_ge ht.1 ht.2
    simp [targetSum,divisorSum,hz]
  | succ r ih =>
    have hx : a 0 ≤ a r := by unfold a; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    have hy : a r ≤ b r := by linarith only [a_step r]
    rw [sum_range_succ,← ih,← b_next, targetSum_add hN hx hy]

theorem targetSum_grid (N : ℕ) :
    targetSum N (25/128) (29/125) = ∑ j ∈ range 125, targetSum N (a j) (b j) := by
  by_cases hN : 1 ≤ N
  · rw [← a_zero,← a_end]
    exact targetSum_initial hN 125
  · have hn : N = 0 := by omega
    simp [targetSum,hn]

end WangS7

end
end
section

/-! Multiply the pointwise upper sieve by its independent seed and then
by the mark. The two later bands do not require a deleted initial segment. -/

noncomputable section
namespace WangS7
open Finset Filter WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt_nonneg)

namespace Point

variable {η e x y z : ℝ} {N k : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem sieve_nn (Q : Finset ℕ) (m : ℕ) : 0 ≤ sieveSetIndicator Q m := by
  unfold sieveSetIndicator
  split <;> norm_num

theorem target_le (hN : 1 < N) (hη : η ≤ 9/100) (hs : SeedPair η e N aL aU)
    (hx : 9/100 < x) {f : ArithmeticFunction ℝ} (hf : HasPrimeSupport (largeQ η N) f)
    (hu : ∀ m : ℕ, m ≠ 0 → sieveSetIndicator (largeQ η N) m ≤ divisorSum f m) :
    targetSum N x y ≤ FIGold.upperSum N (markWeight N x y * (aU*f)) := by
  have hp : HasPrimeSupport (primeSet (9/100) N) (aU*f) := by
    rw [← band_union hN.le hη]
    exact prime_support_mul (prime_support_le hs.upper.prime subset_union_left)
      (prime_support_le hf subset_union_right)
  have hzero : HasPrimeSupport (largeQ η N) 0 := fun _ h => False.elim (h rfl)
  unfold targetSum FIGold.upperSum
  refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
  have hm : N-n ≠ 0 := Nat.sub_ne_zero_of_lt (mem_Ico.mp (mem_filter.mp hn).1).2
  have hg : 0 ≤ divisorSum (markWeight N x y) (N-n) :=
    sum_nonneg fun q _ => by rw [markWeight_apply]; split <;> norm_num
  rw [divisorSum_convolution_of_coprime (f := markWeight N x y) (g := aU*f)
    (fun _ _ hq hr => Ordinary.mark_prime_coprime hN hx (markWeight_mem hq) hp hr) hm]
  apply mul_le_mul_of_nonneg_left _ hg
  have hz : divisorSum (0 : ArithmeticFunction ℝ) (N-n) ≤ sieveSetIndicator (largeQ η N) (N-n) :=
    by simpa [divisorSum] using sieve_nn (largeQ η N) (N-n)
  have ht := (presievedRosser_pointwise (band_disjoint η (9/100) N) aL aU 0 f
    hs.lower.prime hs.upper.prime hzero hf hm (hs.pointwise _ hm) ⟨hz,hu _ hm⟩).2
  rw [band_union hN.le hη] at ht
  exact ht

theorem ordinary (hN : 1 < N) (hη : η ≤ 9/100) (hs : SeedPair η e N aL aU)
    (hx : 9/100 < x) (hD : 1 < ⌊(N:ℝ)^z⌋₊) (hcut : ∀ p ∈ largeQ η N, p < ⌊(N:ℝ)^z⌋₊) :
    targetSum N x y ≤ FIGold.upperSum N (upperWeight η x y z N aU) :=
  target_le hN hη hs hx (Ordinary.rosser_large_prime η N _)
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

end WangS7
end
end
section

/-! Relate the exact count in the question to the odd von Mangoldt sum.
A prime at the upper edge of the small-prime sieve would divide N.
Every larger band contributes at most six distinct prime divisors. -/

noncomputable section
namespace WangS7.Compare
open Finset WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

def interval (N m : ℕ) (x y : ℝ) : Finset ℕ :=
  m.primeFactors.filter (fun (q : ℕ) => (N:ℝ)^x ≤ q ∧ (q:ℝ) < (N:ℝ)^y)

def score (N p : ℕ) (x y : ℝ) : ℝ :=
  if p ∈ primeInputs N ∧ hasSurvived N (N-p) then ((interval N (N-p) x y).card:ℝ) else 0

def source (N n : ℕ) (x y : ℝ) : ℝ :=
  vonMangoldt n * (divisorSum (markWeight N x y) (N-n) *
    sieveSetIndicator (primeSet (9/100) N) (N-n))

def exponent : ℝ := 999999/1000000

variable {N p q n : ℕ} {x y : ℝ}

theorem endpoint (hp : q.Prime) (hd : ¬ q ∣ N) (hq : (q:ℝ) ≤ (N:ℝ)^(9/100:ℝ)) :
    (q:ℝ) < (N:ℝ)^(9/100:ℝ) := by
  refine lt_of_le_of_ne hq fun h => hd (hp.dvd_of_dvd_pow (n := 9) ?_)
  have he : (q:ℝ)^100 = (N:ℝ)^9 := by
    rw [h, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hn : q^100 = N^9 := by exact_mod_cast he
  rw [← hn]
  exact dvd_pow_self _ (by decide)

theorem survives (hN : 1 < N) (h : hasSurvived N (N-p)) :
    sieveSetIndicator (primeSet (9/100) N) (N-p) = 1 := by
  rw [sieveSetIndicator,ite_eq_left]
  intro q hq
  obtain ⟨hp,ho,hd,hu⟩ := primeSet_mem.mp hq
  have hn : q ≤ N := by
    have hh : (N:ℝ)^(9/100:ℝ) ≤ N :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le : (1:ℝ) ≤ N)
        (by norm_num : (9/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact_mod_cast hu.trans hh
  have h2 : 2 < q := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  exact h q (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,h2,hd⟩) (endpoint hp hd hu)

theorem odd_prime (he : Even N) (hp : p.Prime) (hd : ¬ p ∣ N) : Odd p := by
  apply hp.odd_of_ne_two
  intro h
  rw [h] at hd
  exact hd (even_iff_two_dvd.mp he)

theorem divisor_lower (he : Even N) (hp : p ∈ primeInputs N) :
    ((interval N (N-p) x y).card:ℝ) ≤ divisorSum (markWeight N x y) (N-p) := by
  obtain ⟨hp',hpr,hd⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hp'
  have hs : interval N (N-p) x y ⊆ (N-p).divisors := by
    intro q hq
    obtain ⟨_,hdiv,h0⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
    exact Nat.mem_divisors.mpr ⟨hdiv,h0⟩
  calc
    _ = ∑ _q ∈ interval N (N-p) x y, (1:ℝ) := by simp
    _ = ∑ q ∈ interval N (N-p) x y, markWeight N x y q := by
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨hm,hx,hy⟩ := mem_filter.mp hq
      obtain ⟨hpr',hdiv,h0⟩ := Nat.mem_primeFactors.mp hm
      have hn : ¬ q ∣ N := by
        intro h
        have hs := Nat.dvd_sub h hdiv
        rw [Nat.sub_sub_self hlt.le] at hs
        have heq := (Nat.prime_dvd_prime_iff_eq hpr' hpr).mp hs
        exact hd (heq ▸ h)
      have hqN := (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdiv).trans (Nat.sub_le _ _)
      rw [markWeight_apply,ite_eq_left (mem_marks.mpr
        ⟨hqN,hpr',odd_prime he hpr' hn,hn,hx,hy⟩)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun q _ _ => by
      rw [markWeight_apply]; split <;> norm_num

theorem card_bound (hN : 1 < N) (hp : p < N) (hx : 25/128 ≤ x) :
    (interval N (N-p) x y).card ≤ 6 := by
  let S := interval N (N-p) x y
  have hs : S ⊆ (N-p).primeFactors := filter_subset _ _
  have hd : S.prod id ∣ N-p :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  have hu : S.prod id ≤ N := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hd).trans (Nat.sub_le _ _)
  have h1 : (1:ℝ) < N := by exact_mod_cast hN
  have h0 := zero_lt_one.trans h1
  have he : (N:ℝ)^(x*(S.card:ℝ)) ≤ N := by
    rw [Real.rpow_mul_natCast h0.le,← prod_const]
    refine le_trans (prod_le_prod₀ (fun _ _ => by positivity)
      (fun q hq => (mem_filter.mp hq).2.1)) ?_
    rw [← Nat.cast_prod]
    exact_mod_cast hu
  have hle : x*(S.card:ℝ) ≤ 1 := by
    by_contra! hh
    exact not_lt_of_ge he ((Real.rpow_one (N:ℝ)).symm.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt h1 hh))
  by_contra! h
  have hh : (7:ℝ) ≤ S.card := by exact_mod_cast (show 7 ≤ S.card from h)
  linarith only [hle,mul_le_mul hx hh (by norm_num) (by linarith : 0 ≤ x)]

theorem source_nn (N n : ℕ) (x y : ℝ) : 0 ≤ source N n x y := by
  refine mul_nonneg vonMangoldt_nonneg (mul_nonneg ?_ ?_)
  · exact sum_nonneg fun q _ => by rw [markWeight_apply]; split <;> norm_num
  · unfold sieveSetIndicator; split <;> norm_num

theorem single (hN : 1 < N) (he : Even N) (hp : p ∈ range N) (hx : 25/128 ≤ x) :
    exponent * Real.log N * score N p x y ≤
      (if p ∈ (Ico 1 N).filter Odd then source N p x y else 0) +
      if (p:ℝ) ≤ (N:ℝ)^exponent then exponent * Real.log N * 6 else 0 := by
  have hm : 0 ≤ exponent * Real.log N :=
    mul_nonneg (by norm_num [exponent]) (Real.log_natCast_nonneg _)
  have ht : 0 ≤ if p ∈ (Ico 1 N).filter Odd then source N p x y else 0 :=
    by split; exact source_nn _ _ _ _; exact le_rfl
  have hs : 0 ≤ if (p:ℝ) ≤ (N:ℝ)^exponent then exponent * Real.log N * 6 else 0 :=
    by split; exact mul_nonneg hm (by norm_num); exact le_rfl
  unfold score
  split
  next h =>
    by_cases hsmall : (p:ℝ) ≤ (N:ℝ)^exponent
    · rw [ite_eq_left hsmall]
      exact le_add_of_nonneg_of_le ht (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (card_bound (y := y) hN (mem_range.mp hp) hx)) hm)
    obtain ⟨_,hpr,hd⟩ := mem_filter.mp h.1
    have hm' : p ∈ (Ico 1 N).filter Odd :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hpr.pos,mem_range.mp hp⟩,odd_prime he hpr hd⟩
    rw [ite_eq_left hm',ite_eq_right hsmall,add_zero,source,
      vonMangoldt_apply_prime hpr,survives hN h.2,mul_one]
    have h0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hl : exponent * Real.log N ≤ Real.log p := by
      rw [← Real.log_rpow h0]
      exact Real.log_le_log (by positivity) (le_of_not_ge hsmall)
    exact mul_le_mul hl (divisor_lower he h.1) (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  next => rw [mul_zero]; exact add_nonneg ht hs

end WangS7.Compare

end
end

section

/-! The cutoff for discarding the very small input primes is
N^(999999/1000000). This keeps enough slack in each of the three bounds. -/

noncomputable section
namespace WangS7
open Finset Filter WangSieve
open scoped Classical

namespace Compare

def smallCost (N : ℕ) :=
  2*(N:ℝ)^exponent * (exponent * Real.log N * 6)

theorem small_bound {N : ℕ} (hN : 1 < N) :
    (∑ p ∈ range N, if (p:ℝ) ≤ (N:ℝ)^exponent then exponent * Real.log N * 6 else 0)
      ≤ smallCost N := by
  let S : Finset ℕ := (range N).filter fun (p : ℕ) => (p:ℝ) ≤ (N:ℝ)^exponent
  have hsub : S ⊆ range (⌊(N:ℝ)^exponent⌋₊+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hp).2))
  have h1 : (1:ℝ) ≤ (N:ℝ)^exponent :=
    Real.one_le_rpow (by exact_mod_cast hN.le) (by norm_num [exponent])
  have hc : (S.card:ℝ) ≤ 2 * (N:ℝ)^exponent := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
    rw [card_range,Nat.cast_add,Nat.cast_one] at h
    linarith only [h,h1,Nat.floor_le (by positivity : (0:ℝ) ≤ (N:ℝ)^exponent)]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have he : 0 < exponent := by norm_num [exponent]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem compare_sum {N : ℕ} (hN : 1 < N) (he : Even N) {x y : ℝ} (hx : 25/128 ≤ x) :
    exponent * Real.log N * (∑ p ∈ range N, score N p x y) ≤
      targetSum N x y + smallCost N := by
  have hs := sum_le_sum (s := range N) (fun p hp => single (y := y) hN he hp hx)
  rw [← mul_sum,sum_add_distrib] at hs
  refine hs.trans (add_le_add ?_ (small_bound hN))
  have hsub : (Ico 1 N).filter Odd ⊆ range N :=
    fun _ h => mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  exact le_rfl

theorem cost_small :
    ∀ᶠ N : ℕ in atTop, smallCost N ≤ 1/100000 * base N := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0:ℝ) < 1/1000000)).bound (by norm_num : (0:ℝ) < 1/10000000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,eventually_gt_atTop 1] with N hn hN
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1:ℝ)/1000000))] at hn
  have hsq : Real.log N ^ 2 ≤ 1/10000000 * (N:ℝ)^(1/1000000:ℝ) :=
    (le_abs_self _).trans hn
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have he : 0 < exponent := by norm_num [exponent]
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [smallCost,base,← mul_div_assoc,le_div_iff₀ hl]
  calc
    _ = 12 * exponent * (N:ℝ)^exponent * Real.log N^2 := by ring
    _ ≤ 12 * exponent * (N:ℝ)^exponent * (1/10000000 * (N:ℝ)^(1/1000000:ℝ)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 12 * exponent * (1/10000000) * ((N:ℝ)^exponent * (N:ℝ)^(1/1000000:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hpos,show exponent+1/1000000 = 1 by norm_num [exponent],
        Real.rpow_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold exponent; linarith only [sing_half N]) hpos.le

def upper (x y D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    (∑ p ∈ range N, score N p x y) / H N ≤ D + ε

theorem from_target {x y C D : ℝ} (hx : 25/128 ≤ x)
    (hg : C + 1/100000 ≤ exponent * D)
    (ht : ∀ᶠ N : ℕ in atTop, Even N → targetSum N x y ≤ C * base N) :
    upper x y D := by
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [ht,cost_small,eventually_gt_atTop 1] with N hn hcost hN he
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have he0 : 0 < exponent := by norm_num [exponent]
  have hb := base_pos universal_half hN
  have hH : 0 < H N := by
    have h := hb
    rw [base_eq hN] at h
    exact pos_of_mul_pos_right h hl.le
  refine le_trans ?_ (le_add_of_nonneg_right hε.le)
  rw [div_le_iff₀ hH]
  apply le_of_mul_le_mul_left _ (mul_pos he0 hl)
  refine (compare_sum hN he hx).trans ((add_le_add (hn he) hcost).trans ?_)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hg hb.le).trans_eq ?_
  rw [base_eq hN]
  ring

end Compare

end WangS7
end
end
