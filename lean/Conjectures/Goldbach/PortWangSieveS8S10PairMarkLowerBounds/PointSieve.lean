import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CountDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutPointwise

/-!
Adapted from PortWangSieveSbbSameBandPairLowerPremise.PointSieve
and MarkPriceFactors (our #3110 source). Here the two mark intervals may
differ. Each starts strictly above the upper endpoint of the sieve. The pointwise argument adapts the sieve inequalities
in PortWangSieveS1BaseCountLowerPremise/Sieve and
WeakChenLi2026S2SieveLower/Certificates, goldbach-proofs
af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0.
-/

open Finset Filter WangSieve Dyadic2k.RI WangS4
open scoped Classical
open Wang2.Pack (Weight mul_item)
noncomputable section
namespace PM.Count

private lemma eq_mark_of_nonzero {p n : ℕ} (hn : mark p n ≠ 0) : n = p := by
  by_contra h
  exact hn (by simp [WangSieve.mark_apply,h])

private lemma coprime_mark {N p n : ℕ} {g : Weight} {s t : ℝ} (hN : 2 ≤ N)
    (hp : p ∈ marks N s t) (hs : 0.09 < s)
    (hg : HasPrimeSupport (primeSet (9/100) N) g) (hn : g n ≠ 0) : p.Coprime n := by
  have hpr := (mem_marks.mp hp).2.1
  refine hpr.coprime_iff_not_dvd.mpr fun hd => ?_
  have hmem := hg _ hn (Nat.mem_primeFactors.mpr ⟨hpr,hd,fun h => hn (by simp [h])⟩)
  have h1 : (1:ℝ) < N := by exact_mod_cast hN
  exact (Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith : 9/100 < s)).not_ge
    ((mem_marks.mp hp).2.2.2.2.1.trans (primeSet_mem.mp hmem).2.2.2)

private lemma divisor_mark {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    divisorSum (mark p) m = if p ∣ m then 1 else 0 := by
  have h (n : ℕ) : mark p n = if n = p then 1 else 0 := by
    by_cases hx : n = p <;> simp [WangSieve.mark_apply, hx, hp.ne_zero]
  simp [divisorSum, h, hm]

private lemma divisor_factors {c : Cell} (hc : c.Valid) {N p q m : ℕ} {g : Weight} (hN : 2 ≤ N)
    (hp : p ∈ c.left N) (hq : q ∈ c.right N)
    (hpq : p < q) (hg : HasPrimeSupport (primeSet (9/100) N) g) (hm : m ≠ 0) :
    divisorSum ((mark p * mark q) * g : Weight) m = if p ∣ m ∧ q ∣ m then divisorSum g m else 0 := by
  have hp' := (mem_marks.mp hp).2.1
  have hq' := (mem_marks.mp hq).2.1
  have hcop (x y : ℕ) (hx : (mark p * mark q) x ≠ 0) (hy : g y ≠ 0) :
      x.Coprime y := by
    obtain ⟨i,j,rfl,hi,hj⟩ := mul_item hx
    rw [eq_mark_of_nonzero hi,eq_mark_of_nonzero hj]
    exact (coprime_mark hN hp hc.slo hg hy).mul_left (coprime_mark hN hq (hc.slo.trans_le hc.st) hg hy)
  have h' (x y : ℕ) (hx : mark p x ≠ 0) (hy : mark q y ≠ 0) : x.Coprime y := by
    rw [eq_mark_of_nonzero hx,eq_mark_of_nonzero hy]
    exact (Nat.coprime_primes hp' hq').mpr hpq.ne
  rw [divisorSum_convolution_of_coprime hcop hm, divisorSum_convolution_of_coprime h' hm,
    divisor_mark hp' hm, divisor_mark hq' hm]
  by_cases h : p ∣ m <;> by_cases h' : q ∣ m <;> simp [h,h']

private lemma short_band (η : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    band η 0.025 N ⊆ band η (9/100) N := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨primeSet_mono hN (by norm_num : (0.025:ℝ) ≤ 9/100) hp, hn⟩

private lemma repair_upper {η : ℝ} {N m : ℕ} (hN : 1 ≤ N)
    (hcut : (N:ℝ)^(0.025:ℝ) < (⌊(N:ℝ)^(0.085:ℝ)⌋₊:ℝ))
    (h2 : 2 ≤ ⌊(N:ℝ)^(0.085:ℝ)⌋₊) (hm : m ≠ 0) :
    sieveSetIndicator (band η (9/100) N) m ≤ divisorSum (repair η N) m := by
  have hsub := short_band η hN
  have hD (p) (hp : p ∈ band η 0.025 N) : p < ⌊(N:ℝ)^(0.085:ℝ)⌋₊ :=
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)
  have h := (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) hD h2).2
  refine le_trans ?_ h
  unfold sieveSetIndicator
  split
  · rename_i hs
    rw [ite_eq_left (fun p hp => hs p (hsub hp))]
  split <;> norm_num

private lemma marked_lower {c : Cell} (hc : c.Valid) {η e : ℝ} {a b l : Weight} {N p q m : ℕ}
    (hN : 2 ≤ N) (hη : η ≤ 1/10^10) (hs : SeedPair η e N a b)
    (hp : p ∈ c.left N) (hq : q ∈ c.right N)
    (hpq : p < q) (hm : m ≠ 0)
    (hl : HasPrimeSupport (band η (9/100) N) l)
    (hlow : divisorSum l m ≤ sieveSetIndicator (band η (9/100) N) m)
    (hup : sieveSetIndicator (band η (9/100) N) m ≤ divisorSum (repair η N) m) :
    divisorSum (b * ((mark p * mark q) * l) : Weight) m -
      (divisorSum (fixPair η N b p q) m - divisorSum (fixPair η N a p q) m) ≤
        if p ∣ m ∧ q ∣ m ∧ hasSurvived N m then 1 else 0 := by
  have h1 : 1 ≤ N := by omega
  have hu : HasPrimeSupport (band η (9/100) N) (repair η N) := by
    intro n hn
    exact (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2.trans
      (short_band η h1)
  let g := presievedLower a b l (repair η N)
  have hg : g = b * l - (b * repair η N - a * repair η N) := by
    unfold g presievedLower
    rw [sub_mul]
    abel
  have hsupp : HasPrimeSupport (primeSet (9/100) N) g := by
    rw [← band_union h1 (by linarith : η ≤ 9/100), hg]
    have ha := prime_support_le hs.lower.prime (subset_union_left (s₂ := band η (9/100) N))
    have hb := prime_support_le hs.upper.prime (subset_union_left (s₂ := band η (9/100) N))
    exact prime_support_sub (prime_support_mul hb (prime_support_le hl subset_union_right))
      (prime_support_sub (prime_support_mul hb (prime_support_le hu subset_union_right))
        (prime_support_mul ha (prime_support_le hu subset_union_right)))
  have hbound : divisorSum g m ≤ sieveSetIndicator (primeSet (9/100) N) m := by
    rw [← band_union h1 (by linarith : η ≤ 9/100)]
    exact (presievedRosser_pointwise (band_disjoint η (9/100) N)
      a b l (repair η N) hs.lower.prime hs.upper.prime hl hu hm (hs.pointwise m hm) ⟨hlow,hup⟩).1
  have he : divisorSum ((mark p * mark q) * g : Weight) m =
      divisorSum (b * ((mark p * mark q) * l) : Weight) m -
        (divisorSum (fixPair η N b p q) m - divisorSum (fixPair η N a p q) m) := by
    rw [hg, mul_sub, mul_sub, mul_left_comm _ b l, mul_left_comm _ b (repair η N),
      mul_left_comm _ a (repair η N)]
    have hsub (u v : Weight) (r : ℕ) : (u-v) r = u r - v r := rfl
    simp only [fixPair, divisorSum, hsub, sum_sub_distrib]
  rw [← he, divisor_factors hc hN hp hq hpq hsupp hm]
  by_cases hd : p ∣ m ∧ q ∣ m
  · rw [ite_eq_left hd]
    refine hbound.trans ?_
    rw [sieveSetIndicator]
    split
    · rename_i hgood
      rw [ite_eq_left ⟨hd.1, hd.2, primeSet_covers hgood⟩]
    split <;> norm_num
  rw [ite_eq_right hd, ite_eq_right (fun hh => hd ⟨hh.1,hh.2.1⟩)]

theorem paired_point {c : Cell} (hc : c.Valid) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Weight}, η ≤ 1/10^10 → SeedPair η e N a b →
      ∀ p ∈ c.left N, ∀ q ∈ c.right N,
      p < q → ∀ m ≠ 0,
        divisorSum (paired c η k N b p q) m -
          (divisorSum (fixPair η N b p q) m - divisorSum (fixPair η N a p q) m) ≤
            if p ∣ m ∧ q ∣ m ∧ hasSurvived N m then 1 else 0 := by
  have hcut := cut_level (by norm_num : (0:ℝ) ≤ 9/100) zero_lt_one
    (by norm_num : (9/100:ℝ)*1 < 0.095)
  have hshort := cut_level (by norm_num : (0:ℝ) ≤ 0.025) zero_lt_one
    (by norm_num : (0.025:ℝ)*1 < 0.085)
  have h2 := (floor_power_tendsto (by norm_num : (0:ℝ) < 0.085)).eventually_ge_atTop 2
  filter_upwards [eventually_on_block hcut, eventually_on_block hshort, eventually_on_block h2]
    with k hmain hshort h2 N hN hl _ η e a b hη hs p hp q hq hpq m hm
  have h1 : 1 ≤ N := by omega
  have hcut := hmain N hl
  have hs' := hshort N hl
  rw [div_one, Real.rpow_one] at hcut hs'
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hd : ⌊(N:ℝ)^(0.095:ℝ)⌋₊ ≤ c.level N :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN' (by linarith [hc.dpos]))
  have hd' : ⌊(N:ℝ)^(0.085:ℝ)⌋₊ ≤ c.level N :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN' (by linarith [hc.dpos]))
  have hD (r) (h : r ∈ band η (9/100) N) : r < c.level N :=
    ((Nat.cast_lt (α := ℝ)).mp ((band_mem.mp h).2.2.2.2.trans_lt hcut)).trans_le hd
  exact marked_lower hc hN hη hs hp hq hpq hm
    (l := Wang2.Cut.weight (Wang2.Sort.allow k c.pass) (band η (9/100) N) (c.level N))
    (fun _ hn => (Wang2.Cut.weight_support _ _ _ (fun _ h => band_info h) hn).2.2.2)
    (Wang2.Cut.divisor_sum _ _ _ hm (fun _ h => (band_info h).1) hD ((h2 N hl).trans hd'))
    (repair_upper h1 hs' (h2 N hl) hm)

end PM.Count
end
