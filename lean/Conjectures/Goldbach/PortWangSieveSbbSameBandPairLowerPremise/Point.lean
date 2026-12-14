import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkFixPrice
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkPriceFactors
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutPointwise
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CountTarget

/- PointDefs -/
section

/-! The pair count and its normalization use the original (open upper end) prime interval. -/

open Finset Filter WangSieve Dyadic2k.RI WangS4
open scoped Classical
open Wang2.Pack (Weight)
noncomputable section
namespace BB.Count

def interval (N m : ℕ) (a b : ℝ) : Finset ℕ :=
  m.primeFactors.filter (fun q => (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b)

def tally (N p : ℕ) : ℝ :=
  if p ∈ primeInputs N ∧ hasSurvived N (N-p) then
    (((interval N (N-p) (31/200) (25/128)).powersetCard 2).card:ℝ) else 0

def normalizedSieve (N : ℕ) : ℝ := (∑ p ∈ range N, tally N p) / H N

end BB.Count
end

end

/- PointSieve -/
section

/-!
The correction uses a shorter upper sieve. The separation of prime supports
follows MarkPriceFactors. The pointwise argument adapts the sieve inequalities
in PortWangSieveS1BaseCountLowerPremise/Sieve and
WeakChenLi2026S2SieveLower/Certificates, goldbach-proofs
af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0.
-/

open Finset Filter WangSieve Dyadic2k.RI WangS4
open scoped Classical
open Wang2.Pack (Weight mul_item)
noncomputable section
namespace BB.Count

open private mark_eq_of_ne mark_coprime from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkPriceFactors

private lemma divisor_mark {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    divisorSum (mark p) m = if p ∣ m then 1 else 0 := by
  have h (n : ℕ) : mark p n = if n = p then 1 else 0 := by
    by_cases hx : n = p <;> simp [WangSieve.mark_apply, hx, hp.ne_zero]
  simp [divisorSum, h, hm]

private lemma divisor_factors {N p q m : ℕ} {g : Weight} (hN : 2 ≤ N)
    (hp : p ∈ marks N (31/200) (25/128)) (hq : q ∈ marks N (31/200) (25/128))
    (hpq : p < q) (hg : HasPrimeSupport (primeSet (9/100) N) g) (hm : m ≠ 0) :
    divisorSum ((mark p * mark q) * g : Weight) m = if p ∣ m ∧ q ∣ m then divisorSum g m else 0 := by
  have hp' := (mem_marks.mp hp).2.1
  have hq' := (mem_marks.mp hq).2.1
  have hcop (x y : ℕ) (hx : (mark p * mark q) x ≠ 0) (hy : g y ≠ 0) :
      x.Coprime y := by
    obtain ⟨i,j,rfl,hi,hj⟩ := mul_item hx
    rw [mark_eq_of_ne hi,mark_eq_of_ne hj]
    exact (mark_coprime hN hp le_rfl hg hy).mul_left (mark_coprime hN hq le_rfl hg hy)
  have h' (x y : ℕ) (hx : mark p x ≠ 0) (hy : mark q y ≠ 0) : x.Coprime y := by
    rw [mark_eq_of_ne hx,mark_eq_of_ne hy]
    exact (Nat.coprime_primes hp' hq').mpr hpq.ne
  rw [divisorSum_convolution_of_coprime hcop hm, divisorSum_convolution_of_coprime h' hm,
    divisor_mark hp' hm, divisor_mark hq' hm]
  by_cases h : p ∣ m <;> by_cases h' : q ∣ m <;> simp [h,h']

private lemma short_band (η : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    band η 0.03 N ⊆ band η (9/100) N := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨primeSet_mono hN (by norm_num : (0.03:ℝ) ≤ 9/100) hp, hn⟩

private lemma repair_upper {η : ℝ} {N m : ℕ} (hN : 1 ≤ N)
    (hcut : (N:ℝ)^(9/100:ℝ) < (⌊(N:ℝ)^(0.095:ℝ)⌋₊:ℝ))
    (h2 : 2 ≤ ⌊(N:ℝ)^(0.095:ℝ)⌋₊) (hm : m ≠ 0) :
    sieveSetIndicator (band η (9/100) N) m ≤ divisorSum (repair η N) m := by
  have hsub := short_band η hN
  have hD (p) (hp : p ∈ band η 0.03 N) : p < ⌊(N:ℝ)^(0.095:ℝ)⌋₊ :=
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp (hsub hp)).2.2.2.2.trans_lt hcut)
  have h := (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) hD h2).2
  refine le_trans ?_ h
  unfold sieveSetIndicator
  split
  · rename_i hs
    rw [ite_eq_left (fun p hp => hs p (hsub hp))]
  split <;> norm_num

private lemma marked_lower {η e : ℝ} {a b l : Weight} {N p q m : ℕ}
    (hN : 2 ≤ N) (hη : η ≤ 1/10^10) (hs : SeedPair η e N a b)
    (hp : p ∈ marks N (31/200) (25/128)) (hq : q ∈ marks N (31/200) (25/128))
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
  rw [← he, divisor_factors hN hp hq hpq hsupp hm]
  by_cases hd : p ∣ m ∧ q ∣ m
  · rw [ite_eq_left hd]
    refine hbound.trans ?_
    rw [sieveSetIndicator]
    split
    · rename_i hgood
      rw [ite_eq_left ⟨hd.1, hd.2, primeSet_covers hgood⟩]
    split <;> norm_num
  rw [ite_eq_right hd, ite_eq_right (fun hh => hd ⟨hh.1,hh.2.1⟩)]

theorem paired_point :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Weight}, η ≤ 1/10^10 → SeedPair η e N a b →
      ∀ p ∈ marks N (31/200) (25/128), ∀ q ∈ marks N (31/200) (25/128),
      p < q → ∀ m ≠ 0,
        divisorSum (paired η k N b p q) m -
          (divisorSum (fixPair η N b p q) m - divisorSum (fixPair η N a p q) m) ≤
            if p ∣ m ∧ q ∣ m ∧ hasSurvived N m then 1 else 0 := by
  have hcut := cut_level (by norm_num : (0:ℝ) ≤ 9/100) zero_lt_one
    (by norm_num : (9/100:ℝ)*1 < 0.095)
  have h2 := (floor_power_tendsto (by norm_num : (0:ℝ) < 0.095)).eventually_ge_atTop 2
  filter_upwards [Mark.up_range, eventually_on_block hcut, eventually_on_block h2]
    with k hr hc h2 N hN hl hu η e a b hη hs p hp q hq hpq m hm
  have h1 : 1 ≤ N := by omega
  have hcut := hc N hl
  rw [div_one, Real.rpow_one] at hcut
  let D := ⌊(N:ℝ)^(0.59490-Mark.up k p-Mark.up k q)⌋₊
  have hupp := hr N hN hl hu
  have hd : ⌊(N:ℝ)^(0.095:ℝ)⌋₊ ≤ D :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : (1:ℝ) ≤ N)
      (by linarith [(hupp p hp).2, (hupp q hq).2]))
  have hD (r) (h : r ∈ band η (9/100) N) : r < D :=
    ((Nat.cast_lt (α := ℝ)).mp ((band_mem.mp h).2.2.2.2.trans_lt hcut)).trans_le hd
  let allow := Wang2.Sort.allow k (Fee.pass (Mark.up k p) (Mark.up k q))
  exact marked_lower hN hη hs hp hq hpq hm
    (l := Wang2.Cut.weight allow (band η (9/100) N) D)
    (fun _ hn => (Wang2.Cut.weight_support _ _ _ (fun _ h => band_info h) hn).2.2.2)
    (Wang2.Cut.divisor_sum _ _ _ hm (fun _ h => (band_info h).1) hD ((h2 N hl).trans hd))
    (repair_upper h1 hcut (h2 N hl) hm)

end BB.Count
end

end

/- Point -/
section

/-!
Each strictly increasing pair of marks gives one two-element subset.
The final prime count comparison adapts WeakChenLi2026S2SieveLower/CountTarget,
goldbach-proofs af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0.
-/

open Finset Filter WangSieve Dyadic2k.RI WangS4
open scoped Classical
open Wang2.Pack (Weight)
noncomputable section
namespace BB.Count

private theorem pair_card {N m : ℕ} (hm : m ≠ 0) :
    let M := marks N (31/200) (25/128)
    (∑ p ∈ M, ∑ q ∈ M with p < q,
        if p ∣ m ∧ q ∣ m ∧ hasSurvived N m then (1:ℝ) else 0) ≤
      if hasSurvived N m then (((interval N m (31/200) (25/128)).powersetCard 2).card:ℝ) else 0 := by
  intro M
  by_cases hs : hasSurvived N m
  case neg => simp [hs]
  let S := (M ×ˢ M).filter (fun x => x.1 < x.2 ∧ x.1 ∣ m ∧ x.2 ∣ m)
  have hcard : (∑ p ∈ M, ∑ q ∈ M with p < q,
      if p ∣ m ∧ q ∣ m ∧ hasSurvived N m then (1:ℝ) else 0) = S.card := by
    unfold S
    rw [← sum_boole, sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hpq : p < q <;> simp [hs,hpq]
  rw [hcard, ite_eq_left hs, Nat.cast_le]
  have hmem (p : ℕ) (hp : p ∈ M) (hd : p ∣ m) : p ∈ interval N m (31/200) (25/128) := by
    obtain ⟨_,hp',_,_,hb⟩ := mem_marks.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp',hd,hm⟩,hb⟩
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => ({x.1,x.2} : Finset ℕ))
  · intro x hx
    obtain ⟨hM,hlt,hx,hy⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := mem_product.mp hM
    refine mem_powersetCard.mpr ⟨?_,card_pair hlt.ne⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact hmem _ h1 hx
    rw [mem_singleton.mp hr]
    exact hmem _ h2 hy
  · intro x hx y hy he
    change ({x.1,x.2} : Finset ℕ) = {y.1,y.2} at he
    have hlt := (mem_filter.mp hx).2.1
    have hlt' := (mem_filter.mp hy).2.1
    have hleft : x.1 ∈ ({y.1,y.2} : Finset ℕ) := by rw [← he]; simp
    have hright : x.2 ∈ ({y.1,y.2} : Finset ℕ) := by rw [← he]; simp
    simp only [mem_insert,mem_singleton] at hleft hright
    exact Prod.ext (by omega) (by omega)

private theorem sum_divisor {ι : Type*} (s : Finset ι) (f : ι → Weight) (m : ℕ) :
    divisorSum (∑ i ∈ s, f i : Weight) m = ∑ i ∈ s, divisorSum (f i) m := by
  simp only [divisorSum,arith_sum_apply]
  exact sum_comm

theorem full_point :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Weight}, η ≤ 1/10^10 → SeedPair η e N a b →
      ∀ m ≠ 0, divisorSum (full η k N b) m -
        (divisorSum (fixFull η N b) m - divisorSum (fixFull η N a) m) ≤
        if hasSurvived N m then (((interval N m (31/200) (25/128)).powersetCard 2).card:ℝ)
        else 0 := by
  filter_upwards [paired_point] with k hk N hN hl hu η e a b hη hs m hm
  refine le_trans ?_ (pair_card hm)
  simp only [full,fixFull,sum_divisor,← sum_sub_distrib]
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
  obtain ⟨hq,hlt⟩ := mem_filter.mp hq
  exact hk N hN hl hu hη hs p hp q hq hlt m hm


private lemma tally_nonneg (N p : ℕ) : 0 ≤ tally N p := by
  unfold tally
  split <;> positivity

theorem revenue_le :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Weight}, η ≤ 1/10^10 → SeedPair η e N a b →
        revenue N (full η k N b) -
          (revenue N (fixFull η N b) - revenue N (fixFull η N a)) ≤
          Real.log N * ∑ p ∈ range N, tally N p := by
  filter_upwards [full_point] with k hk N hN hl hu η e a b hη hs
  have hsub : pool N ⊆ range N := (pool_subset N).trans (filter_subset _ _)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg N) (tally_nonneg N p)))
  simp only [revenue, ← sum_sub_distrib, ← mul_sub]
  refine sum_le_sum fun p hp => ?_
  have hlt := pool_lt hp
  have hpoint : divisorSum (full η k N b) (N-p) -
      (divisorSum (fixFull η N b) (N-p) - divisorSum (fixFull η N a) (N-p)) ≤ tally N p := by
    simpa only [tally, pool_subset N hp, true_and] using
      hk N hN hl hu hη hs (N-p) (Nat.sub_pos_of_lt hlt).ne'
  refine (mul_le_mul_of_nonneg_left hpoint (Real.log_natCast_nonneg p)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast (mem_pool.mp hp).2.1.pos) (Nat.cast_le.mpr hlt.le))
    (tally_nonneg N p)

theorem normalized_lower :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Weight}, η ≤ 1/10^10 → SeedPair η e N a b →
        ∀ c : ℝ, c * base N ≤ revenue N (full η k N b) -
          (revenue N (fixFull η N b) - revenue N (fixFull η N a)) →
            c ≤ normalizedSieve N := by
  filter_upwards [revenue_le] with k hk N hN hl hu η e a b hη hs c hc
  refine (le_div_iff₀ (Wang2.Count.H_pos hN)).mpr ?_
  apply le_of_mul_le_mul_left _ (Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hN))
  rw [mul_left_comm, ← base_eq hN]
  exact hc.trans (hk N hN hl hu hη hs)

end BB.Count
end

end
