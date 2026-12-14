import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CountDefs

/-! Adapted from PortWangSieveSbbSameBandPairLowerPremise.MarkPriceFactors
and MarkPrice in Goldbach-Proofs. Factoring out two distinct marked primes. The single-mark argument is
adapted from PortWangSieveS7ThirdBandSingleMarkUpper/Mark.lean, based on
PortWangSieveS4S5S6SingleMarkUpperPremises/Selection.lean, goldbach-proofs
af9cab63c3166acd61386b8627e2019becb05e4d (Apache-2.0). -/

open WangSieve WangS4 Dyadic2k.RI Finset Filter
open Wang2.Pack (Weight mul_item)
open BB.Count (Price price_sum)
namespace PM.Count

private lemma mark_eq_of_ne {p n : ℕ} (hn : mark p n ≠ 0) : n = p := by
  by_contra h
  exact hn (by simp [WangSieve.mark_apply,h])

private lemma mark_support {p : ℕ} (ho : Odd p) : Supported p (mark p) := by
  intro n hn
  by_contra he
  exact hn (by rw [mark_eq_of_ne he]; exact ⟨ho, le_rfl⟩)

private lemma mark_mass {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    oddTotientMass p (mark p) = phiWeight p := by
  have hm : p ∈ oddModuli p := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,le_rfl⟩,ho⟩
  rw [oddTotientMass, sum_eq_single_of_mem p hm]
  · simp [WangSieve.mark_apply,hp.ne_zero,Nat.totient_prime hp,Nat.cast_sub hp.pos,phiWeight]
  intro n _ hne
  simp [WangSieve.mark_apply,hne]

private lemma mark_coprime {N p n : ℕ} {g : Weight} {z l L : ℝ} (hN : 2 ≤ N)
    (hp : p ∈ marks N l L) (hz : z < l)
    (hg : HasPrimeSupport (primeSet z N) g) (hn : g n ≠ 0) : p.Coprime n := by
  have hpr := (mem_marks.mp hp).2.1
  refine hpr.coprime_iff_not_dvd.mpr fun hd => ?_
  have hs := hg _ hn (Nat.mem_primeFactors.mpr ⟨hpr,hd,fun h => hn (by simp [h])⟩)
  have h1 : (1:ℝ) < N := by exact_mod_cast hN
  exact (Real.rpow_lt_rpow_of_exponent_lt h1 hz).not_ge
    ((mem_marks.mp hp).2.2.2.2.1.trans (primeSet_mem.mp hs).2.2.2)

private lemma mark_level {c : Cell} (hc : c.Valid) {N p q k : ℕ} {d : ℝ} (hN : 2 ≤ N) (hu : N ≤ 2^k)
    (hp : p ∈ c.left N)
    (hq : q ∈ c.right N) (hd : d ≤ 0.5) :
    p*q*(smallLevel N * ⌊(N:ℝ)^d⌋₊) ≤ 2^k := by
  apply le_trans _ hu
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h0 := zero_lt_one.trans_le h1
  have h₁ : (smallLevel N:ℝ) ≤ (N:ℝ)^(1/100000:ℝ) := Nat.floor_le (by positivity)
  have h₂ : (⌊(N:ℝ)^d⌋₊:ℝ) ≤ (N:ℝ)^d := Nat.floor_le (by positivity)
  refine (mul_le_mul (mul_le_mul (mem_marks.mp hp).2.2.2.2.2.le
    (mem_marks.mp hq).2.2.2.2.2.le (by positivity) (by positivity))
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add h0,← Real.rpow_add h0,← Real.rpow_add h0]
  exact (Real.rpow_le_rpow_of_exponent_le h1
    (by linarith [hc.shi,hc.thi] : c.S+c.T+(1/100000+d) ≤ (1:ℝ))).trans_eq (Real.rpow_one _)

theorem price_factors {c : Cell} (hc : c.Valid) {k N p q : ℕ} {η z d : ℝ} {seed f : Wang2.Pack.Weight}
    (hN : 2 ≤ N) (hu : N ≤ 2^k) (hp : p ∈ c.left N)
    (hq : q ∈ c.right N) (hpq : p < q) (he : η ≤ z)
    (hz : z ≤ 9/100) (hd : d ≤ 0.5) (hs : Seed η N seed)
    (hf : Supported ⌊(N:ℝ)^d⌋₊ f) (hf' : HasPrimeSupport (band η z N) f) :
    Price k (seed * ((mark p * mark q) * f)) =
      phiWeight p * phiWeight q *
        (oddTotientMass (smallLevel N) seed * oddTotientMass ⌊(N:ℝ)^d⌋₊ f) := by
  obtain ⟨_,hp',hop,_⟩ := mem_marks.mp hp
  obtain ⟨_,hq',hoq,_⟩ := mem_marks.mp hq
  have hsup : HasPrimeSupport (primeSet z N) (seed * f) := by
    rw [← band_union (by omega : 1 ≤ N) he]
    exact prime_support_mul (prime_support_le hs.prime subset_union_left)
      (prime_support_le hf' subset_union_right)
  have hcop (x y : ℕ) (hx : (mark p * mark q) x ≠ 0) (hy : (seed * f) y ≠ 0) :
      x.Coprime y := by
    obtain ⟨i,j,rfl,hi,hj⟩ := mul_item hx
    rw [mark_eq_of_ne hi,mark_eq_of_ne hj]
    exact (mark_coprime hN hp (by linarith [hc.slo]) hsup hy).mul_left
      (mark_coprime hN hq (by linarith [hc.slo,hc.st]) hsup hy)
  have h' (x y : ℕ) (hx : mark p x ≠ 0) (hy : mark q y ≠ 0) : x.Coprime y := by
    rw [mark_eq_of_ne hx,mark_eq_of_ne hy]
    exact (Nat.coprime_primes hp' hq').mpr hpq.ne
  rw [Price, mul_left_comm seed,oddTotientMass_convolution (mark_level hc hN hu hp hq hd)
    (oddSupport_convolution le_rfl (mark_support hop) (mark_support hoq))
    (oddSupport_convolution le_rfl hs.support hf) hcop,
    oddTotientMass_convolution le_rfl (mark_support hop) (mark_support hoq) h',
    mark_mass hp' hop,mark_mass hq' hoq,oddTotientMass_convolution le_rfl hs.support hf
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η z N) hs.prime hf')]

theorem price_full {c : Cell} (hc : c.Valid) {k N : ℕ} {η : ℝ} {seed : Weight}
    (hN : 2 ≤ N) (hu : N ≤ 2^k) (hη : η ≤ 1/10^10) (hs : Seed η N seed) :
    densityLimit (9/100) * Price k (full c η k N seed) =
      oddTotientMass (smallLevel N) seed * (pairMass c N *
        (densityLimit (9/100) * oddTotientMass (c.level N)
          (Wang2.Sort.outer c.pass false k (c.level N) (band η (9/100) N)))) := by
  simp only [full,price_sum,pairMass,sum_mul,mul_sum]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq' => ?_
  obtain ⟨hq,hpq⟩ := mem_filter.mp hq'
  let D := c.level N
  let P := band η (9/100) N
  let test := c.pass
  let g := Wang2.Sort.outer test false k D P
  have hP : ∀ r ∈ P, Nat.Prime r ∧ Odd r := fun _ h => band_info h
  have hpr : HasPrimeSupport P g := fun _ h =>
    (Wang2.Cut.weight_support (Wang2.Sort.allow k test) P D hP h).2.2.2
  have hsup : Supported D g := by
    intro n hn
    by_contra hg
    obtain ⟨_,ho,hD,_⟩ := Wang2.Cut.weight_support (Wang2.Sort.allow k test) P D hP hg
    exact hn ⟨ho,hD.le⟩
  have hd : c.d ≤ 0.5 := by
    unfold Cell.d
    linarith [hc.hhi,hc.slo,hc.sS,hc.st,hc.tT]
  have h := price_factors hc hN hu hp hq hpq (by linarith : η ≤ 9/100) le_rfl hd hs hsup hpr
  rw [paired,h]
  unfold Cell.level
  dsimp only [g,D,P,test,Cell.level]
  ring

end PM.Count
