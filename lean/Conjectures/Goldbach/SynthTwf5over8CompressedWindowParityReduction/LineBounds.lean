import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Ranks

/-! Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise/MarkCombine.lean and
MarkReady.lean at b2a343c18a578b18e8350e71caf5dbe8dd171e4b,
and @tazocin, SynthLichtman2023TwfGoldbachUpperBound33907/WuPrefixPieces.lean
at the same revision. Here the initial list and the sign are both variable. -/
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost tagWeight liftSeed Bounded Length block_half block_cost mass)
open WangS1 (bin)
open WuChen.Mesh
open scoped Classical
noncomputable section
namespace Compressed

open Wang2.Pack (Weight Small Capped mul_item)

variable {k n L m D : ℕ} {d z s η : ℝ} {xs : List ℕ} {P : Finset ℕ} {u t : Bool}
  {seed : Weight}

lemma sift_ne (h : sift u k D s P t m ≠ 0) :
    (large k s m ↔ u = true) ∧ rosserArithmeticWeight P D t m ≠ 0 := by
  change (if large k s m ↔ u = true then rosserArithmeticWeight P D t m else 0) ≠ 0 at h
  split at h
  · exact ⟨by assumption,h⟩
  exact (h rfl).elim

lemma sift_sup (f : WangS4.Pack.Frame k D P) : HasPrimeSupport P (sift u k D s P t) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun p hp => ⟨f.prime p hp, f.odd p hp⟩)
    (sift_ne hn).2).2.2.2

lemma sift_size (m : ℕ) : |sift u k D s P t m| ≤ 1 := by
  change |if large k s m ↔ u = true then rosserArithmeticWeight P D t m else 0| ≤ 1
  split
  · exact rosserArithmeticWeight_abs_le_one _ _ _ _
  simp

lemma line_small (f : Frame k n L D xs P) (u t : Bool) (hs : Seed η L seed) :
    Small 1 (line u k n L D xs P t seed) := by
  have ha : Small 0 seed := fun m => by simpa using hs.bounded m
  refine ha.times (J:=0) ?_
  intro m
  rw [pow_zero]
  have hd : Disjoint (xs.toFinset.biUnion (cellPrimes n L)) P := by
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact disjoint_left.mp (f.sep i (List.mem_toFinset.mp hi)) hp hq
  exact abs_mul_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hd (mark_carrier n L xs) (sift_sup f.f))
    (mark_bounded f.hl f.hn) sift_size m

lemma line_unit (f : Frame k n L D xs (band η z L)) (u t : Bool) (hs : Seed η L seed) :
    Wang2.Pack.Unit L (line u k n L D xs (band η z L) t seed) := by
  have ha : Wang2.Pack.Unit L seed :=
    fun _ h => prime_support_coprime (fun _ hp => (primeSet_mem.mp hp).2.2.1) hs.prime h
  refine ha.times (Wang2.Pack.Unit.times ?_ ?_)
  · intro m hm
    refine prime_support_coprime (fun p hp => ?_) (mark_carrier n L xs) hm
    obtain ⟨i,_,hp⟩ := mem_biUnion.mp hp
    exact (band_mem.mp hp).2.2.1
  · intro m hm
    exact prime_support_coprime (fun _ hp => (band_mem.mp hp).2.2.1) (sift_sup f.f) hm

lemma seed_size (hl : L ≤ 2^k) (hs : Seed η L seed) :
    Bounded 0 (liftSeed seed) ∧ Length k (1/100000) (liftSeed seed) := by
  constructor
  · intro m
    change ‖(seed m : ℂ)‖ ≤ _
    simpa using hs.bounded m
  intro m hm
  have he : m ≤ smallLevel L := le_of_not_gt fun h => hm (by
    simp [liftSeed, hs.support m (fun hw => h.not_ge hw.2)])
  exact (Nat.cast_le.mpr he).trans
    ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl) (by norm_num)))

private lemma line_cap_of (f : Frame k n L D xs P) (hl : L ≤ 2^k)
    (hs : Seed η L seed) {a b : ℝ}
    (hcap : ∀ m, sift u k D (xs.map (top n)).sum P t m ≠ 0 → (m:ℝ) ≤ (2^k:ℝ)^a)
    (hab : 1/100000 + ((xs.map (top n)).sum+a) ≤ b) :
    Capped (2^k) b (line u k n L D xs P t seed) := by
  intro m hm
  unfold line at hm
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hm
  obtain ⟨q,w,rfl,hq,hw⟩ := mul_item hy
  have hx' := (seed_size hl hs).2 x (by simpa [liftSeed] using hx)
  have hq' : q ≤ ⌊(L:ℝ)^(xs.map (top n)).sum⌋₊ :=
    le_of_not_gt fun h => hq (mark_support f.hl q (fun hh => h.not_ge hh.2))
  have hn : 0 ≤ (xs.map (top n)).sum :=
    List.sum_nonneg fun i hi => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact top_nonneg _ _
  have hq'' : (q:ℝ) ≤ (2^k:ℝ)^(xs.map (top n)).sum := (Nat.cast_le.mpr hq').trans
    ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hl) hn))
  refine ⟨by positivity,?_⟩
  push_cast
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hab)
  have hpos : (0:ℝ) < 2^k := by positivity
  rw [Real.rpow_add hpos,Real.rpow_add hpos]
  exact mul_le_mul hx' (mul_le_mul hq'' (hcap w hw) (by positivity) (by positivity))
    (by positivity) (by positivity)

lemma line_high (f : Frame k n L D xs P) (hl : L ≤ 2^k) (hs : Seed η L seed)
    (ha : Allows n xs d z) (hD : (D:ℝ) ≤ (2^k:ℝ)^d) (u t : Bool) :
    Capped (2^k) 0.625 (line u k n L D xs P t seed) := by
  apply line_cap_of f hl hs (a:=d)
  · intro m hm
    have h := rosserArithmeticWeight_support _ _ _ (fun p hp => ⟨f.f.prime p hp,f.f.odd p hp⟩)
      (sift_ne hm).2
    exact (Nat.cast_le.mpr h.2.2.1.le).trans hD
  · linarith only [ha.1]

lemma line_low (f : Frame k n L D xs P) (hl : L ≤ 2^k) (hs : Seed η L seed)
    (t : Bool) : Capped (2^k) 0.49501 (line false k n L D xs P t seed) := by
  apply line_cap_of f hl hs (a:=0.495-(xs.map (top n)).sum)
  · intro m hm
    have he := sift_ne hm
    have hx : ¬large k (xs.map (top n)).sum m := fun h => Bool.false_ne_true (he.1.mp h)
    have hsum : ∑ p ∈ m.primeFactors, bin k p ≤ 0.495 - (xs.map (top n)).sum := by
      change ¬0.495 ≤ _ + ∑ p ∈ m.primeFactors, bin k p at hx
      linarith
    have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rw [Nat.primeFactors_prod f.f.prime] at hsq
    have h := rosserArithmeticWeight_support _ _ _ (fun p hp => ⟨f.f.prime p hp,f.f.odd p hp⟩) he.2
    have hprod := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd
      (Nat.mem_divisors.mp h.1).1)
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hsum)
    rw [Real.rpow_sum_of_pos (by positivity)]
    nth_rw 1 [← hprod]
    push_cast
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp =>
      (f.small p (h.2.2.2 hp)).2.2.1
  · linarith

end Compressed
