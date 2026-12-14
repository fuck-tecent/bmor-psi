import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuMultiplicities
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSigned
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenSquaresCount

/-!
SPDX-License-Identifier: Apache-2.0

Pointwise comparison of the signed sieve and the switched families.
The bound for the number of marks uses the product argument of
Goldbach-Proofs, WeakChenUnrestrictedComplementMass/ChenMarkCompare.lean.
-/

noncomputable section
namespace WuChen
namespace Combine

open Finset WangSieve Dyadic2k.RI
open scoped Classical

def weight (N m : ℕ) : ℝ :=
  sieveSetIndicator (primeSet b N) m * (1 - hits (band b a N) m / 2)

/-- The right endpoint cannot be a sieve prime since it would divide N. -/
private lemma strict_upper {N q : ℕ} (hq : q ∈ band b a N) : (q : ℝ) < (N : ℝ)^a := by
  obtain ⟨hp, _, hd, _, hu⟩ := band_mem.mp hq
  refine lt_of_le_of_ne hu fun he => hd ?_
  have hpw : (q : ℝ) ^ (2000 : ℕ) = (N : ℝ) ^ (489 : ℕ) := by
    rw [he, ← Real.rpow_mul_natCast (Nat.cast_nonneg N),
      show a * ((2000 : ℕ) : ℝ) = ((489 : ℕ) : ℝ) by norm_num [a], Real.rpow_natCast]
  have hn : q ^ 2000 = N ^ 489 := by exact_mod_cast hpw
  exact hp.dvd_of_dvd_pow (show q ∣ N ^ 489 by rw [← hn]; exact dvd_pow_self q (by decide))

lemma hits_le_marks {N m : ℕ} (hm : m ≠ 0) :
    hits (band b a N) m ≤ ((marks N m).card : ℝ) := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro q hq
  obtain ⟨h, hd⟩ := mem_filter.mp hq
  obtain ⟨hp, _, _, hb, _⟩ := band_mem.mp h
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hm⟩, hb.le, strict_upper h⟩

private lemma marks_six {N m : ℕ} (hN : 1 < N) (hm : 0 < m) (hl : m < N) :
    ((marks N m).card : ℝ) ≤ 6 := by
  let S := marks N m
  have hs : S ⊆ m.primeFactors := filter_subset _ _
  have hd : S.prod id ∣ m :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  have h1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hu : (N : ℝ) ^ (b * (S.card : ℝ)) ≤ N := by
    rw [Real.rpow_mul_natCast (Nat.cast_nonneg N), ← prod_const]
    refine le_trans (prod_le_prod₀ (fun _ _ => by positivity)
      (fun _ hq => (mem_filter.mp hq).2.1)) ?_
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr ((Nat.le_of_dvd hm hd).trans hl.le)
  by_contra! hc
  have hn : 6 < S.card := by exact_mod_cast hc
  have hr : (7 : ℝ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt hn
  have hpow : (1 : ℝ) < b * (S.card : ℝ) := by unfold b; linarith only [hr]
  exact (not_lt_of_ge hu) ((Real.rpow_one (N : ℝ)).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt h1 hpow))

lemma weight_lower {N m : ℕ} (hN : 1 < N) (hm : 0 < m) (hl : m < N) :
    -2 ≤ weight N m := by
  have hh := (hits_le_marks (N := N) hm.ne').trans (marks_six hN hm hl)
  unfold weight sieveSetIndicator
  split
  · rw [one_mul]
    linarith only [hh]
  rw [zero_mul]
  norm_num

lemma prime_weight {N m : ℕ} (hN : 1 < N) (hp : m.Prime) (hm : (N : ℝ)^a < m) :
    weight N m = 1 := by
  have hne (q : ℕ) (hq : q ∈ primeSet a N) : ¬q ∣ m := by
    intro hd
    obtain ⟨hpr, _, _, hu⟩ := primeSet_mem.mp hq
    rw [(Nat.prime_dvd_prime_iff_eq hpr hp).mp hd] at hu
    exact hm.not_ge hu
  have hs : ∀ q ∈ primeSet b N, ¬q ∣ m :=
    fun q hq => hne q (primeSet_mono hN.le (by norm_num [a,b] : b ≤ a) hq)
  have hh : ((band b a N).filter (fun q => q ∣ m)) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun q hq =>
      hne q (mem_sdiff.mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2
  unfold weight sieveSetIndicator
  rw [ite_eq_left hs]
  simp [hits, hh]

private lemma rough_of_survives {N n : ℕ} (he : Even N) (hn : n < N)
    (hp : n.Prime) (hd : ¬ n ∣ N)
    (hs : ∀ q ∈ primeSet b N, ¬q ∣ N-n) : rough N (N-n) b := by
  intro q hq hqm
  have hnd : ¬q ∣ N := by
    intro h
    have hh := Nat.dvd_sub h hqm
    rw [Nat.sub_sub_self hn.le] at hh
    exact hd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hh ▸ h)
  have ho := hq.odd_of_ne_two (fun heq => hnd (heq.symm ▸ even_iff_two_dvd.mp he))
  exact le_of_not_gt fun h => hs q (primeSet_mem.mpr ⟨hq, ho, hnd, h.le⟩) hqm

private lemma surviving_squarefree {N n : ℕ} (hN : 1 < N) (hn : n < N)
    (hr : rough N (N-n) b) (hs : n ∉ ChenMass.squareCost N) : Squarefree (N-n) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hdiv
  apply hs
  refine mem_filter.mpr ⟨mem_range.mpr hn, Or.inr ⟨q, ?_, by simpa [sq] using hdiv⟩⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [b] : (1:ℝ)/10 ≤ b)).trans
    (hr q hq (dvd_trans (dvd_mul_right q q) hdiv))

theorem weight_paid {N n : ℕ} (hN : 1 < N) (he : Even N) (hn : n < N)
    (hp : n.Prime) (hd : ¬ n ∣ N) (hs : n ∉ ChenMass.squareCost N)
    (hl : (N : ℝ) ^ (3*a) < ((N-n : ℕ) : ℝ)) :
    0 ≤ weight N (N-n) + extra N (N-n) / 2 := by
  unfold weight sieveSetIndicator
  split
  next h =>
    have hr := rough_of_survives he hn hp hd h
    have hsq := surviving_squarefree hN hn hr hs
    have hp' : (N-(N-n)).Prime := by rw [Nat.sub_sub_self hn.le]; exact hp
    have hm : N-n < N := Nat.sub_lt (by omega) hp.pos
    have hpaid := (hits_le_marks (N := N) (Nat.sub_pos_of_lt hn).ne').trans
      (marks_paid hN hm hp' hsq hr hl)
    rw [one_mul]
    linarith only [hpaid]
  rw [zero_mul, zero_add]
  exact div_nonneg (extra_nonneg _ _) (by norm_num)

end Combine
end WuChen
end

/-!
SPDX-License-Identifier: Apache-2.0

The prime-divisor and proper-prime-power sums below are adapted from
Goldbach-Proofs, PortWangSieveS1BaseCountLowerPremise/Prefixes.lean.
The central-pair comparison uses the approach of its UpperWeights.lean
and FouvryIwaniec1983GoldbachUpperBound34over9/UpperCount.lean.
The extra terms pay for possible negative sieve weights before summation.
-/

noncomputable section
namespace WuChen
namespace Combine

open Finset WangSieve
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

def domain (N : ℕ) := (Ico 1 N).filter Odd

def discarded (t : ℝ) (N : ℕ) : Finset ℕ :=
  let I := range (⌊(N : ℝ)^t⌋₊ + 1)
  I ∪ I.image (fun n => N-n) ∪ ChenMass.squareCost N

private lemma kept {t : ℝ} {N n : ℕ} (hn : n ≤ N) (h : n ∉ discarded t N) :
    (N : ℝ)^t < n ∧ (N : ℝ)^t < ((N-n : ℕ) : ℝ) ∧ n ∉ ChenMass.squareCost N := by
  simp only [discarded, mem_union, not_or, mem_range, Nat.lt_succ_iff] at h
  refine ⟨lt_of_not_ge (fun he => h.1.1 ((Nat.le_floor_iff (by positivity)).mpr he)),
    lt_of_not_ge (fun he => h.1.2 ?_), h.2⟩
  exact mem_image.mpr ⟨N-n, mem_range.mpr (Nat.lt_succ_iff.mpr
    ((Nat.le_floor_iff (by positivity)).mpr he)), Nat.sub_sub_self hn⟩

private theorem prime_divisor_sum {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Ico 1 N with Odd n, if n.Prime ∧ n ∣ N then Real.log n else 0) ≤
      Real.log N := by
  rw [← sum_filter]
  let S := ((Ico 1 N).filter Odd).filter (fun n => n.Prime ∧ n ∣ N)
  have hs : S ⊆ N.primeFactors := by
    intro n hn
    obtain ⟨hp, hd⟩ := (mem_filter.mp hn).2
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, hN.ne'⟩
  have hp (n : ℕ) (hn : n ∈ S) : 0 < (n:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hn)).pos
  have hprod : (∏ n ∈ S, n) ≤ N :=
    le_trans (prod_le_prod_of_subset_of_one_le hs
      (fun n hn _ => (Nat.prime_of_mem_primeFactors hn).pos))
      (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  change (∑ n ∈ S, Real.log n) ≤ _
  rw [← Real.log_prod (fun n hn => (hp n hn).ne')]
  exact Real.log_le_log (prod_pos hp) (by rw [← Nat.cast_prod]; exact_mod_cast hprod)

private theorem nonprime_sum {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Ico 1 N with Odd n, if ¬n.Prime then vonMangoldt n else 0) ≤
      2 * Real.sqrt N * Real.log N := by
  have h := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ N by exact_mod_cast hN)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) h
  · intro n hn
    obtain ⟨hx,hp⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂.le⟩, hp⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

def charge (t : ℝ) (N n : ℕ) : ℝ :=
  Real.log N * (extra N (N-n) / 2 + if n ∈ discarded t N then 2 else 0) +
    2 * ((if n.Prime ∧ n ∣ N then Real.log n else 0) +
      (if ¬ n.Prime then vonMangoldt n else 0))

private lemma charge_nonneg (t : ℝ) (N n : ℕ) : 0 ≤ charge t N n := by
  have he := extra_nonneg N (N-n)
  have hl := Real.log_natCast_nonneg N
  have hn := Real.log_natCast_nonneg n
  have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  unfold charge
  split_ifs <;> positivity

private lemma charge_pays {N n : ℕ} {t : ℝ} (hN : 1 < N) (he : Even N)
    (ht : 3*a ≤ t) (hn : n ∈ domain N) :
    0 ≤ vonMangoldt n * weight N (N-n) + charge t N n := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hl := Real.log_natCast_nonneg N
  have hx := extra_nonneg N (N-n)
  have hw := weight_lower hN (Nat.sub_pos_of_lt h2) (Nat.sub_lt (by omega) h1)
  have hlower := mul_le_mul_of_nonneg_left hw (vonMangoldt_nonneg (n := n))
  have hpos : 0 ≤ Real.log N *
      (extra N (N-n) / 2 + if n ∈ discarded t N then 2 else 0) := by
    split <;> positivity
  unfold charge
  by_cases hp : n.Prime
  · rw [vonMangoldt_apply_prime hp] at hlower ⊢
    have hlog := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hp.pos)
      (Nat.cast_le (α := ℝ) |>.mpr h2.le)
    rw [ite_eq_right (not_not.mpr hp)]
    by_cases hd : n ∣ N
    · rw [ite_eq_left (And.intro hp hd)]
      linarith only [hlower,hpos]
    rw [ite_eq_right (show ¬(n.Prime ∧ n ∣ N) from fun h => hd h.2)]
    by_cases hb : n ∈ discarded t N
    · rw [ite_eq_left hb]
      linarith only [hlower, hlog, mul_nonneg hl hx]
    rw [ite_eq_right hb]
    obtain ⟨_,hm,hs⟩ := kept h2.le hb
    have hlarge := (Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast hN.le) ht).trans_lt hm
    have hpay := mul_nonneg (Real.log_natCast_nonneg n)
      (weight_paid hN he h2 hp hd hs hlarge)
    linarith only [hpay, mul_le_mul_of_nonneg_right hlog hx]
  rw [ite_eq_right (show ¬(n.Prime ∧ n ∣ N) from fun h => hp h.1), ite_eq_left hp]
  linarith only [hlower,hpos]

private lemma sum_extra (N : ℕ) :
    ∑ n ∈ domain N, extra N (N-n) / 2 ≤ switchedCost N := by
  have hi : Set.InjOn (fun n : ℕ => N-n) ↑(domain N) := by
    intro n hn m hm he
    have hn' := (mem_Ico.mp (mem_filter.mp hn).1).2
    have hm' := (mem_Ico.mp (mem_filter.mp hm).1).2
    dsimp at he
    omega
  have h := total_extra N ((domain N).image (fun n => N-n))
  rw [sum_image hi] at h
  rw [← sum_div, switchedCost]
  exact div_le_div_of_nonneg_right h (by norm_num)

private lemma sum_charge {N : ℕ} (hN : 1 < N) (t : ℝ) :
    ∑ n ∈ domain N, charge t N n ≤ Real.log N *
      (switchedCost N + (2 * (discarded t N).card + 6 * Real.sqrt N)) := by
  have hbad : (∑ n ∈ domain N, if n ∈ discarded t N then (2 : ℝ) else 0) ≤
      2 * (discarded t N).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by norm_num)
    exact fun _ h => (mem_filter.mp h).2
  have hl := Real.log_natCast_nonneg N
  have hs := mul_le_mul_of_nonneg_left (add_le_add (sum_extra N) hbad) hl
  have hroot : (1:ℝ) ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ N by exact_mod_cast hN.le)
  have h1 := prime_divisor_sum (by omega : 0 < N)
  have h2 := nonprime_sum (by omega : 0 < N)
  unfold charge
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib]
  unfold domain at hs ⊢
  linarith only [hs, h1, h2, mul_le_mul_of_nonneg_right hroot hl]

private lemma covered {N : ℕ} {t : ℝ} (ht : (2 : ℝ) ≤ (N : ℝ)^t) :
    FIGold.goldPairs N \ discarded t N ⊆ domain N := by
  intro n hn
  obtain ⟨h,hb⟩ := mem_sdiff.mp hn
  obtain ⟨hx,hp,hq⟩ := mem_filter.mp h
  have hnN := (mem_Icc.mp hx).2
  have ht' : 2 < n := by exact_mod_cast ht.trans_lt (kept hnN hb).1
  have hq1 := hq.pos
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.pos,by omega⟩,hp.odd_of_ne_two ht'.ne'⟩

private lemma uncharged {N n : ℕ} {t : ℝ} (hN : 1 < N) (ht : 3*a ≤ t)
    (hn : n ∈ FIGold.goldPairs N \ discarded t N) :
    t * Real.log N ≤ vonMangoldt n * weight N (N-n) + charge t N n := by
  obtain ⟨h,hb⟩ := mem_sdiff.mp hn
  obtain ⟨hx,hp,hq⟩ := mem_filter.mp h
  obtain ⟨hn1,hn2,_⟩ := kept (mem_Icc.mp hx).2 hb
  have ha : a ≤ t := le_trans (by norm_num [a] : a ≤ 3*a) ht
  have hm := (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ N by exact_mod_cast hN.le) ha).trans_lt hn2
  have h0 : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [prime_weight hN hq hm, mul_one, vonMangoldt_apply_prime hp, ← Real.log_rpow h0]
  exact (Real.log_le_log (by positivity) hn1.le).trans
    (le_add_of_nonneg_right (charge_nonneg _ _ _))

theorem weighted_compare {N : ℕ} {t : ℝ} (hN : 1 < N) (he : Even N)
    (ht : 3*a ≤ t) (ht' : t ≤ 1) (ht2 : (2 : ℝ) ≤ (N : ℝ)^t) :
    ((FIGold.goldPairs N).card : ℝ) * (t * Real.log N) ≤
      signed N + Real.log N *
        (switchedCost N + (3 * (discarded t N).card + 6 * Real.sqrt N)) := by
  let K := FIGold.goldPairs N \ discarded t N
  have hsum : (K.card : ℝ) * (t * Real.log N) ≤
      signed N + ∑ n ∈ domain N, charge t N n := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc
      _ ≤ ∑ n ∈ K, (vonMangoldt n * weight N (N-n) + charge t N n) :=
        sum_le_sum fun _ hn => uncharged hN ht hn
      _ ≤ ∑ n ∈ domain N, (vonMangoldt n * weight N (N-n) + charge t N n) :=
        sum_le_sum_of_subset_of_nonneg (covered ht2) (fun _ hn _ => charge_pays hN he ht hn)
      _ = _ := by rw [sum_add_distrib]; rfl
  have hcard : ((FIGold.goldPairs N).card : ℝ) ≤ (K.card : ℝ) + (discarded t N).card := by
    have hs : FIGold.goldPairs N ⊆ K ∪ discarded t N := by
      intro n hn
      by_cases hb : n ∈ discarded t N
      · exact mem_union_right _ hb
      exact mem_union_left _ (mem_sdiff.mpr ⟨hn,hb⟩)
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hl := Real.log_natCast_nonneg N
  have ht0 : 0 ≤ t := le_trans (by norm_num [a] : 0 ≤ 3*a) ht
  have hc := mul_le_mul_of_nonneg_right hcard (mul_nonneg ht0 hl)
  have hu := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hl ht')
    (Nat.cast_nonneg (α := ℝ) (discarded t N).card)
  linarith only [hc, hu, hsum, sum_charge hN t]

end Combine
end WuChen
end

/-!
SPDX-License-Identifier: Apache-2.0

Conversion of the signed Λ bound into an upper bound for ordered pairs.
The logarithmic comparison uses the estimate of Goldbach-Proofs,
WeakChenUnrestrictedComplementMass/ChenSquaresCount.lean.
-/

noncomputable section
namespace WuChen

open Finset Filter WangSieve

namespace Combine

private lemma discarded_card {N : ℕ} {t C : ℝ} (hN : 1 < N) (ht : 19/20 ≤ t) (hC : 0 < C)
    (hsq : ((ChenMass.squareCost N).card : ℝ) * (N:ℝ)^(1/20:ℝ) ≤ (N:ℝ) * C) :
    ((discarded t N).card : ℝ) ≤ (4+C) * (N:ℝ)^t := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have h0 : (0:ℝ) < N := zero_lt_one.trans_le h1
  have hs : ((ChenMass.squareCost N).card : ℝ) ≤ C * (N:ℝ)^t := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos h0 ((1:ℝ)/20))
    refine hsq.trans ?_
    rw [mul_assoc C, ← Real.rpow_add h0, mul_comm (N:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    exact (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le h1 (show (1:ℝ) ≤ t+1/20 by linarith only [ht]))
  let I := range (⌊(N:ℝ)^t⌋₊ + 1)
  have hI : (I.card : ℝ) ≤ (N:ℝ)^t + 1 := by
    unfold I
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hj : (discarded t N).card ≤ I.card + I.card + (ChenMass.squareCost N).card :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) le_rfl)
  have hj' := Nat.cast_le (α := ℝ) |>.mpr hj
  push_cast at hj'
  have hp := Real.one_le_rpow h1 (show 0 ≤ t by linarith only [ht])
  linarith only [hj', hs, hI, hp]

theorem loss_small {t : ℝ} (ht : 19/20 ≤ t) (ht' : t < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      3 * (discarded t N).card + 6 * Real.sqrt N ≤ ε * H N := by
  obtain ⟨C,hC,hsq⟩ := ChenMass.square_power_bound
  let K := 3*(4+C)+6
  have hK : 0 < K := by unfold K; positivity
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr ht')).bound
    (show 0 < (ε/2)/K by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_gt_atTop 1] with N hn hN
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have h0 : (0:ℝ) < N := zero_lt_one.trans_le h1
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1-t))] at hn
  have hlog := (le_abs_self _).trans hn
  have hd := discarded_card hN ht hC (hsq N hN.le)
  have hr : Real.sqrt N ≤ (N:ℝ)^t := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [ht])
  have hb : 3 * (discarded t N).card + 6 * Real.sqrt N ≤ K * (N:ℝ)^t := by
    unfold K
    linarith only [hd,hr]
  rw [H, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hl)]
  calc
    _ ≤ (K * (N:ℝ)^t) * ((ε/2/K) * (N:ℝ)^(1-t)) :=
      mul_le_mul hb hlog (sq_nonneg _) (by positivity)
    _ = ε * ((1/2) * ((N:ℝ)^t * (N:ℝ)^(1-t))) := by field_simp
    _ = ε * ((1/2) * (N:ℝ)) := by
      rw [← Real.rpow_add h0, show t + (1-t) = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sing_half N) (Nat.cast_nonneg _)) hε.le

end Combine

theorem combine {A B : ℝ}
    (hA : ∀ᶠ N : ℕ in atTop, Even N → signed N ≤ A * WangSieve.base N)
    (hB : ∀ᶠ N : ℕ in atTop, Even N → switchedCost N ≤ B * WangSieve.H N)
    (hab : A+B < (67813/10000:ℝ)) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
        (67813 / 10000 : ℝ) * WangSieve.H N := by
  let c := (67813/10000:ℝ)
  have hc : 0 < c := by norm_num [c]
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt (by norm_num : (19:ℝ)/20 < 1)
    ((div_lt_one hc).mpr hab))
  have ht1 := (le_max_left _ _).trans ht.le
  have ht2 := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt ht)
  let ε := t*c-(A+B)
  have hε : 0 < ε := sub_pos.mpr ht2
  have ht0 : 0 < t := by linarith only [ht1]
  have hr := (tendsto_rpow_atTop ht0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hA, hB, Combine.loss_small ht1 ht' hε, hr.eventually_ge_atTop 2,
    eventually_gt_atTop 1] with N hA' hB' hL h2 hN he
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have ha : 3*a ≤ t := (by norm_num [a] : 3*a ≤ (19:ℝ)/20).trans ht1
  have hm := hA' he
  rw [base_eq hN] at hm
  apply le_of_mul_le_mul_right _ (mul_pos ht0 hl)
  refine (Combine.weighted_compare hN he ha ht'.le h2).trans ?_
  refine (add_le_add hm (mul_le_mul_of_nonneg_left (add_le_add (hB' he) hL) hl.le)).trans ?_
  change A * (Real.log N * H N) + Real.log N * (B * H N + ε * H N) ≤
    c * H N * (t * Real.log N)
  unfold ε
  exact le_of_eq (by ring)

end WuChen
end
