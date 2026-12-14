import Conjectures.Goldbach.OaildGoldRough.FI.UpperBrun
import Conjectures.Goldbach.OaildGoldRough.FI.UpperSplit

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, FouvryIwaniec1983GoldbachUpperBound34over9
and logtrusoul's Dyadic2kLitHighModulusGhClosure and Dyadic2kLitRiNarrowStripSieve.
The residue is L and the summation endpoint may be smaller. -/

noncomputable section
namespace OaildInterior
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

open Dyadic2k.RI
open private FIGold.upper_brun_weights from Conjectures.Goldbach.OaildGoldRough.FI.UpperBrun
open private FIGold.upper_coprime from Conjectures.Goldbach.OaildGoldRough.FI.UpperWeights
open private FIGold.split_budget FIGold.half_power from Conjectures.Goldbach.OaildGoldRough.FI.UpperSplit

structure Seed (e η : ℝ) (H : ℕ) (l u : ArithmeticFunction ℝ) : Prop where
  suppU : ∀ n, ¬ (Odd n ∧ n ≤ upperA H) → u n = 0
  boundU : ∀ n, |u n| ≤ 1
  primeU : HasPrimeSupport (upperP η H) u
  pointU : ∀ m, m ≠ 0 → sieveSetIndicator (upperP η H) m ≤ divisorSum u m
  leU : upperV η H ≤ oddTotientMass (upperA H) u
  support : ∀ n, ¬ (Odd n ∧ n ≤ upperA H) → l n = 0
  bounded : ∀ n, |l n| ≤ 1
  prime : HasPrimeSupport (upperP η H) l
  pointwise : ∀ m, m ≠ 0 → divisorSum l m ≤ sieveSetIndicator (upperP η H) m
  low : upperV η H * (1 - e * Real.exp e) ≤ oddTotientMass (upperA H) l
  hi : oddTotientMass (upperA H) u ≤ upperV η H * Real.exp e
  le : oddTotientMass (upperA H) l ≤ oddTotientMass (upperA H) u

theorem seeds (e : ℝ) (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 100000 ∧
      ∀ᶠ H : ℕ in atTop, ∃ l u, Seed e η H l u := by
  obtain ⟨M, hM, hSmall⟩ := FIGold.upper_brun_weights e he
  let η := (1 / 200000) / (M : ℝ)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hη : 0 < η := div_pos (by norm_num) hM0
  have heta : η < 1 / 100000 :=
    (div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 200000) hM1).trans_lt (by norm_num)
  refine ⟨η, hη, heta, ?_⟩
  filter_upwards [(upper_floor_tendsto hη).eventually_ge_atTop (2 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 : ℝ)] with H hz hH
  have hpow : ⌊(H : ℝ) ^ η⌋₊ ^ M ≤ upperA H := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    rw [Nat.cast_pow]
    calc
      _ ≤ ((H : ℝ) ^ η) ^ M := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = (H : ℝ) ^ (1 / 200000 : ℝ) := by
        rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (H : ℝ))]
        dsimp [η]
        rw [div_mul_cancel₀ _ hM0.ne']
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have hsub : upperP η H ⊆ oddPrimesUpTo ⌊(H : ℝ) ^ η⌋₊ := filter_subset _ _


  obtain ⟨l,u,hs,hb,hpr,hp,hl,hu,hv,hlu⟩ := hSmall _ _ hz hpow _ hsub
  refine ⟨l,u,fun n hn => (hs n hn).2,fun n => (hb n).2,?_,fun m hm => (hp m hm).2,
    hv,fun n hn => (hs n hn).1,fun n => (hb n).1,?_,fun m hm => (hp m hm).1,hl,hu,hlu⟩
  · intro n hn p hpn
    by_contra hnot
    exact hn (hpr n p hpn hnot).2
  · intro n hn p hpn
    by_contra hnot
    exact hn (hpr n p hpn hnot).1

def wt (η : ℝ) (H : ℕ) (l u : ArithmeticFunction ℝ) :=
  presievedLower l u (rosserArithmeticWeight (upperQ η H) (upperD H) false)
    (rosserArithmeticWeight (upperQ η H) (upperD H) true)

variable {e η : ℝ} {H : ℕ} {l u : ArithmeticFunction ℝ}
theorem lower_large_support (η : ℝ) (H : ℕ) :
    HasPrimeSupport (upperQ η H) (rosserArithmeticWeight (upperQ η H) (upperD H) false) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp =>
    ⟨(upperQ_info hp).1, (upperQ_info hp).2.1⟩) hn).2.2.2

theorem lower_large_level (η : ℝ) (H : ℕ) (n : ℕ) (hn : ¬ (Odd n ∧ n ≤ upperD H)) :
    rosserArithmeticWeight (upperQ η H) (upperD H) false n = 0 := by
  by_contra hne
  obtain ⟨_, ho, hl, _⟩ := rosserArithmeticWeight_support _ _ _ (fun _ hp =>
    ⟨(upperQ_info hp).1, (upperQ_info hp).2.1⟩) hne
  exact hn ⟨ho, hl.le⟩


lemma supported (hs : Seed e η H l u) {T : ℕ} (ht : upperA H * upperD H ≤ T)
    (d : ℕ) (hd : wt η H l u d ≠ 0) : Odd d ∧ d ≤ T := by
  by_contra h
  exact hd (presievedRosser_support l u _ _ ht hs.support hs.suppU
    (lower_large_level η H) (upper_large_level η H) d h).1

lemma cop (hs : Seed e η H l u) (d : ℕ) (hd : wt η H l u d ≠ 0) : Nat.Coprime H d := by
  have aux {a b : ArithmeticFunction ℝ} (ha : HasPrimeSupport (upperP η H) a)
      (hb : HasPrimeSupport (upperQ η H) b) (h : (a*b) d ≠ 0) : Nat.Coprime H d := by
    rw [convolution_apply] at h
    obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 : Nat.Coprime H i :=
      FIGold.upper_coprime (fun _ hp => (mem_filter.mp hp).2) ha (left_ne_zero_of_mul hne)
    have h2 : Nat.Coprime H (d / i) :=
      FIGold.upper_coprime (fun _ hp => (mem_filter.mp hp).2) hb (right_ne_zero_of_mul hne)
    simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi)] using h1.mul_right h2
  by_contra h
  rw [wt, presievedLower, sub_mul, add_apply, sub_apply,
    not_ne_iff.mp (fun hh => h (aux hs.primeU (lower_large_support η H) hh)),
    not_ne_iff.mp (fun hh => h (aux hs.prime (upper_large_support η H) hh)),
    not_ne_iff.mp (fun hh => h (aux hs.primeU (upper_large_support η H) hh)),
    sub_zero,add_zero] at hd
  exact hd rfl

lemma point (hs : Seed e η H l u) (hD : 1 < upperD H) (hZ : upperZ H < upperD H)
    {m : ℕ} (hm : m ≠ 0) :
    divisorSum (wt η H l u) m ≤ sieveSetIndicator (upperP η H ∪ upperQ η H) m :=
  (presievedRosser_pointwise (upper_disjoint η H) l u _ _ hs.prime hs.primeU
    (lower_large_support η H) (upper_large_support η H) hm
    ⟨hs.pointwise m hm,hs.pointU m hm⟩
    (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (upperQ_info hp).1)
      (fun _ hp => (upperQ_info hp).2.2.2.2.trans_lt hZ) hD)).1

lemma coeff (hs : Seed e η H l u) {J : ℕ} (hJ : 2 ≤ J) (n : ℕ) :
    |wt η H l u n| ≤ (J+1:ℝ)*(n.divisors.card:ℝ)^J := by
  by_cases hn : n = 0
  · subst n
    simp [show J ≠ 0 by omega]
  have hcard : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
  refine (presievedRosser_abs_bounds l u _ _ hs.bounded hs.boundU
    (rosserArithmeticWeight_abs_le_one _ _ false) (rosserArithmeticWeight_abs_le_one _ _ true) n).1.trans ?_
  have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  exact mul_le_mul (by linarith) (le_self_pow₀ hcard (by omega)) (by positivity) (by positivity)

private theorem cost (R : ℕ) :
    ∃ J : ℕ, R + 1 ≤ J ∧ 2 ≤ J ∧ ∀ᶠ k : ℕ in atTop, 3 * wholeRosserCost k R ≤ (1 + (k : ℝ)) ^ J := by
  obtain ⟨C, _, hbound⟩ := rosserWholeCost_dyadic R
  let j := (R + 1) ^ 2
  let J := max (R + 1) (j + 2)
  refine ⟨J, le_max_left _ _, by unfold J; omega, ?_⟩
  filter_upwards [eventually_ge_atTop (⌈3*C⌉₊ : ℕ)] with k hk
  have hc : 3*C ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  calc
    _ ≤ 3*C * (1 + (k : ℝ)) ^ j := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbound k) (by norm_num)
    _ ≤ (1 + (k : ℝ)) * (1 + (k : ℝ)) ^ j :=
      mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
    _ = (1 + (k : ℝ)) ^ (j + 1) := (pow_succ' _ _).symm
    _ ≤ (1 + (k : ℝ)) ^ J :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by unfold J; omega)

theorem splittings (e : ℝ) (hη : 0 < η) (hη' : η < 1 / 100000) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
      ∀ l u : ArithmeticFunction ℝ, Seed e η L l u → upperZ L ^ 2 ≤ upperD L → APSplit J k (wt η L l u) := by
  let R := ⌈1 / (η/2)⌉₊
  obtain ⟨J,hJ,hJ2,hcost⟩ := cost R
  refine ⟨J,hJ2,?_⟩
  filter_upwards [hcost,FIGold.split_budget R,eventually_ge_atTop (2:ℕ),
    (dyadicFloorPower_tendsto (by norm_num : 0 < (5299/10000:ℝ)/2)).eventually_ge_atTop 2]
    with k hc hbud hk hd
  intro L _ hl hu l u hs hz x hx hxt
  have h4 : 4 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  have h2 : 2 ≤ L := by omega
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hH : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2^k)
  have hD : 2 ≤ upperD L :=
    hd.trans (Nat.floor_mono (FIGold.half_power h2 hl (by norm_num)))
  have hDN : upperD L ≤ 2^k := (Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (5299/10000:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))).trans hu
  have hPr (p : ℕ) (hp : p ∈ upperQ η L) :
      p.Prime ∧ ((2 ^ k : ℕ) : ℝ) ^ (η/2) ≤ p ∧ p ≤ 2 ^ k := by
    obtain ⟨hpr,_,_,hlo,hhi⟩ := upperQ_info hp
    refine ⟨hpr,(FIGold.half_power h2 hl hη.le).trans hlo,hhi.trans (le_trans ?_ hu)⟩
    exact Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le h1
      (by norm_num : (2649/10000:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hA : upperA L ≤ dyadicFloorPower x k := Nat.floor_mono
    ((Real.rpow_le_rpow (Nat.cast_nonneg L) (Nat.cast_le.mpr hu) (hη.trans hη').le).trans
      (Real.rpow_le_rpow_of_exponent_le hH (le_trans (by norm_num) hx)))
  have hB : 1 ≤ dyadicFloorPower (53/100-x) k :=
    Nat.le_floor (Real.one_le_rpow hH (sub_nonneg.mpr hxt))


  have he := presievedLower_real_expansion (by positivity : 0 < η/2) hD hDN
    (le_refl R) (upperQ η L) hPr (fun _ hp =>
      (Nat.pow_le_pow_left (upperQ_info hp).2.2.2.2 2).trans hz)
    (hbud L hu x (le_trans (by norm_num) hx) hxt) l u (highModuli k) hA hB
    (fun n hn => hs.support n (fun hp => hn.not_ge hp.2))
    (fun n hn => hs.suppU n (fun hp => hn.not_ge hp.2)) hs.bounded hs.boundU
  exact (he.exponent_mono (Nat.succ_pos _) hJ).cost_mono hc

end OaildInterior
