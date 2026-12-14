import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MainPrice
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MainTerm
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.CountSaving
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkPriceFactors

/- MainRosser -/
section

/-!
Uniform lower estimate at the marked levels. Each cell has a fixed lower
sieve parameter, strictly between the exponent used to value the cell and
the exponent of its floor. This permits separate choices of the local
error, before the sieve parameter η and the rounded labels are given.
The normalization follows the first interval of the delay equation as in
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LayerMass.
-/

namespace BB.Main
noncomputable section
open Finset Filter WangSieve WangS4 Dyadic2k.RI MathlibNt.SieveTheory Wang2

open private cell partition nonneg in_band
  rect rect_lower sum_lower upper_triangle from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MainPrice

private lemma factor {x : ℝ} (hx : 0.18 ≤ x) (hy : x ≤ 0.3) :
    densityLimit (9/100) * suzukiContinuousLowerFactor (x / (9/100)) = 2 * rate x := by
  have h : x / (9/100) * suzukiContinuousLowerFactor (x / (9/100)) =
      2 * Real.exp Real.eulerMascheroniConstant * Real.log (x/(9/100)-1) := by
    have he := suzuki_delay.minus_first (x/(9/100)) (by linarith) (by linarith)
    rw [rosserSieveAmplitude_eq] at he
    exact he
  have xp : 0 < x := by linarith
  unfold densityLimit rate
  rw [Real.exp_neg]
  field_simp at h ⊢
  linarith only [h]

private def raw (N : ℕ) (η x : ℝ) :=
  oddTotientMass ⌊(N:ℝ)^x⌋₊ (rosserArithmeticWeight (band η (9/100) N) ⌊(N:ℝ)^x⌋₊ false)

private lemma full_cell {x : ℝ} (hx : 0.18 ≤ x) (hy : x ≤ 0.29) :
    ∀ᶠ N : ℕ in atTop, ∀ η θ : ℝ, x + 0.00009 ≤ θ →
      2 * rate x * rosserDensityProduct (band η (9/100) N) ≤
        densityLimit (9/100) * raw N η θ := by
  let s := (x + 0.00005)/(9/100)
  let e := suzukiContinuousLowerFactor s - 2 * rate x / densityLimit (9/100)
  have hs : 2 ≤ s := by unfold s; linarith
  have hs' : 0 < s := by linarith
  have hd : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  have he : 0 < e := by
    unfold e s
    rw [sub_pos,div_lt_iff₀ hd,mul_comm _ (densityLimit _),factor (by linarith) (by linarith)]
    exact mul_lt_mul_of_pos_left (rate_strict hx (by linarith) (by linarith)) (by norm_num)
  obtain ⟨D₀,hD⟩ := eventually_atTop.mp (rosser_lower_density hs he)
  have hc := band_cut (b:=x+0.00009) (by norm_num : (0:ℝ) ≤ 9/100) hs' (by unfold s; linarith)
  filter_upwards [hc, (floor_power_tendsto (by linarith : 0 < x+0.00009)).eventually_ge_atTop D₀,
    eventually_ge_atTop 1] with N hc' hm hn η θ hθ
  have hle : ⌊(N:ℝ)^(x+0.00009)⌋₊ ≤ ⌊(N:ℝ)^θ⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hθ)
  have hr := hD _ (hm.trans hle) (band η (9/100) N) (fun _ hp => band_gt hp)
    (fun p hp => (hc' η p hp).trans_le (Nat.ceil_mono
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hd.le)
  unfold e
  rw [sub_sub_cancel, mul_left_comm, mul_div_cancel₀ _ hd.ne', mul_comm]

private lemma all_cells :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ range 128, ∀ j ∈ range 128,
      ∀ η θ : ℝ, gap i j + 0.00009 ≤ θ →
        2 * rate (gap i j) * rosserDensityProduct (band η (9/100) N) ≤
          densityLimit (9/100) * raw N η θ := by
  refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
  apply full_cell (gap_range (mem_range.mp hi) (mem_range.mp hj)).1
  unfold gap
  linarith [edge_low,edge_mono.monotone (Nat.zero_le (i+1)),
    edge_mono.monotone (Nat.zero_le (j+1))]

private def pair (N : ℕ) (η : ℝ) (t : ℕ → ℝ) (p q : ℕ) :=
  phiWeight p * phiWeight q * densityLimit (9/100) * raw N η (0.59490-t p-t q) / 2

private lemma pair_rect {N i j : ℕ} (hN : 1 < N) (hi : i < 128) (hj : j < 128)
    (η : ℝ) (t : ℕ → ℝ) (ht : ∀ p ∈ marks N (31/200) (25/128),
      Real.log p / Real.log N ≤ t p ∧ t p ≤ Real.log p / Real.log N + 1/10^6)
    (hc : ∀ θ : ℝ, gap i j + 0.00009 ≤ θ →
        2 * rate (gap i j) * rosserDensityProduct (band η (9/100) N) ≤
          densityLimit (9/100) * raw N η θ) :
    rect N i j * rosserDensityProduct (band η (9/100) N) ≤
      ∑ p ∈ cell N i, ∑ q ∈ cell N j, if p = q then 0 else pair N η t p q := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (rect_lower N i j (rate_nonneg (gap_range hi hj).1)) (density_band_nonneg _ _ _)) ?_
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [sum_mul]
  refine sum_le_sum fun q hq => ?_
  by_cases h : p = q
  · simp [h]
  rw [ite_eq_right h, ite_eq_right h]
  obtain ⟨hp₁,hp₂⟩ := in_band hN hi hp
  obtain ⟨hq₁,hq₂⟩ := in_band hN hj hq
  have hr := hc (0.59490-t p-t q) (by
    unfold gap
    linarith [(ht p hp₁).2,(ht q hq₁).2])
  unfold pair
  linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg (nonneg hp) (nonneg hq))]

private theorem pair_lower :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ t : ℕ → ℝ,
      (∀ p ∈ marks N (31/200) (25/128),
        Real.log p / Real.log N ≤ t p ∧ t p ≤ Real.log p / Real.log N + 1/10^6) →
      0.23385 * rosserDensityProduct (band η (9/100) N) ≤
        ∑ p ∈ marks N (31/200) (25/128), ∑ q ∈ marks N (31/200) (25/128),
          if p = q then 0 else pair N η t p q := by
  have hlim := sum_lower (range 128) (fun _ h => mem_range.mp h) (by with_reducible exact grid_lower)
  filter_upwards [eventually_gt_atTop 1,hlim,all_cells] with N hN hv hc η t ht
  refine le_trans (mul_le_mul_of_nonneg_right hv (density_band_nonneg _ _ _)) ?_
  rw [sum_mul,partition hN]
  refine sum_le_sum fun i hi => ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum (s := range 128) (fun j hj =>
    pair_rect hN (mem_range.mp hi) (mem_range.mp hj) η t ht (hc i hi j hj η))) ?_
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl (fun p _ => (partition hN _).symm))

private theorem raw_lower :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ t : ℕ → ℝ,
      (∀ p ∈ marks N (31/200) (25/128),
        Real.log p / Real.log N ≤ t p ∧ t p ≤ Real.log p / Real.log N + 1/10^6) →
      0.23385 * rosserDensityProduct (band η (9/100) N) ≤
        ∑ p ∈ marks N (31/200) (25/128), ∑ q ∈ (marks N (31/200) (25/128)).filter (p < ·),
          phiWeight p * phiWeight q * densityLimit (9/100) * raw N η (0.59490-t p-t q) := by
  filter_upwards [pair_lower] with N hN η t ht
  have hs p q : pair N η t p q = pair N η t q p := by
    unfold pair
    rw [show (0.59490:ℝ) - t p - t q = 0.59490 - t q - t p by ring, mul_comm (phiWeight p)]
  refine (hN η t ht).trans_eq ((upper_triangle _ _ hs).trans ?_)
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  unfold pair
  ring

theorem pruned_lower :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ η : ℝ, η ≤ 1/10^10 → ∀ t : ℕ → ℝ,
        (∀ p ∈ marks N (31/200) (25/128),
          Real.log p / Real.log N ≤ t p ∧ t p ≤ Real.log p / Real.log N + 1/10^6) →
        0.2288 * rosserDensityProduct (band η (9/100) N) ≤
          ∑ p ∈ marks N (31/200) (25/128),
            ∑ q ∈ (marks N (31/200) (25/128)).filter (p < ·),
              phiWeight p * phiWeight q * densityLimit (9/100) *
                oddTotientMass ⌊(N:ℝ)^(0.59490-t p-t q)⌋₊
                  (Sort.outer (Fee.pass (t p) (t q)) false k
                    ⌊(N:ℝ)^(0.59490-t p-t q)⌋₊ (band η (9/100) N)) := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp raw_lower
  filter_upwards [Fee.pruned_mass, eventually_ge_atTop (2*N₀)] with k hf hk N hN hl hu η hη t ht
  have hn : N₀ ≤ N := by have := Nat.lt_two_pow_self (n:=k); omega
  have hD : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  have hs := mul_le_mul_of_nonneg_right (hf N hN hl hu η hη t ht) hD.le
  rw [mul_right_comm,div_mul_cancel₀ _ hD.ne'] at hs
  have hr := h₀ N hn η t ht
  have ha := sub_le_sub hr hs
  rw [← sub_mul,show (0.23385:ℝ) - 0.00505 = 0.2288 by norm_num] at ha
  refine ha.trans_eq ?_
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold Fee.lossTerm raw
  dsimp only
  ring

end
end BB.Main

end

/- MarkAux -/
section

/-! The correction uses an upper sieve at a shorter cutoff. -/

open WangSieve WangS4 Dyadic2k.RI Finset
open Wang2.Pack (Weight)
noncomputable section
namespace BB.Count

def repair (η : ℝ) (N : ℕ) : Weight :=
  rosserArithmeticWeight (band η 0.03 N) ⌊(N:ℝ)^(0.095:ℝ)⌋₊ true

def fixPair (η : ℝ) (N : ℕ) (seed : Weight) (p q : ℕ) : Weight :=
  seed * ((mark p * mark q) * repair η N)

def fixFull (η : ℝ) (N : ℕ) (seed : Weight) : Weight :=
  let M := marks N (31/200) (25/128)
  ∑ p ∈ M, ∑ q ∈ M with p < q, fixPair η N seed p q

end BB.Count
end

end

/- MarkPrice -/
section

/-! Passing from the fixed-bin lower mass to the complete marked price. -/

open WangSieve WangS4 Dyadic2k.RI Finset Filter
open Wang2.Pack (Weight)
namespace BB.Count

theorem price_full {k N : ℕ} {η : ℝ} {seed : Weight}
    (hN : 2 ≤ N) (hu : N ≤ 2^k) (hη : η ≤ 1/10^10) (hs : Seed η N seed)
    (hl : ∀ p ∈ marks N (31/200) (25/128), 0.155 ≤ Mark.up k p) :
    densityLimit (9/100) * Price k (full η k N seed) =
      oddTotientMass (smallLevel N) seed *
        ∑ p ∈ marks N (31/200) (25/128),
          ∑ q ∈ (marks N (31/200) (25/128)).filter (p < ·),
            phiWeight p * phiWeight q * densityLimit (9/100) *
              oddTotientMass ⌊(N:ℝ)^(0.59490-Mark.up k p-Mark.up k q)⌋₊
                (Wang2.Sort.outer (Fee.pass (Mark.up k p) (Mark.up k q)) false k
                  ⌊(N:ℝ)^(0.59490-Mark.up k p-Mark.up k q)⌋₊ (band η (9/100) N)) := by
  rw [full]
  simp only [price_sum,mul_sum]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq' => ?_
  obtain ⟨hq,hpq⟩ := mem_filter.mp hq'
  let D := ⌊(N:ℝ)^(0.59490-Mark.up k p-Mark.up k q)⌋₊
  let P := band η (9/100) N
  let test := Fee.pass (Mark.up k p) (Mark.up k q)
  let g := Wang2.Sort.outer test false k D P
  have hP : ∀ r ∈ P, Nat.Prime r ∧ Odd r := fun _ h => band_info h
  have hpr : HasPrimeSupport P g := fun _ h =>
    (Wang2.Cut.weight_support (Wang2.Sort.allow k test) P D hP h).2.2.2
  have hsup : Supported D g := by
    intro n hn
    by_contra hg
    obtain ⟨_,ho,hD,_⟩ := Wang2.Cut.weight_support (Wang2.Sort.allow k test) P D hP hg
    exact hn ⟨ho,hD.le⟩
  have h := price_factors hN hu hp hq hpq (by linarith : η ≤ 9/100) le_rfl
    (by linarith [hl p hp,hl q hq] : 0.59490-Mark.up k p-Mark.up k q ≤ 0.5) hs hsup hpr
  change densityLimit (9/100) * Price k (seed * ((mark p * mark q) * g)) =
    oddTotientMass (smallLevel N) seed * (phiWeight p * phiWeight q * densityLimit (9/100) *
      oddTotientMass D g)
  rw [h]
  dsimp only [D]
  ring

theorem price_lower :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Wang2.Pack.Weight}, η ≤ 1/10^10 → SeedPair η e N a b →
        0.2288 * rosserDensityProduct (primeSet (9/100) N) ≤
          densityLimit (9/100) * Price k (full η k N b) := by
  filter_upwards [Main.pruned_lower, Mark.up_bounds, Mark.up_range] with
    k hm hb hr N hN hl hu η e a b hη hs
  have hlower := hm N hN hl hu η hη (Mark.up k) (hb N hN hl hu)
  rw [price_full hN hu hη hs.upper (fun p hp => (hr N hN hl hu p hp).1),
    ← density_split (by omega : 1 ≤ N) (by linarith : η ≤ 9/100), mul_left_comm]
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 0.2288) (density_band_nonneg η (9/100) N)
  exact mul_le_mul hs.massV hlower hn ((density_nonneg η N).trans hs.massV)

end BB.Count

end

/- MarkFixPrice -/
section

/-! Cost of replacing the small-prime weights in the correction term. -/

open WangSieve WangS4 Dyadic2k.RI Finset Filter
open Wang2.Pack (Weight)
noncomputable section
namespace BB.Count

private def pairMass (N : ℕ) : ℝ :=
  let M := marks N (31/200) (25/128)
  ∑ p ∈ M, ∑ q ∈ M with p < q, phiWeight p * phiWeight q

private theorem pairs_small : ∀ᶠ N : ℕ in atTop, 0 ≤ pairMass N ∧ pairMass N ≤ 1/9 := by
  have hlog : Real.log ((25/128)/(31/200)) < 1/3 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (25/128)/(31/200))).trans_lt
      (by norm_num)
  have ht := Main.tendsto_marks (by norm_num : (0:ℝ) < 31/200)
    (by norm_num : (31/200:ℝ) ≤ 25/128) (by norm_num)
  filter_upwards [ht.eventually_le_const hlog] with N h
  let M := marks N (31/200) (25/128)
  have hn (p : ℕ) (hp : p ∈ M) : 0 ≤ phiWeight p := by
    obtain ⟨_,hpr,ho,_⟩ := mem_marks.mp hp
    exact (phiWeight_bounds (hpr.odd_iff.mp ho)).1
  refine ⟨sum_nonneg fun p hp => sum_nonneg fun q hq =>
    mul_nonneg (hn p hp) (hn q (mem_filter.mp hq).1), ?_⟩
  calc
    pairMass N ≤ ∑ p ∈ M, ∑ q ∈ M, phiWeight p * phiWeight q :=
      sum_le_sum fun p hp => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun q hq _ => mul_nonneg (hn p hp) (hn q hq))
    _ = (∑ p ∈ M, phiWeight p) * (∑ q ∈ M, phiWeight q) := by
      rw [sum_mul_sum]
    _ ≤ (1/3:ℝ)*(1/3) := mul_le_mul h h (sum_nonneg hn) (by norm_num)
    _ = 1/9 := by norm_num

private theorem price_fix_eq {k N : ℕ} {η : ℝ} {seed : Weight}
    (hN : 2 ≤ N) (hu : N ≤ 2^k) (hη : η ≤ 1/10^10) (hs : Seed η N seed) :
    Price k (fixFull η N seed) = oddTotientMass (smallLevel N) seed *
      (pairMass N * oddTotientMass ⌊(N:ℝ)^(0.095:ℝ)⌋₊ (repair η N)) := by
  have hp : ∀ p ∈ band η 0.03 N, Nat.Prime p ∧ Odd p := fun _ h => band_info h
  have hf : Supported ⌊(N:ℝ)^(0.095:ℝ)⌋₊ (repair η N) :=
    rosser_support hp le_rfl
  have hf' : HasPrimeSupport (band η 0.03 N) (repair η N) := fun _ h =>
    (rosserArithmeticWeight_support _ _ true hp h).2.2.2
  simp only [fixFull,price_sum,pairMass,sum_mul,mul_sum]
  refine sum_congr rfl fun p h => sum_congr rfl fun q hq => ?_
  rw [fixPair,price_factors hN hu h (mem_filter.mp hq).1 (mem_filter.mp hq).2
    (by linarith : η ≤ 0.03) (by norm_num) (by norm_num : (0.095:ℝ) ≤ 0.5) hs hf hf']
  ring

private lemma exp_bound {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 3 :=
  (Real.exp_le_exp.mpr hx).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

private lemma seed_gap {η e : ℝ} {N : ℕ} {a b : Weight}
    (he : 0 < e) (he' : e ≤ 0.01) (hs : SeedPair η e N a b) :
    oddTotientMass (smallLevel N) b - oddTotientMass (smallLevel N) a ≤
      6 * e * rosserDensityProduct (primeSet η N) := by
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-e)) (Real.exp_pos e).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at ht
  refine (sub_le_sub hs.massU hs.massL).trans ?_
  rw [← mul_sub, mul_comm (6*e)]
  apply mul_le_mul_of_nonneg_left _ (density_nonneg η N)
  linarith only [ht,mul_le_mul_of_nonneg_left (exp_bound (by linarith : e ≤ 1)) he.le]

private lemma repair_bound :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass ⌊(N:ℝ)^(0.095:ℝ)⌋₊ (repair η N) ≤
        rosserDensityProduct (band η 0.03 N) * 3 := by
  have ht := band_upper_mass (by norm_num : (0:ℝ) < 0.03)
    (by norm_num : (0.03:ℝ)*3 < 0.095) (by norm_num : (0:ℝ) < 1)
  filter_upwards [ht] with N h η
  apply (h η).trans
  apply mul_le_mul_of_nonneg_left _ (density_band_nonneg η 0.03 N)
  unfold upperThree
  linarith only [exp_bound (Real.eulerMascheroniConstant_lt_two_thirds.trans_le
    (by norm_num)).le]

theorem price_fix :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Wang2.Pack.Weight}, η ≤ 1/10^10 → 0 < e → e ≤ 0.01 →
        SeedPair η e N a b →
        Price k (fixFull η N b) - Price k (fixFull η N a) ≤
          3 * e * rosserDensityProduct (primeSet 0.03 N) := by
  filter_upwards [eventually_on_block pairs_small,eventually_on_block repair_bound] with
    k hp hr N hN hl hu η e a b hη he he' hs
  have hV := density_nonneg η N
  have hB := density_band_nonneg η 0.03 N
  have hU := mul_nonneg hB (by norm_num : (0:ℝ) ≤ 3)
  have h₁ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hr N hl η) (hp N hl).1).trans
      (mul_le_mul_of_nonneg_right (hp N hl).2 hU)) (sub_nonneg.mpr hs.massLU)
  rw [price_fix_eq hN hu hη hs.upper,price_fix_eq hN hu hη hs.lower,← sub_mul,
    ← density_split (by omega : 1 ≤ N) (by linarith : η ≤ 0.03)]
  refine h₁.trans ((mul_le_mul_of_nonneg_right (seed_gap he he' hs)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/9) hU)).trans ?_)
  linarith only [mul_nonneg he.le (mul_nonneg hV hB)]

end BB.Count
end

end
