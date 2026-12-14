import Mathlib
import Conjectures.Goldbach.KcOmegaShiftOddBetahat
import Conjectures.Goldbach.AdlemanHeathBrown1985FltFirstCaseInfinitelyManyPrimes.Wendt
import Conjectures.Goldbach.AdlemanHeathBrown1985FltFirstCaseInfinitelyManyPrimes.Germain

open scoped BigOperators
open KcOmegaShiftEven KcOmegaShiftOdd

namespace AdlemanHB

/- The central sieve set and its mass normalization come from ShuxuanXu's
   BakerHarman1998ShiftedPrimeLargestFactor0Part677, revision a432304ac.
   Keeping the marking factors preserves their lower prime-factor cutoff. -/

private noncomputable def threshold (index : ℕ) : ℝ := if 7 ≤ index then 1 / 36 else 0

private theorem threshold_mono : Monotone threshold := by
  intro lower upper hle
  by_cases hl : 7 ≤ lower
  · simp only [threshold, ite_eq_left hl, ite_eq_left (hl.trans hle), le_refl]
  · rw [show threshold lower = 0 from ite_eq_right hl]
    unfold threshold
    split <;> norm_num

private theorem mass_pos_of_vector {rank : ℕ} {weight : ℕ → ℝ} (vector : Fin rank → ℕ)
    (hrange : ∀ index, vector index < rank + 1)
    (hsum : ∑ index, vector index ≤ rank) (hgood : ¬ isBadOcc rank vector)
    (hinc : ∀ index : Fin rank, 0 ≤ weight ((index : ℕ) + 1) - weight index)
    (hprod : 0 < ∏ index : Fin rank, (weight ((index : ℕ) + 1) - weight index) ^ vector index)
    (hout : 0 < 1 - weight rank) : 0 < multinomGood rank weight := by
  classical
  have hfac (num : ℕ) : 0 < (Nat.factorial num : ℝ) := by exact_mod_cast Nat.factorial_pos num
  unfold multinomGood
  refine Finset.sum_pos' (fun other _ => ?_) ⟨vector, Fintype.mem_piFinset.mpr
    (fun index => Finset.mem_range.mpr (hrange index)), ?_⟩
  · split_ifs
    · unfold multinomTerm
      exact mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun index _ => pow_nonneg (hinc index) _)) (pow_nonneg hout.le _)
    · exact le_rfl
  · rw [ite_eq_left ⟨hsum, hgood⟩]
    unfold multinomTerm
    exact mul_pos (mul_pos (div_pos (hfac _)
      (mul_pos (Finset.prod_pos fun _ _ => hfac _) (hfac _))) hprod) (pow_pos hout _)

private theorem mass_pos {rank : ℕ} (hrank : 7 ≤ rank) : 0 < multinomGood rank threshold := by
  classical
  let bucket : Fin rank := ⟨6, by omega⟩
  let hits : Fin rank → ℕ := fun index => if index = bucket then rank else 0
  have hrange (index : Fin rank) : hits index < rank + 1 := by
    dsimp only [hits]
    split <;> omega
  have hsum : ∑ index : Fin rank, hits index = rank := by simp [hits]
  have hbad : ¬ isBadOcc rank hits := by
    intro hbad
    have hlast := hbad.2 rank (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hall : Finset.univ.filter (fun index : Fin rank => (index : ℕ) < rank) = Finset.univ :=
      Finset.filter_true_of_mem (fun index _ => index.isLt)
    rw [hall, hsum] at hlast
    omega
  have hinc (index : Fin rank) : 0 ≤ threshold ((index : ℕ) + 1) - threshold (index : ℕ) :=
    sub_nonneg.mpr (threshold_mono (Nat.le_succ _))
  have hweight : 0 < ∏ index : Fin rank,
      (threshold ((index : ℕ) + 1) - threshold (index : ℕ)) ^ hits index := by
    apply Finset.prod_pos
    intro index _
    by_cases heq : index = bucket
    · subst index
      apply pow_pos
      norm_num [bucket, threshold]
    · simp [hits, heq]
  exact mass_pos_of_vector (weight := threshold) hits hrange hsum.le hbad hinc
    hweight (by norm_num [threshold, hrank])


def Central (X q : ℕ) : Prop :=
  q.Prime ∧ X ≤ 4*q ∧ ∃ k p : ℕ, 2 ≤ k ∧ Even k ∧ ¬ 3 ∣ k ∧ k^4 ≤ X ∧ p.Prime ∧ q = k*p+1

set_option maxHeartbeats 1800000 in
private theorem supply {rank : ℕ} (hrank : 7 ≤ rank) :
    ∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
    ∃ S : Finset ℕ, c*(X:ℝ)/(Real.log (X:ℝ))^2 ≤ S.card ∧ ∀ q ∈ S, Central X q := by
  classical
  have hzero (index : ℕ) (hindex : index < 7) : threshold index = 0 :=
    ite_eq_right (Nat.not_le_of_lt hindex)
  have hpos (index : ℕ) (hindex : index ∈ Finset.Icc 7 rank) : 0 < threshold index := by
    norm_num [threshold, (Finset.mem_Icc.mp hindex).1]
  have hlt (index : ℕ) (hindex : index ∈ Finset.Icc 7 rank) : threshold index < gamma index := by
    have hlow := (Finset.mem_Icc.mp hindex).1
    exact lt_of_lt_of_le (show threshold index < gamma 7 by norm_num [threshold, hlow, gamma])
      (gamma_mono hlow)
  have hmono (index : ℕ) (_ : index ∈ Finset.Icc 7 (rank - 1)) :
      threshold index ≤ threshold (index + 1) := threshold_mono (Nat.le_succ _)
  let mass := multinomGood rank threshold
  have htau : 0 < mass / 4 := div_pos (mass_pos hrank) (by norm_num)
  obtain ⟨exponent, hexp, hexp', htot⟩ :=
    sum_inv_totient_Munion_close hrank hzero hpos hlt hmono
      (τ := (mass / 4) / 8) (div_pos htau (by norm_num))
  obtain ⟨base, hbase, hmid⟩ :=
    count_mid_shift_bounds_odd (b := 1) (by norm_num) ⟨0, by norm_num⟩
      hrank hzero hpos hlt hmono hexp hexp'
      (δd := 1 / 200) (by norm_num) le_rfl htau
  obtain ⟨midMin, hmidMin⟩ := hmid base le_rfl (1 / 4) (by norm_num) le_rfl
    (htot exponent le_rfl hexp' base (1 / 200) hbase (by norm_num) le_rfl)
  obtain ⟨auxMin, hauxMin⟩ :=
    Munion_properties hrank hpos hlt hmono hbase hexp hexp'
      (δd := 1 / 200) (by norm_num) le_rfl (η := 1 / 4) (by norm_num) le_rfl
  let coeff : ℝ := (1 - 1 / 4) * mass - mass / 4
  have hcoeff : 0 < coeff := by dsimp only [coeff]; linarith only [htau]
  let c : ℝ := coeff * (Sb 1 / 2) / (Nat.factorial rank : ℝ)
  have hc : 0 < c := div_pos (mul_pos hcoeff (div_pos (Sb_pos 1) (by norm_num))) (by positivity)
  obtain ⟨logMin, hlogMin⟩ := exists_nat_gt (Real.exp (Real.exp 1))
  refine ⟨c, hc, max (max midMin auxMin) (max 1024 logMin), by omega, ?_⟩
  intro bound hbound
  have hmidB : midMin ≤ bound := by omega
  have hauxB : auxMin ≤ bound := by omega
  have hbpos : 0 < (bound : ℝ) := by exact_mod_cast (show 0 < bound by omega)
  have hexp : Real.exp (Real.exp 1) ≤ (bound : ℝ) :=
    hlogMin.le.trans (by exact_mod_cast (show logMin ≤ bound by omega))
  have hlog := (Real.le_log_iff_exp_le hbpos).2 hexp
  have hloglog : 1 ≤ Real.log (Real.log (bound : ℝ)) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hlog)).2 hlog
  have hpow : 1 ≤ (Real.log (Real.log (bound : ℝ))) ^ rank := one_le_pow₀ hloglog
  -- Above the logarithmic cutoff, the seventh-rank estimate retains its full counting scale.
  have hnorm : c * (bound : ℝ) / (Real.log (bound : ℝ)) ^ 2 ≤
      coeff * HbOdd 1 (rank + 2) bound := by
    calc
      _ ≤ (c * (bound : ℝ) / (Real.log (bound : ℝ)) ^ 2) *
          (Real.log (Real.log (bound : ℝ))) ^ rank :=
        le_mul_of_one_le_right (by positivity) hpow
      _ = _ := by
        simp only [c, HbOdd, Nat.add_sub_cancel, div_eq_mul_inv, mul_inv_rev]
        ring
  refine ⟨_, hnorm.trans (hmidMin bound hmidB).2.1, ?_⟩
  intro prime hmem
  obtain ⟨hin, hprime, hcentral, _, marker, hmarker, hdvd, hfactor⟩ := Finset.mem_filter.mp hmem
  have htop : prime ≤ bound := by have := Finset.mem_range.mp hin; omega
  have hcent : bound ≤ 4 * prime := by
    exact_mod_cast (show (bound : ℝ) ≤ 4 * (prime : ℝ) by linarith)
  have hp : 256 ≤ prime := by omega
  have hd : Int.natAbs ((prime : ℤ) - 1) = prime - 1 := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ prime)]
    rfl
  rw [hd] at hdvd hfactor
  let factor := (prime - 1) / (2 * marker)
  have hprod : 2 * marker * factor = prime - 1 := Nat.mul_div_cancel' hdvd
  have haux := Naux_le 1 bound
  norm_num at haux
  have hauxSq : (Naux 1 bound : ℝ) ≤ (prime : ℝ) ^ 2 := by
    have hlinear : Naux 1 bound ≤ 9 * prime := by omega
    have hsquare : 9 * prime ≤ prime ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right prime (show 9 ≤ prime by omega)
    exact_mod_cast hlinear.trans hsquare
  have hgood := (hauxMin (Naux 1 bound) (hauxB.trans (by
    have := Naux_ge 1 bound
    omega)))
  have hsize := hgood.2.1 marker hmarker

  have hmarkpos := hgood.1.pos marker hmarker
  have hnodiv : ¬ 3 ∣ marker := by
    intro hd3
    have hpf := hgood.1.pf_lo marker hmarker 3 (Nat.mem_primeFactors.mpr ⟨by decide,hd3,by omega⟩)
    have hlogaux : Real.log (bound:ℝ) ≤ Real.log (Naux 1 bound : ℝ) :=
      Real.log_le_log hbpos (by exact_mod_cast (show bound ≤ Naux 1 bound by have := Naux_ge 1 bound; omega))
    have hlog3 : (3:ℝ) ≤ Real.log (Naux 1 bound : ℝ) := by
      have hm : (3:ℝ) ≤ Real.log (bound:ℝ) := (Real.le_log_iff_exp_le hbpos).2 (by
        have he := Real.exp_one_lt_three
        have he3 : Real.exp 3 < 27 := by
          rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_nat_mul]
          nlinarith [pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide : (3:ℕ)≠0)]
        exact he3.le.trans (by exact_mod_cast (show 27 ≤ bound by omega)))
      exact hm.trans hlogaux
    have hb := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log (Naux 1 bound : ℝ))
      (by linarith only [hbase] : (1:ℝ) ≤ base)
    rw [Real.rpow_one] at hb
    norm_num at hpf
    linarith
  have hq1 : (1:ℝ) ≤ prime := by exact_mod_cast (show 1 ≤ prime by omega)
  have hm8 : (marker:ℝ) ≤ (prime:ℝ) ^ (1/8:ℝ) := calc
    _ ≤ ((prime:ℝ)^2) ^ (2*(1/200:ℝ)) := hsize.trans (Real.rpow_le_rpow (by positivity) hauxSq (by norm_num))
    _ = (prime:ℝ)^((2:ℝ)*(2*(1/200:ℝ))) := by rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ prime)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have h2 : (2:ℝ) ≤ (prime:ℝ)^(1/8:ℝ) := calc
    _ = ((2:ℝ)^8)^(1/8:ℝ) := by rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by norm_num; exact_mod_cast hp) (by norm_num)
  have hk4 : (2*marker)^4 ≤ prime := by
    have hl : (2:ℝ)*marker ≤ (prime:ℝ)^((1:ℝ)/4) := by
      convert mul_le_mul h2 hm8 (by positivity) (by positivity) using 1
      rw [← Real.rpow_add (by positivity : (0:ℝ)<prime)]; norm_num
    have hh := pow_le_pow_left₀ (by positivity) hl 4
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ)≤prime)] at hh
    norm_num at hh
    exact_mod_cast hh
  refine ⟨hprime, hcent, 2*marker, factor, by omega, even_two_mul _, ?_, hk4.trans htop, hfactor, by omega⟩
  exact fun hd => (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd |>.elim (by decide) hnodiv

open Filter

private theorem choose_scale (c : ℝ) (hc : 0 < c) (R : ℕ) :
    ∃ t : ℕ, R ≤ t ∧ 2 ≤ t ∧
    (t+1 : ℕ)*(3*t^2 : ℕ) < c*((t:ℝ)^4)/(Real.log ((t:ℝ)^4))^2 := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (s := 1) (by norm_num)).bound
    (show 0 < c/200 by positivity)
  obtain ⟨r,hr⟩ := Filter.eventually_atTop.mp h
  obtain ⟨s,hs⟩ := exists_nat_gt r
  let t := max 2 (max R s)
  have hRt : R ≤ t := (le_max_left ..).trans (le_max_right ..)
  have ht : 2 ≤ t := le_max_left ..
  have htt : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hrt : r ≤ (t:ℝ) := hs.le.trans (by exact_mod_cast (le_max_right R s).trans (le_max_right 2 (max R s)))
  have hlog := hr (t:ℝ) hrt
  have hlogpos := Real.log_pos htt
  have hx : (Real.log (t:ℝ))^2 ≤ c/200*(t:ℝ) := by
    simpa [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (t:ℝ))] using hlog
  refine ⟨t,hRt,ht,?_⟩
  push_cast
  rw [Real.log_pow]
  apply (lt_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (2*(t:ℝ))*(3*(t:ℝ)^2)*(4*Real.log (t:ℝ))^2 := by gcongr <;> norm_num <;> linarith
    _ = (96*(t:ℝ)^3)*(Real.log (t:ℝ))^2 := by ring
    _ ≤ (96*(t:ℝ)^3)*(c/200*(t:ℝ)) := by gcongr
    _ < _ := by nlinarith [mul_pos hc (pow_pos (lt_trans zero_lt_one htt) 4)]

private theorem get_auxiliary (N : ℕ) :
    ∃ p q k : ℕ, N ≤ p ∧ 3 ≤ p ∧ p.Prime ∧ q.Prime ∧ 2 ≤ k ∧ Even k ∧
      ¬ 3 ∣ k ∧ q = k*p+1 ∧ q ∉ exceptions k := by
  classical
  obtain ⟨c,hc,X₀,_,hS⟩ := supply (rank := 7) le_rfl
  obtain ⟨t,ht,ht2,hcard⟩ := choose_scale c hc (max X₀ (4*(N+3)+8))
  have hX : X₀ ≤ t^4 := (le_max_left ..).trans (ht.trans (Nat.le_self_pow (by decide) _))
  obtain ⟨S,hs,hcentral⟩ := hS (t^4) hX
  let I := (Finset.range (t+1)).filter (fun k : ℕ => 2 ≤ k ∧ ¬3 ∣ k)
  let B := I.biUnion exceptions
  have hB : B.card ≤ (t+1)*(3*t^2) := calc
    _ ≤ ∑ k ∈ I, (exceptions k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ I, 3*t^2 := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk1, hk2, hk3⟩ := Finset.mem_filter.mp hk
      exact (exceptions_card hk2 hk3).trans (by gcongr; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk1))
    _ ≤ _ := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset ..)).trans_eq (Finset.card_range ..))
  have hBS : B.card < S.card := by
    push_cast at hs hcard
    exact_mod_cast (show (B.card:ℝ) < S.card by exact (by exact_mod_cast hB : (B.card:ℝ) ≤ ((t:ℝ)+1)*(3*(t:ℝ)^2)).trans_lt (hcard.trans_le hs))
  obtain ⟨q,hq,hqB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBS
  obtain ⟨hqPrime,hlo,k,p,hk,hEven,h3,hk4,hp,heq⟩ := hcentral q hq
  have hkt : k ≤ t := by
    by_contra! hn
    exact (not_lt_of_ge hk4) (Nat.pow_lt_pow_left hn (by decide))
  have hmin : max N 3 ≤ p := by
    by_contra! hsmall
    have hpN : p ≤ N+3 := hsmall.le.trans (max_le (by omega) (by omega))
    have hb : q ≤ t*(N+3)+1 := by rw [heq]; gcongr
    have hscale : 4*(N+3)+8 ≤ t := (le_max_right ..).trans ht
    have h2 : 4*(t*(N+3)) + 8*t ≤ t*t := by nlinarith [Nat.mul_le_mul_left t hscale]
    have h4 : t*t ≤ t^4 := calc
      _ = t^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  refine ⟨p,q,k,(le_max_left ..).trans hmin,(le_max_right ..).trans hmin,hp,hqPrime,hk,hEven,h3,heq,?_⟩
  intro hbad
  exact hqB (Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hk,h3⟩,hbad⟩)

end AdlemanHB

theorem Conjectures.Goldbach.AdlemanHeathBrown1985FltFirstCaseInfinitelyManyPrimes : (letI := Classical.propDecidable;
∀ N : ℕ, ∃ p : ℕ, p ≥ N ∧ Nat.Prime p ∧ p % 2 = 1 ∧
  ∀ x y z : ℤ, ¬((p : ℤ) ∣ x * y * z) → x ^ p + y ^ p ≠ z ^ p) := by
  intro N
  obtain ⟨p,q,k,hpN,hp3,hp,hq,hk,hEven,h3,heq,hgood⟩ := AdlemanHB.get_auxiliary N
  have hodd := hp.odd_of_ne_two (by omega)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hK,hW⟩ := AdlemanHB.valid_exponent hk h3 hq hgood
  exact ⟨p,hpN,hp,Nat.odd_iff.mp hodd,
    AdlemanHB.germain hp hodd (AdlemanHB.no_consecutive (by omega) heq hW)
      (AdlemanHB.exponent_not_power heq hEven hK)⟩
