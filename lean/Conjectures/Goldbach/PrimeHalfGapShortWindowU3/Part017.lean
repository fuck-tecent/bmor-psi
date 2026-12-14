import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part016

/- Dec12FixedDivisor.  -/
section
open Filter Finset
open scoped Topology
namespace PrimeHalfGap
open MovingScale PairProgressions TruePrimeWindow

noncomputable def fixedGapPairDifference (w X _M m : ℕ) : ℝ :=
  ∑ d ∈ Ioc (width X) (2*width X),
    Wheel.weight w d * shiftedPairKernel (MovingScale.cutoff 192 X) m d

private theorem finite_wheel_expansion (w d : ℕ) :
    Wheel.weight w d = Wheel.normalizer w * ∑ T ∈ (Wheel.primes w).powerset,
      (if (∏ p ∈ T,p) ∣ d then (-1:ℝ)^T.card else 0) := by
  classical
  let f := fun p : ℕ => if p ∣ d then (-1:ℝ) else 0
  calc
    _ = Wheel.normalizer w * ∏ p ∈ Wheel.primes w, (1+f p) := by
      unfold Wheel.weight
      split_ifs with hd
      · rw [prod_eq_one (fun p hp => by simp [f, hd p hp]), mul_one]
      · push Not at hd
        obtain ⟨p,hp,hpd⟩ := hd
        rw [prod_eq_zero hp (by simp [f,hpd]), mul_zero]
    _ = _ := by
      rw [prod_one_add]
      congr 1
      apply sum_congr rfl
      intro T hT
      have ht := Wheel.Rough.product_dvd_of_primes T
        (fun p hp => (mem_filter.mp (mem_powerset.mp hT hp)).2) d
      by_cases h : (∏ p ∈ T,p) ∣ d
      · rw [ite_eq_left h, ← prod_const]
        apply prod_congr rfl
        intro p hp
        simp [f,ht.mp h p hp]
      · rw [ite_eq_right h]
        have hn := mt ht.mpr h
        push Not at hn
        obtain ⟨p,hp,hpd⟩ := hn
        exact prod_eq_zero hp (by simp [f,hpd])

theorem fixedGapPair_flat (w X M m : ℕ) :
    fixedGapPairDifference w X M m = Wheel.normalizer w *
      ∑ T ∈ (Wheel.primes w).powerset, (-1:ℝ)^T.card *
        divisorPairContribution (cutoff 192 X) (width X) (∏ p ∈ T,p) m := by
  classical
  simp only [fixedGapPairDifference, finite_wheel_expansion, divisorPairContribution,
    sum_filter, sum_mul, mul_sum, ite_mul, mul_ite, mul_zero, zero_mul, mul_assoc]
  rw [sum_comm]

private theorem fixedGapPair_geometry {w z k : ℕ} (hwz : w ≤ z)
    (hwk : (Wheel.primes w).card < k) :
    (Wheel.primes w).powerset ⊆ pairSubsets z k ∧ Wheel.normalizer w ≤ Wheel.normalizer z := by
  have hsub : Wheel.primes w ⊆ Wheel.primes z := by
    intro p hp
    obtain ⟨hp',hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl hwz hp',hpr⟩
  have hu (p : ℕ) (hp : p ∈ Wheel.primes z) : 1 ≤ (1-1/(p:ℝ))⁻¹ := by
    have hpp : 1<(p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    rw [one_le_inv₀ (sub_pos.mpr ((div_lt_one (by linarith)).mpr hpp))]
    exact sub_le_self _ (by positivity)
  refine ⟨?_,prod_le_prod_of_subset_of_one_le₀ hsub
    (fun p hp => zero_le_one.trans (hu p (hsub hp))) (fun p hp _ => hu p hp)⟩
  intro T hT
  have ht := mem_powerset.mp hT
  exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hsub), (card_le_card ht).trans_lt hwk⟩

private theorem fixedGapPair_normalized {w X M : ℕ} {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) :
    let H := width X
    let z := cutoff 192 X
    let k := depth X
    2 ≤ z → w ≤ z → (Wheel.primes w).card < k →
    (∀ T ∈ pairSubsets z k, let t := ∏ p ∈ T,p
      meanSquare M H (divisorPairContribution z H t) ≤ (H:ℝ)^3*(a/(t.totient:ℝ)+e)^2) →
    meanSquare M H (fixedGapPairDifference w X M) ≤
      (H:ℝ)^3 * (Wheel.normalizer z*(a*(1+Real.log (z:ℝ))^12 + (z:ℝ)^k*e))^2 := by
  intro H z k hz hwz hwk hlocal
  obtain ⟨hs,hn⟩ := fixedGapPair_geometry hwz hwk
  let V := (H:ℝ)*Real.sqrt H
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have V2 : V^2=(H:ℝ)^3 := by dsimp [V]; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  let F := fun (T : Finset ℕ) m =>
    (-1:ℝ)^T.card * divisorPairContribution z H (∏ p ∈ T,p) m
  let E := fun (T : Finset ℕ) => a/((∏ p ∈ T,p).totient:ℝ)+e
  have hE (T : Finset ℕ) : 0 ≤ E T := by dsimp [E]; positivity
  have hsign (T : Finset ℕ) : ((-1:ℝ)^T.card)^2=1 := by rw [pow_right_comm]; norm_num
  have hb := finite_energy_triangle (Wheel.primes w).powerset (centers M H) F (fun T => V*E T)
    (fun T _ => mul_nonneg hV (hE T)) (fun T hT => by
      simp only [F,mul_pow,hsign,one_mul,V2]
      exact hlocal T (hs hT))
  have hsum := (sum_le_sum_of_subset_of_nonneg hs (fun T _ _ => hE T)).trans
    (divisor_cost_bound hz ha he)
  have hnorm := Wheel.Rough.normalizer_nonneg w
  have hpos : 0 ≤ ∑ T ∈ (Wheel.primes w).powerset, E T := sum_nonneg fun T _ => hE T
  unfold meanSquare
  simp_rw [fixedGapPair_flat,mul_pow]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg (Wheel.normalizer w))).trans
  rw [← mul_sum, mul_pow V, ← V2, ← mul_pow (Wheel.normalizer z)]
  calc
    _ = V^2 * (Wheel.normalizer w * ∑ T ∈ (Wheel.primes w).powerset, E T)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul hn hsum hpos (hnorm.trans hn)) 2) (sq_nonneg _)

theorem fixedGapPair_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      ∀ w ≤ cutoff 192 X, (Wheel.primes w).card < depth X →
        meanSquare M (width X) (fixedGapPairDifference w X M) ≤ ε * (width X:ℝ)^3 := by
  classical
  obtain ⟨C,hC,actual⟩ := actual_prime_divisor_mean_square
  obtain ⟨K,hK,comp⟩ := pair_comparison_error_bound hC.le (by positivity : 0 ≤ 2*Real.pi)
  let J := 48*K+288
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hsq := (pair_all_rate_limits J hJ).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hsq
  simp only [divisorBudget,Nat.cast_pow] at hsq
  filter_upwards [pair_large_geometry, hsq.eventually (gt_mem_nhds hε)] with X hg hx
  obtain ⟨hX,hH,hHX,hV,hz,hnorm,hlog,hsets⟩ := hg
  intro M hXM hMX w hwz hwk
  have hn := Wheel.Rough.normalizer_nonneg (cutoff 192 X)
  have hlog' := Real.log_natCast_nonneg X
  have ha' : 0 ≤ pairRateA J X := by unfold pairRateA; positivity
  have he' : 0 ≤ pairRateE J X := by unfold pairRateE; positivity
  refine (fixedGapPair_normalized ha' he' hz hwz hwk ?_).trans
    ((mul_le_mul_of_nonneg_left hx.le (by positivity : 0 ≤ (width X:ℝ)^3)).trans_eq (mul_comm _ _))
  intro T hT
  let H := width X
  let z := cutoff 192 X
  let k := depth X
  let V := cutoff 32 X
  let t := ∏ p ∈ T,p
  let N := cyclicLength H t V
  let L := Real.log (X:ℝ)
  let c := Wheel.normalizer z
  let A := c*(((z:ℝ)+1)^6/(2:ℝ)^k)+1/(z:ℝ)
  let W := (1+c)*(1+(z:ℝ)^k)*(X:ℝ)^(8/15:ℝ)*(1+Real.log (2*(X:ℝ)))^2
  let δ := comparisonError C (2*Real.pi) X z k t N
  obtain ⟨ht,hfit,hmod,hcover⟩ := hsets T hT
  have hN : t*N ≤ 7*H := (divisor_block_parameters ht hV hfit M).2.2.2.1
  have hh : (H:ℝ) ≤ (X:ℝ)^(11/20:ℝ) := Nat.floor_le (by positivity)
  have hmean := actual X M H z k t V (3*L) hX hHX hXM hMX ht hV hfit hh hmod (by omega) hcover hnorm hlog
  have hc : 0 ≤ c := Wheel.Rough.normalizer_nonneg z
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hw : 0 ≤ W := by dsimp [W]; positivity
  have hd : δ ≤ (H:ℝ)*K*A/t.totient + K*W := by
    have h := comp X z k t N (by omega) ht hN
    exact h.trans_eq (by change _ = (width X:ℝ)*K*A/t.totient + K*W; dsimp only [A,W,c]; ring)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have htφ := Nat.totient_pos.mpr ht
  have hb := local_cost_split (H:=(H:ℝ)) (V:=(V:ℝ)) (L:=L) (t:=(t:ℝ)) (φ:=(t.totient:ℝ))
    (by exact_mod_cast hH) (by exact_mod_cast hV) hL (by exact_mod_cast htφ)
    (by exact_mod_cast Nat.totient_le t) hK.le ha hw hd
  have hδ : 0 ≤ δ := by unfold δ comparisonError; have := Wheel.Rough.normalizer_nonneg z; positivity
  refine hmean.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hb.trans_eq ?_) 2) (by positivity))
  dsimp only [J,pairRateA,pairRateE,divisorBudget,A,W,L,c,V,z,k,H]
  push_cast
  ring

theorem fixedGapPair_global (w : ℕ) (_hw : 5 ≤ w) : globalSmall (fixedGapPairDifference w) := by
  have hd : Tendsto depth atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  intro ε hε
  filter_upwards [fixedGapPair_uniform ε hε, (cutoff_growth (by decide : 1 ≤ 192)).1.eventually_ge_atTop w,
    hd.eventually_gt_atTop (Wheel.primes w).card] with X hx hwz hwk
  exact fun M hM hMX => hx M hM hMX w hwz hwk

end PrimeHalfGap
end
