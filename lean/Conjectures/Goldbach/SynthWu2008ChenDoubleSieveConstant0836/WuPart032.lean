import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart026
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart027
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart028

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma142InfiniteTail

open scoped BigOperators

namespace MathlibNt.SieveTheory

theorem suzuki_lemma14_2_infinite_tail
    (x : ℝ) (M : ℕ) (hx : 0 ≤ x) :
    x ^ M / M.factorial ≤
        (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) ∧
      (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) ≤
        x ^ M / M.factorial * Real.exp x := by
  let term : ℕ → ℝ := fun n => x ^ n / n.factorial
  let s : Set ℕ := {n | M ≤ n}
  let e : ℕ ≃ s :=
    { toFun := fun k => ⟨M + k, Nat.le_add_right M k⟩
      invFun := fun n => n.1 - M
      left_inv := by
        intro k
        simp
      right_inv := by
        intro n
        apply Subtype.ext
        exact Nat.add_sub_of_le n.2 }
  have htail :
      (∑' n : ℕ, if M ≤ n then term n else 0) =
        ∑' k : ℕ, term (M + k) := by
    calc
      (∑' n : ℕ, if M ≤ n then term n else 0) =
          ∑' n : ℕ, s.indicator term n := by
            congr 1
            funext n
            classical
            by_cases h : M ≤ n <;> simp [s, h]
      _ = ∑' n : s, term n := (tsum_subtype s term).symm
      _ = ∑' k : ℕ, term (e k) :=
        (e.tsum_eq (fun n : s => term n.1)).symm
      _ = ∑' k : ℕ, term (M + k) := by
        congr 1
  have hterm : Summable term := Real.summable_pow_div_factorial x
  have hshift : Summable (fun k : ℕ => term (M + k)) :=
    hterm.comp_injective (fun _ _ h => Nat.add_left_cancel h)
  have hfactorial (k : ℕ) :
      (M.factorial : ℝ) * k.factorial ≤ (M + k).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (M + k))
      (Nat.factorial_mul_factorial_dvd_factorial_add M k)
  have hpoint (k : ℕ) :
      term (M + k) ≤ (x ^ M / M.factorial) * (x ^ k / k.factorial) := by
    change x ^ (M + k) / (M + k).factorial ≤
      (x ^ M / M.factorial) * (x ^ k / k.factorial)
    rw [pow_add, div_mul_div_comm]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (M + k).factorial)
      (by positivity : (0 : ℝ) < M.factorial * k.factorial)).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (hfactorial k)
        (mul_nonneg (pow_nonneg hx M) (pow_nonneg hx k))
  have hexp : HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp x)
  have hscaled :
      HasSum (fun k : ℕ => (x ^ M / M.factorial) * (x ^ k / k.factorial))
        (x ^ M / M.factorial * Real.exp x) :=
    hexp.mul_left (x ^ M / M.factorial)
  constructor
  · rw [show (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) =
        ∑' k : ℕ, term (M + k) by simpa [term] using htail]
    simpa [term] using
      hshift.le_tsum 0 (fun k hk => by positivity)
  · rw [show (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) =
        ∑' k : ℕ, term (M + k) by simpa [term] using htail]
    calc
      (∑' k : ℕ, term (M + k)) ≤
          ∑' k : ℕ, (x ^ M / M.factorial) * (x ^ k / k.factorial) :=
        hshift.tsum_le_tsum hpoint hscaled.summable
      _ = x ^ M / M.factorial * Real.exp x := hscaled.tsum_eq

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma141LocalProductMass

open scoped Classical BigOperators

open Filter Real Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple

noncomputable def suzukiPrimeMassBelow (S : BoundingSieve) (z : ℝ) : ℝ :=
  ∑ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), S.nu p

theorem lemmaFourteenOne_localProduct_mass
    {S : BoundingSieve} {K z : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hz : 2 ≤ z) :
    suzukiPrimeMassBelow S z ≤
      Real.log (Real.log z / Real.log 2) +
        Real.log (1 + K / Real.log 2) := by
  classical
  let A := S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)
  have hprime (p : ℕ) (hp : p ∈ A) : p.Prime := by
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hdiv (p : ℕ) (hp : p ∈ A) : p ∣ S.prodPrimes := by
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
  have hnu_pos (p : ℕ) (hp : p ∈ A) : 0 < S.nu p :=
    S.nu_pos_of_prime p (hprime p hp) (hdiv p hp)
  have hone_sub_pos (p : ℕ) (hp : p ∈ A) : 0 < 1 - S.nu p :=
    sub_pos.mpr (S.nu_lt_one_of_prime p (hprime p hp) (hdiv p hp))
  have hterm (p : ℕ) (hp : p ∈ A) :
      S.nu p ≤ -Real.log (1 - S.nu p) := by
    have hlog := Real.log_le_sub_one_of_pos (hone_sub_pos p hp)
    linarith
  have hmass_log :
      (∑ p ∈ A, S.nu p) ≤
        Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := by
    calc
      (∑ p ∈ A, S.nu p) ≤ ∑ p ∈ A, -Real.log (1 - S.nu p) := by
        exact Finset.sum_le_sum fun p hp => hterm p hp
      _ = ∑ p ∈ A, Real.log ((1 - S.nu p)⁻¹) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Real.log_inv]
      _ = Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := by
        rw [Real.log_prod]
        intro p hp
        exact inv_ne_zero (ne_of_gt (hone_sub_pos p hp))
  have hA :
      S.prodPrimes.primeFactors.filter
          (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < z) = A := by
    ext p
    simp only [A, Finset.mem_filter]
    constructor
    · exact fun hp => ⟨hp.1, hp.2.2⟩
    · rintro ⟨hpS, hpz⟩
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      exact ⟨hpS, (by exact_mod_cast hpprime.two_le), hpz⟩
  have hprod_le :
      (∏ p ∈ A, (1 - S.nu p)⁻¹) ≤
        Real.log z / Real.log 2 * (1 + K / Real.log 2) := by
    have h := hlocal 2 z (by norm_num) hz
    simpa only [hA] using h
  have hprod_pos : 0 < ∏ p ∈ A, (1 - S.nu p)⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    exact inv_pos.mpr (hone_sub_pos p hp)
  have hlog_le := Real.log_le_log hprod_pos hprod_le
  have hlog_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_z_pos : 0 < Real.log z := Real.log_pos (lt_of_lt_of_le (by norm_num) hz)
  have hfirst_pos : 0 < Real.log z / Real.log 2 := div_pos hlog_z_pos hlog_two_pos
  have hbound_pos :
      0 < Real.log z / Real.log 2 * (1 + K / Real.log 2) :=
    hprod_pos.trans_le hprod_le
  have hsecond_pos : 0 < 1 + K / Real.log 2 :=
    by nlinarith
  unfold suzukiPrimeMassBelow
  change (∑ p ∈ A, S.nu p) ≤ _
  calc
    (∑ p ∈ A, S.nu p) ≤ Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := hmass_log
    _ ≤ Real.log (Real.log z / Real.log 2 * (1 + K / Real.log 2)) := hlog_le
    _ = Real.log (Real.log z / Real.log 2) + Real.log (1 + K / Real.log 2) := by
      rw [Real.log_mul (ne_of_gt hfirst_pos) (ne_of_gt hsecond_pos)]

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma141ElementaryMass

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def suzukiElementaryMass (S : BoundingSieve) (n z : ℕ) : ℝ :=
  ∑ t ∈ (suzukiSupportedBelow S z).powersetCard n,
    ∏ p ∈ t, S.nu p

private theorem wu269_nu_nonneg_of_mem_primeFactors (S : BoundingSieve) {p : ℕ}
    (hp : p ∈ S.prodPrimes.primeFactors) : 0 ≤ S.nu p := by
  exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp)
    (Nat.mem_primeFactors.mp hp).2.1).le

private theorem wu269_elementaryMass_recurrence (S : BoundingSieve) (n z : ℕ) :
    suzukiElementaryMass S (n + 1) z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiElementaryMass S n p := by
  induction z with
  | zero =>
      unfold suzukiElementaryMass
      have hs : suzukiSupportedBelow S 0 = ∅ := by
        ext p
        simp [suzukiSupportedBelow]
      rw [hs, powersetCard_eq_empty.mpr (by simp)]
      simp
  | succ z ih =>
      by_cases hz : z ∈ S.prodPrimes.primeFactors
      · have hs : suzukiSupportedBelow S (z + 1) =
            insert z (suzukiSupportedBelow S z) := by
          ext p
          simp only [suzukiSupportedBelow, mem_filter, mem_insert]
          constructor
          · rintro ⟨hpP, hpz⟩
            rcases Nat.lt_succ_iff.mp hpz with hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hpP, hlt⟩
          · rintro (rfl | ⟨hpP, hpz⟩)
            · exact ⟨hz, Nat.lt_succ_self _⟩
            · exact ⟨hpP, hpz.trans (Nat.lt_succ_self z)⟩
        have hnot : z ∉ suzukiSupportedBelow S z := by
          simp [suzukiSupportedBelow]
        unfold suzukiElementaryMass at ih
        unfold suzukiElementaryMass
        rw [hs, powersetCard_succ_insert hnot n]
        rw [sum_union]
        · rw [sum_insert hnot, ih]
          rw [sum_image]
          · have hsum :
                (∑ x ∈ powersetCard n (suzukiSupportedBelow S z),
                  ∏ p ∈ insert z x, S.nu p) =
                S.nu z * (∑ x ∈ powersetCard n (suzukiSupportedBelow S z),
                  ∏ p ∈ x, S.nu p) := by
              rw [Finset.mul_sum]
              apply sum_congr rfl
              intro x hx
              have hzx : z ∉ x := fun hzx =>
                hnot ((mem_powersetCard.mp hx).1 hzx)
              rw [prod_insert hzx]
            rw [hsum]
            ring
          · intro a ha b hb hab
            have hza : z ∉ a := fun hza =>
              hnot ((mem_powersetCard.mp ha).1 hza)
            have hzb : z ∉ b := fun hzb =>
              hnot ((mem_powersetCard.mp hb).1 hzb)
            have h := congrArg (fun t : Finset ℕ => t.erase z) hab
            simpa [hza, hzb] using h
        · rw [disjoint_left]
          intro t htold htnew
          rw [mem_powersetCard] at htold
          rw [mem_image] at htnew
          rcases htnew with ⟨u, hu, rfl⟩
          exact hnot (htold.1 (mem_insert_self z u))
      · have hs : suzukiSupportedBelow S (z + 1) =
            suzukiSupportedBelow S z := by
          ext p
          simp only [suzukiSupportedBelow, mem_filter]
          constructor
          · rintro ⟨hpP, hpz⟩
            have hpne : p ≠ z := fun h => hz (h ▸ hpP)
            exact ⟨hpP, lt_of_le_of_ne (Nat.lt_succ_iff.mp hpz) hpne⟩
          · rintro ⟨hpP, hpz⟩
            exact ⟨hpP, hpz.trans (Nat.lt_succ_self z)⟩
        unfold suzukiElementaryMass at ih ⊢
        rw [hs]
        exact ih

private theorem wu269_elementaryMass_nonneg (S : BoundingSieve) (n z : ℕ) :
    0 ≤ suzukiElementaryMass S n z := by
  unfold suzukiElementaryMass
  apply sum_nonneg
  intro t ht
  apply prod_nonneg
  intro p hp
  have htSub := (mem_powersetCard.mp ht).1 hp
  exact wu269_nu_nonneg_of_mem_primeFactors S (mem_filter.mp htSub).1

private theorem wu269_sourceDiscreteEuler_le_one (S : BoundingSieve) (z : ℕ) :
    sourceDiscreteEuler S z ≤ 1 := by
  unfold sourceDiscreteEuler
  apply prod_le_one₀
  · intro p hp
    have hpP := (mem_filter.mp hp).1
    have hlt := S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1
    linarith
  · intro p hp
    have hnu := wu269_nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1
    linarith

theorem suzukiSourceV_le_elementaryMass
    (S : BoundingSieve) (n D z : ℕ) :
    suzukiSourceV S n D z ≤ suzukiElementaryMass S n z := by
  induction n using Nat.twoStepInduction generalizing D z with
  | zero =>
      simp [suzukiSourceV, suzukiElementaryMass]
  | one =>
      rw [suzukiSourceV_one, wu269_elementaryMass_recurrence S 0 z]
      have hsub :
          (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3) ⊆
            suzukiSupportedBelow S z := filter_subset _ _
      calc
        (∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
            S.nu p * sourceDiscreteEuler S p) ≤
            ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
              S.nu p * suzukiElementaryMass S 0 p := by
                apply sum_le_sum
                intro p hp
                have hpP := (mem_filter.mp (mem_filter.mp hp).1).1
                have hnu := wu269_nu_nonneg_of_mem_primeFactors S hpP
                have he := wu269_sourceDiscreteEuler_le_one S p
                simpa [suzukiElementaryMass, suzukiSupportedBelow] using
                  (mul_le_mul_of_nonneg_left he hnu)
        _ ≤ ∑ p ∈ suzukiSupportedBelow S z,
              S.nu p * suzukiElementaryMass S 0 p := by
                apply sum_le_sum_of_subset_of_nonneg hsub
                intro p hp _
                exact mul_nonneg
                  (wu269_nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1)
                  (wu269_elementaryMass_nonneg S 0 p)
  | more n ih0 ih1 =>
      rw [suzukiSourceV_succ_of_pos S (n := n + 1) (by omega)]
      rw [wu269_elementaryMass_recurrence S (n + 1) z]
      have hsub :
          suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors ⊆
            suzukiSupportedBelow S z := by
        intro p hp
        exact (mem_filter.mp hp).1
      calc
        (∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
            S.nu p * suzukiSourceV S (n + 1) (D ⌈/⌉ p) p) ≤
            ∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
              S.nu p * suzukiElementaryMass S (n + 1) p := by
                apply sum_le_sum
                intro p hp
                exact mul_le_mul_of_nonneg_left (ih1 (D := D ⌈/⌉ p) (z := p))
                  (wu269_nu_nonneg_of_mem_primeFactors S (mem_filter.mp (mem_filter.mp hp).1).1)
        _ ≤ ∑ p ∈ suzukiSupportedBelow S z,
              S.nu p * suzukiElementaryMass S (n + 1) p := by
                apply sum_le_sum_of_subset_of_nonneg hsub
                intro p hp _
                exact mul_nonneg
                  (wu269_nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1)
                  (wu269_elementaryMass_nonneg S (n + 1) p)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma141Factorial

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

theorem suzukiElementaryMass_le_pow_div_factorial
    (S : BoundingSieve) (n z : ℕ) :
    suzukiElementaryMass S n z ≤
      (∑ p ∈ suzukiSupportedBelow S z, S.nu p) ^ n / n.factorial := by
  have hnu : ∀ p ∈ suzukiSupportedBelow S z, 0 ≤ S.nu p := by
    intro p hp
    have hpP := (mem_filter.mp hp).1
    exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1).le
  have hmul := LinearSieve.factorial_mul_sum_powersetCard_prod_le_pow_sum
    (suzukiSupportedBelow S z) S.nu hnu n
  have hfac : (0 : ℝ) < n.factorial := by positivity
  unfold suzukiElementaryMass
  apply (le_div_iff₀ hfac).2
  simpa [mul_comm] using hmul

theorem suzukiSourceV_le_pow_div_factorial
    (S : BoundingSieve) (n D z : ℕ) :
    suzukiSourceV S n D z ≤
      (∑ p ∈ suzukiSupportedBelow S z, S.nu p) ^ n / n.factorial :=
  (suzukiSourceV_le_elementaryMass S n D z).trans
    (suzukiElementaryMass_le_pow_div_factorial S n z)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiRoundedBaseOne

open scoped Classical BigOperators Interval

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

theorem roundedBaseOne_cube_carrier_iff (D p : ℕ) :
    D ≤ p ^ 3 ↔ (D : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) := by
  have hcast : (D : ℝ) ≤ (p : ℝ) ^ 3 ↔ D ≤ p ^ 3 := by
    norm_cast
  have hr := Real.rpow_inv_le_iff_of_pos
    (x := (D : ℝ)) (y := (p : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr ⊢
  exact hcast.symm.trans hr.symm

theorem roundedBaseOne_V_mul_localRatio_eq_sourceEuler
    (S : BoundingSieve) {p : ℕ} {x : ℝ} (hpx : (p : ℝ) < x) :
    suzukiVProduct S x * suzukiLocalRatio S (p : ℝ) x =
      sourceDiscreteEuler S p := by
  classical
  let B := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < x)
  let A := S.prodPrimes.primeFactors.filter (fun q : ℕ => q < p)
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < x)
  have hA : B.filter (fun q => q < p) = A := by
    ext q
    simp only [B, A, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hqP, hqp⟩
      have hqr : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
      exact ⟨⟨hqP, hqr.trans hpx⟩, hqp⟩
  have hC : B.filter (fun q => ¬ q < p) = C := by
    ext q
    simp only [B, C, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hqP, hqx⟩, hnqp⟩
      have hpq : p ≤ q := Nat.le_of_not_gt hnqp
      exact ⟨hqP, (by exact_mod_cast hpq), hqx⟩
    · rintro ⟨hqP, hpq, hqx⟩
      have hpq' : p ≤ q := by exact_mod_cast hpq
      exact ⟨⟨hqP, hqx⟩, Nat.not_lt_of_ge hpq'⟩
  have hpartition :
      (∏ q ∈ B, (1 - S.nu q)) =
        (∏ q ∈ A, (1 - S.nu q)) * (∏ q ∈ C, (1 - S.nu q)) := by
    rw [← hA, ← hC]
    exact (Finset.prod_filter_mul_prod_filter_not B (fun q => q < p)
      (fun q => 1 - S.nu q)).symm
  have hCne : (∏ q ∈ C, (1 - S.nu q)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    have hqP : q ∈ S.prodPrimes.primeFactors :=
      (Finset.mem_filter.mp hq).1
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqP
    have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hqP).2.1
    exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime q hqprime hqdiv))
  unfold suzukiVProduct suzukiLocalRatio sourceDiscreteEuler suzukiSupportedBelow
  change (∏ q ∈ B, (1 - S.nu q)) *
      (∏ q ∈ C, (1 - S.nu q)⁻¹) = ∏ q ∈ A, (1 - S.nu q)
  rw [Finset.prod_inv_distrib, hpartition]
  field_simp

theorem roundedBaseOne_sourceV_one_eq_realVOne
    (S : BoundingSieve) {D z : ℕ} {x : ℝ} (hz : z = ⌈x⌉₊) :
    suzukiSourceV S 1 D z = suzukiVOne S (D : ℝ) 2 x := by
  classical
  rw [suzukiSourceV_one, suzukiVOne, suzukiVOneNormalized, suzukiYOne,
    suzukiLemmaEightSixPrimeSum, Finset.mul_sum]
  norm_num
  apply Finset.sum_congr
  · ext p
    simp only [suzukiSupportedBelow, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpP, hpz⟩, hp3⟩
      have hpx : (p : ℝ) < x := by
        rw [hz, Nat.lt_ceil] at hpz
        exact hpz
      exact ⟨hpP, (roundedBaseOne_cube_carrier_iff D p).mp hp3, hpx⟩
    · rintro ⟨hpP, hroot, hpx⟩
      have hpz : p < z := by
        rw [hz, Nat.lt_ceil]
        exact hpx
      exact ⟨⟨hpP, hpz⟩, (roundedBaseOne_cube_carrier_iff D p).mpr hroot⟩
  · intro p hp
    have hpx : (p : ℝ) < x := (Finset.mem_filter.mp hp).2.2
    symm
    have hratio :
        (∏ q ∈ S.prodPrimes.primeFactors.filter (fun q : ℕ =>
          p ≤ q ∧ (q : ℝ) < x), (1 - S.nu q))⁻¹ =
          suzukiLocalRatio S (p : ℝ) x := by
      unfold suzukiLocalRatio
      rw [← Finset.prod_inv_distrib]
      congr 2
      ext q
      simp
    rw [hratio]
    calc
      suzukiVProduct S x * (S.nu p * suzukiLocalRatio S (p : ℝ) x) =
          S.nu p * (suzukiVProduct S x * suzukiLocalRatio S (p : ℝ) x) := by ring
      _ = S.nu p * sourceDiscreteEuler S p := by
        rw [roundedBaseOne_V_mul_localRatio_eq_sourceEuler S hpx]

theorem roundedBaseOne_V_natCeil_eq_real
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  congr 1
  ext p
  simp only [Finset.mem_filter]
  rw [Nat.cast_lt, hz, Nat.lt_ceil]

theorem suzukiSourceV_one_le_V_natCeil_mul_fOne_add_localError
    {S : BoundingSieve} {D z : ℕ} {s K : ℝ}
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hD : 1 < (D : ℝ)) (hs : 0 < s) (hs3 : s ≤ 3)
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiSourceV S 1 D z ≤ suzukiVProduct S (z : ℝ) *
      (finiteSourceLayer 1 2 1 s + 9 * K / (s * Real.log (D : ℝ))) := by
  have hbase :
      suzukiVOne S (D : ℝ) 2 ((D : ℝ) ^ (1 / s)) ≤
        suzukiVProduct S ((D : ℝ) ^ (1 / s)) *
          (finiteSourceLayer 1 2 1 s + K * (2 + 1) ^ 2 /
            (s * Real.log (D : ℝ))) := by
    exact suzukiVOne_le_V_mul_fOne_add_localError
      (S := S) (D := (D : ℝ)) (β := (2 : ℝ))
      (z := (D : ℝ) ^ (1 / s)) (s := s) (K := K)
      hD (by norm_num) hs (by norm_num at hs3 ⊢; exact hs3)
      rfl hroot2 hK hlocal
  rw [roundedBaseOne_sourceV_one_eq_realVOne S hz]
  rw [roundedBaseOne_V_natCeil_eq_real S hz]
  convert hbase using 1; ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanDirectL1Physical

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

def primitivePrefixAmplitude (a : ℤ → ℂ) (N q : ℕ)
    (χ : PrimitiveCharacter q) : ℝ :=
  Real.sqrt (primitiveCharacterPrefixMaxSquare a 0 N q χ)

lemma primitivePrefixAmplitude_nonneg (a : ℤ → ℂ) (N q : ℕ)
    (χ : PrimitiveCharacter q) : 0 ≤ primitivePrefixAmplitude a N q χ :=
  Real.sqrt_nonneg _

lemma primitivePrefixAmplitude_sq (a : ℤ → ℂ) (N q : ℕ)
    (χ : PrimitiveCharacter q) :
    primitivePrefixAmplitude a N q χ ^ 2 =
      primitiveCharacterPrefixMaxSquare a 0 N q χ := by
  apply Real.sq_sqrt
  exact primitiveCharacterPrefixMaxSquare_nonneg a 0 N q χ

private lemma wu131_amplitude_three_piece
    {x a b c : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : x ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2)) :
    x ≤ 2 * (a + b + c) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b + c)]

def directAllCharacterMean (a : ℤ → ℂ) (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
    ∑ χ ∈ nonprincipalCharacters q, nonprincipalPrefixAmplitude a N q χ

theorem direct_sum_nonprincipal_by_conductor
    (Q : ℕ) (F : (d : ℕ) → PrimitiveCharacter d → ℝ) :
    (∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
      ∑ χ ∈ nonprincipalCharacters q,
        F χ.conductor (conductorPrimitiveCharacter χ)) =
      ∑ d ∈ Finset.Icc 2 Q, directConductorWeight Q d *
        ∑ ψ : PrimitiveCharacter d, F d ψ := by
  calc
    _ = ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
        ∑ d ∈ nonprincipalConductors q, ∑ ψ : PrimitiveCharacter d, F d ψ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [sum_nonprincipal_by_conductor (Finset.mem_Icc.mp hq).1 F]
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 2 Q,
        if d ∣ q then ((q.totient : ℝ)⁻¹) *
          ∑ ψ : PrimitiveCharacter d, F d ψ else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_subset
      · intro d hd
        have hd' := Finset.mem_filter.mp hd
        have hddiv : d ∣ q := (Nat.mem_divisors.mp hd'.1).1
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hd'.2, (Nat.le_of_dvd (Finset.mem_Icc.mp hq).1 hddiv).trans
          (Finset.mem_Icc.mp hq).2⟩, hddiv⟩
      · intro d hdQ hdnot
        simp only [Finset.mem_filter] at hdQ
        exfalso
        apply hdnot
        rw [nonprincipalConductors, Finset.mem_filter]
        exact ⟨Nat.mem_divisors.mpr ⟨hdQ.2,
          Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩,
          (Finset.mem_Icc.mp hdQ.1).1⟩
    _ = ∑ d ∈ Finset.Icc 2 Q, ∑ q ∈ Finset.Icc 1 Q,
        if d ∣ q then ((q.totient : ℝ)⁻¹) *
          ∑ ψ : PrimitiveCharacter d, F d ψ else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [directConductorWeight, Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hdq : d ∣ q <;> simp [hdq]

def conductorErrorAmplitude {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a : ℤ → ℂ) (N : ℕ) : ℝ :=
  Real.sqrt (conductorErrorPrefixMaxSquare χ a 0 N)

lemma conductorErrorAmplitude_sq {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a : ℤ → ℂ) (N : ℕ) :
    conductorErrorAmplitude χ a N ^ 2 =
      conductorErrorPrefixMaxSquare χ a 0 N := by
  apply Real.sq_sqrt
  unfold conductorErrorPrefixMaxSquare
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨0, by simp, by simp [conductorErrorPrefixSquare]⟩

lemma conductorErrorAmplitude_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a : ℤ → ℂ) (N : ℕ) : 0 ≤ conductorErrorAmplitude χ a N :=
  Real.sqrt_nonneg _

private lemma wu131_amplitude_two_piece
    {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)) : x ≤ 2 * (a + b) := by
  nlinarith [sq_nonneg (a + b)]

lemma nonprincipalAmplitude_le_conductor
    {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℤ → ℂ) (N : ℕ) :
    nonprincipalPrefixAmplitude a N q χ ≤
      2 * (primitivePrefixAmplitude a N χ.conductor
        (conductorPrimitiveCharacter χ) + conductorErrorAmplitude χ a N) := by
  apply wu131_amplitude_two_piece
  · exact nonprincipalPrefixAmplitude_nonneg _ _ _ _
  · exact primitivePrefixAmplitude_nonneg _ _ _ _
  · exact conductorErrorAmplitude_nonneg _ _ _
  · rw [nonprincipalPrefixAmplitude_sq, primitivePrefixAmplitude_sq,
      conductorErrorAmplitude_sq]
    apply characterPrefixMaxSquare_le_conductor_add_error

def directConductorCorrectionMean (a : ℤ → ℂ) (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
    ∑ χ ∈ nonprincipalCharacters q, conductorErrorAmplitude χ a N

theorem directAllCharacterMean_le_conductor
    (a : ℤ → ℂ) (N Q : ℕ) :
    directAllCharacterMean a N Q ≤
      2 * (∑ d ∈ Finset.Icc 2 Q, directConductorWeight Q d *
        ∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ) +
      2 * directConductorCorrectionMean a N Q := by
  unfold directAllCharacterMean directConductorCorrectionMean
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
        ∑ χ ∈ nonprincipalCharacters q,
          2 * (primitivePrefixAmplitude a N χ.conductor
            (conductorPrimitiveCharacter χ) + conductorErrorAmplitude χ a N) := by
      gcongr with q hq χ hχ
      exact nonprincipalAmplitude_le_conductor χ a N
    _ = 2 * (∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
        ∑ χ ∈ nonprincipalCharacters q,
          primitivePrefixAmplitude a N χ.conductor
            (conductorPrimitiveCharacter χ)) +
        2 * (∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
          ∑ χ ∈ nonprincipalCharacters q, conductorErrorAmplitude χ a N) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      ring
    _ = _ := by
      rw [direct_sum_nonprincipal_by_conductor]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanDirectAPNormalizedTypeIIActualDecomposition

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanTypeIIActiveCanonicalRectangles (N u v : ℕ) : Finset (ℕ × ℕ) :=
  (vaughanCanonicalDyadicRectangles N u v).filter
    (fun kl => 2 ^ kl.1 * 2 ^ kl.2 ≤ N)

@[simp] theorem mem_vaughanTypeIIActiveCanonicalRectangles {N u v : ℕ}
    {kl : ℕ × ℕ} :
    kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v ↔
      kl ∈ vaughanCanonicalDyadicRectangles N u v ∧
        2 ^ kl.1 * 2 ^ kl.2 ≤ N := by
  simp [vaughanTypeIIActiveCanonicalRectangles]

def vaughanCanonicalCollectedPrefixMaxSquare
    (N u v k l q : ℕ) (χ : PrimitiveCharacter q) : ℝ :=
  ((Finset.range (N + 1)).image (fun y =>
      ‖vaughanTypeIICanonicalBilinearBlock (fun _ => 1)
        y N u v k l q χ‖ ^ 2)).max'
    (Finset.image_nonempty.mpr ⟨0, by simp⟩)

private lemma wu144_primitiveCharacterPrefixSquare_typeII_eq_full
    (y u v q : ℕ) (χ : PrimitiveCharacter q) :
    primitiveCharacterPrefixSquare
        (vaughanTypeIICoeff vaughanUnitIntegerCoeff u v) 0 y q χ =
      ‖vaughanTypeIIFullPrefix (fun _ => 1) y u v q χ‖ ^ 2 := by
  unfold primitiveCharacterPrefixSquare vaughanTypeIIFullPrefix
  simp only [zero_add]
  have hsum := sum_Ioc_nat_eq_sum_Icc_int 0 0 y
    (fun z => vaughanTypeIICoeff vaughanUnitIntegerCoeff u v z *
      χ.1 (z : ZMod q))
  have hset : Finset.Ioc 0 y = Finset.Icc 1 y := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hset] at hsum
  have hsum' :
      (∑ x ∈ Finset.Icc (1 : ℤ) y,
        vaughanTypeIICoeff vaughanUnitIntegerCoeff u v x * χ.1 (x : ZMod q)) =
      ∑ n ∈ Finset.Icc 1 y,
        vaughanTypeIICoeff vaughanUnitIntegerCoeff u v (n : ℤ) *
          χ.1 ((n : ℤ) : ZMod q) := by
    simpa using hsum.symm
  rw [hsum']
  have hterms :
      (∑ n ∈ Finset.Icc 1 y,
        vaughanTypeIICoeff vaughanUnitIntegerCoeff u v (n : ℤ) *
          χ.1 ((n : ℤ) : ZMod q)) =
      ∑ n ∈ Finset.Icc 1 y,
        1 * χ.1 (n : ZMod q) * vaughanTypeIIFullAt n u v := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [vaughanTypeIICoeff, vaughanUnitIntegerCoeff, one_mul,
      Int.toNat_natCast, vaughanTypeII, vaughanTypeIIFullAt_eq_vaughanThird,
      Int.cast_natCast]
    ring
  rw [hterms]

lemma vaughanTypeIICanonicalBilinearBlock_eq_zero_of_inactive
    {y N u v k l q : ℕ} (χ : PrimitiveCharacter q) (hyN : y ≤ N)
    (hinactive : N < 2 ^ k * 2 ^ l) :
    vaughanTypeIICanonicalBilinearBlock (fun _ => 1)
      y N u v k l q χ = 0 := by
  unfold vaughanTypeIICanonicalBilinearBlock
  apply Finset.sum_eq_zero
  intro d hd
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro e he
  apply mul_eq_zero_of_right
  have hde : N < d * e := by
    have hdk : 2 ^ k ≤ d := (vaughanCanonicalDyadicBlock_pow_bounds hd).1
    have hel : 2 ^ l ≤ e := (vaughanCanonicalDyadicBlock_pow_bounds he).1
    exact hinactive.trans_le (Nat.mul_le_mul hdk hel)
  have hdiv : y / (d * e) = 0 := Nat.div_eq_of_lt (hyN.trans_lt hde)
  simp [hdiv]

theorem vaughanTypeIIFullPrefix_eq_sum_active_canonical
    (y N u v q : ℕ) (χ : PrimitiveCharacter q) (hyN : y ≤ N) :
    vaughanTypeIIFullPrefix (fun _ => 1) y u v q χ =
      ∑ kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v,
        vaughanTypeIICanonicalBilinearBlock (fun _ => 1)
          y N u v kl.1 kl.2 q χ := by
  rw [vaughanTypeIIFullPrefix_eq_sum_canonical_bilinear
    (fun _ => 1) y N u v q χ hyN]
  rw [← Finset.sum_product (f := fun kl : ℕ × ℕ =>
    vaughanTypeIICanonicalBilinearBlock (fun _ => 1) y N u v kl.1 kl.2 q χ)]
  rw [vaughanTypeIIActiveCanonicalRectangles, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro kl hkl
  by_cases hactive : 2 ^ kl.1 * 2 ^ kl.2 ≤ N
  · simp [hactive]
  · rw [ite_eq_right hactive]
    exact vaughanTypeIICanonicalBilinearBlock_eq_zero_of_inactive χ hyN
      (Nat.lt_of_not_ge hactive)

theorem primitivePrefixAmplitude_vaughanTypeII_le_active_collected_shells
    (N u v q : ℕ) (χ : PrimitiveCharacter q) :
    primitivePrefixAmplitude
        (vaughanTypeIICoeff vaughanUnitIntegerCoeff u v) N q χ ≤
      ∑ kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v,
        Real.sqrt (vaughanCanonicalCollectedPrefixMaxSquare
          N u v kl.1 kl.2 q χ) := by
  let R : ℝ := ∑ kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v,
    Real.sqrt (vaughanCanonicalCollectedPrefixMaxSquare
      N u v kl.1 kl.2 q χ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  change Real.sqrt (primitiveCharacterPrefixMaxSquare
    (vaughanTypeIICoeff vaughanUnitIntegerCoeff u v) 0 N q χ) ≤ R
  rw [← Real.sqrt_sq hR]
  apply Real.sqrt_le_sqrt
  unfold primitiveCharacterPrefixMaxSquare
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
  have hyN : y ≤ N := by simpa [Finset.mem_range] using hy
  rw [wu144_primitiveCharacterPrefixSquare_typeII_eq_full]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [vaughanTypeIIFullPrefix_eq_sum_active_canonical y N u v q χ hyN]
  calc
    ‖∑ kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v,
        vaughanTypeIICanonicalBilinearBlock (fun _ => 1)
          y N u v kl.1 kl.2 q χ‖
      ≤ ∑ kl ∈ vaughanTypeIIActiveCanonicalRectangles N u v,
          ‖vaughanTypeIICanonicalBilinearBlock (fun _ => 1)
            y N u v kl.1 kl.2 q χ‖ := norm_sum_le _ _
    _ ≤ R := by
      dsimp [R]
      apply Finset.sum_le_sum
      intro kl hkl
      rw [← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      unfold vaughanCanonicalCollectedPrefixMaxSquare
      apply Finset.le_max'
      exact Finset.mem_image.mpr ⟨y, by simp [hyN], rfl⟩

theorem card_vaughanTypeIIActiveCanonicalRectangles_le (N u v : ℕ) :
    (vaughanTypeIIActiveCanonicalRectangles N u v).card ≤
      (Nat.log 2 N + 1) ^ 2 := by
  exact (Finset.card_filter_le _ _).trans
    (card_vaughanCanonicalDyadicRectangles_le N u v)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.RankOneRectangularPrimitiveL1

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

def rankOneRectangularWeightedPrimitiveMean
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, ((q : ℝ) / (q.totient : ℝ)) *
    ∑ χ : PrimitiveCharacter q,
      ‖∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
          a m * χ.1 (m : ZMod q)‖ *
        ‖∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
          b n * χ.1 (n : ZMod q)‖

lemma rankOneRectangularWeightedPrimitiveMean_nonneg
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb : ℕ) (S : Finset ℕ) :
    0 ≤ rankOneRectangularWeightedPrimitiveMean a b Ma Mb Na Nb S := by
  unfold rankOneRectangularWeightedPrimitiveMean
  positivity

theorem rankOneRectangularWeightedPrimitiveMean_sq_le
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb Q : ℕ) (hQ : 0 < Q)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q) :
    rankOneRectangularWeightedPrimitiveMean a b Ma Mb Na Nb S ^ 2 ≤
      (largeSieveBound Na (1 / (Q : ℝ) ^ 2) *
        ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
      (largeSieveBound Nb (1 / (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2) := by
  let w : ℕ → ℝ := fun q => (q : ℝ) / (q.totient : ℝ)
  let A : (q : ℕ) → PrimitiveCharacter q → ℝ := fun q χ =>
    ‖∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), a m * χ.1 (m : ZMod q)‖
  let B : (q : ℕ) → PrimitiveCharacter q → ℝ := fun q χ =>
    ‖∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), b n * χ.1 (n : ZMod q)‖
  let T := S.sigma (fun q => (Finset.univ : Finset (PrimitiveCharacter q)))
  have hflat : rankOneRectangularWeightedPrimitiveMean a b Ma Mb Na Nb S =
      ∑ x ∈ T, (Real.sqrt (w x.1)) * A x.1 x.2 *
        ((Real.sqrt (w x.1)) * B x.1 x.2) := by
    unfold rankOneRectangularWeightedPrimitiveMean
    dsimp [T]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    have hw : 0 ≤ w q := by dsimp [w]; positivity
    calc
      ((q : ℝ) / (q.totient : ℝ)) * (A q χ * B q χ) =
          (Real.sqrt (w q) * Real.sqrt (w q)) * (A q χ * B q χ) := by
            rw [Real.mul_self_sqrt hw]
      _ = Real.sqrt (w q) * A q χ * (Real.sqrt (w q) * B q χ) := by ring
  rw [hflat]
  refine (Finset.sum_mul_sq_le_sq_mul_sq T
    (fun x => Real.sqrt (w x.1) * A x.1 x.2)
    (fun x => Real.sqrt (w x.1) * B x.1 x.2)).trans ?_
  have hsquare_flat (F : (q : ℕ) → PrimitiveCharacter q → ℝ) :
      (∑ x ∈ T, (Real.sqrt (w x.1) * F x.1 x.2) ^ 2) =
        ∑ q ∈ S, w q * ∑ χ : PrimitiveCharacter q, F q χ ^ 2 := by
    dsimp [T]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    have hw : 0 ≤ w q := by dsimp [w]; positivity
    rw [mul_pow, Real.sq_sqrt hw]
  have hlarge (c : ℤ → ℂ) (M : ℤ) (L : ℕ) :
      (∑ q ∈ S, w q * ∑ χ : PrimitiveCharacter q,
        ‖∑ n ∈ Finset.Icc (M + 1) (M + L), c n * χ.1 (n : ZMod q)‖ ^ 2) ≤
      largeSieveBound L (1 / (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc (M + 1) (M + L), ‖c n‖ ^ 2 := by
    calc
      _ ≤
          ∑ q ∈ Finset.Icc 1 Q,
            w q * ∑ χ : PrimitiveCharacter q,
              ‖∑ n ∈ Finset.Icc (M + 1) (M + L), c n * χ.1 (n : ZMod q)‖ ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hS
        intro q hq hnot
        exact mul_nonneg (by dsimp [w]; positivity)
          (Finset.sum_nonneg fun χ hχ => sq_nonneg _)
      _ ≤ _ := by
        simpa [w] using weighted_primitive_bombieri_davenport c M L Q hQ
  rw [hsquare_flat A, hsquare_flat B]
  apply mul_le_mul
  · exact hlarge a Ma Na
  · exact hlarge b Mb Nb
  · exact Finset.sum_nonneg fun q hq => mul_nonneg (by dsimp [w]; positivity)
      (Finset.sum_nonneg fun χ hχ => sq_nonneg _)
  · unfold largeSieveBound
    positivity

theorem rankOneRectangularWeightedPrimitiveMean_le
    (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na Nb Q : ℕ) (hQ : 0 < Q)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q) :
    rankOneRectangularWeightedPrimitiveMean a b Ma Mb Na Nb S ≤
      Real.sqrt (largeSieveBound Na (1 / (Q : ℝ) ^ 2) *
        ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
      Real.sqrt (largeSieveBound Nb (1 / (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2) := by
  have hs := rankOneRectangularWeightedPrimitiveMean_sq_le
    a b Ma Mb Na Nb Q hQ S hS
  have hA : 0 ≤ largeSieveBound Na (1 / (Q : ℝ) ^ 2) *
      ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2 := by
    unfold largeSieveBound
    positivity
  have hB : 0 ≤ largeSieveBound Nb (1 / (Q : ℝ) ^ 2) *
      ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2 := by
    unfold largeSieveBound
    positivity
  have hright : 0 ≤
      Real.sqrt (largeSieveBound Na (1 / (Q : ℝ) ^ 2) *
        ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na), ‖a m‖ ^ 2) *
      Real.sqrt (largeSieveBound Nb (1 / (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (rankOneRectangularWeightedPrimitiveMean_nonneg
    a b Ma Mb Na Nb S) hright).mp
  rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  exact hs

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVLowHighConductor

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

def logConductorThreshold (N C : ℕ) : ℕ :=
  Nat.floor (Real.log (N : ℝ) ^ C)

def lowConductorSet (N Q C : ℕ) : Finset ℕ :=
  (Finset.Icc 2 Q).filter fun d => d ≤ logConductorThreshold N C

def highConductorSet (N Q C : ℕ) : Finset ℕ :=
  (Finset.Icc 2 Q).filter fun d => logConductorThreshold N C < d

lemma lowConductorSet_disjoint_highConductorSet (N Q C : ℕ) :
    Disjoint (lowConductorSet N Q C) (highConductorSet N Q C) := by
  apply Finset.disjoint_left.2
  intro d hdL hdH
  simp only [lowConductorSet, highConductorSet, Finset.mem_filter] at hdL hdH
  omega

lemma lowConductorSet_union_highConductorSet (N Q C : ℕ) :
    lowConductorSet N Q C ∪ highConductorSet N Q C = Finset.Icc 2 Q := by
  ext d
  simp only [lowConductorSet, highConductorSet, Finset.mem_union,
    Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases hd : d ≤ logConductorThreshold N C
    · exact Or.inl ⟨h, hd⟩
    · exact Or.inr ⟨h, by omega⟩

def directConductorMeanOn (a : ℤ → ℂ) (N Q : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, directConductorWeight Q d *
    ∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ

def lowConductorPhysical (N Q C : ℕ) : ℝ :=
  directConductorMeanOn vonMangoldtIntegerCoeff N Q (lowConductorSet N Q C)

def highConductorPhysical (N Q C : ℕ) : ℝ :=
  directConductorMeanOn vonMangoldtIntegerCoeff N Q (highConductorSet N Q C)

theorem directConductorMean_low_high (a : ℤ → ℂ) (N Q C : ℕ) :
    (∑ d ∈ Finset.Icc 2 Q, directConductorWeight Q d *
      ∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ) =
      directConductorMeanOn a N Q (lowConductorSet N Q C) +
        directConductorMeanOn a N Q (highConductorSet N Q C) := by
  unfold directConductorMeanOn
  rw [← Finset.sum_union (lowConductorSet_disjoint_highConductorSet N Q C)]
  rw [lowConductorSet_union_highConductorSet]

def lowConductorArithmeticMass (N Q C : ℕ) : ℝ :=
  ∑ d ∈ lowConductorSet N Q C,
    directConductorWeight Q d * Fintype.card (PrimitiveCharacter d)

theorem lowConductorPhysical_le_of_primitivePrefix
    (N Q C : ℕ) (X : ℝ)
    (_hX : 0 ≤ X)
    (hSW : ∀ d ∈ lowConductorSet N Q C,
      ∀ ψ : PrimitiveCharacter d,
        primitivePrefixAmplitude vonMangoldtIntegerCoeff N d ψ ≤ X) :
    lowConductorPhysical N Q C ≤ lowConductorArithmeticMass N Q C * X := by
  unfold lowConductorPhysical directConductorMeanOn lowConductorArithmeticMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  have hw : 0 ≤ directConductorWeight Q d := by
    unfold directConductorWeight
    exact Finset.sum_nonneg fun _ _ => by positivity
  calc
    directConductorWeight Q d *
        (∑ ψ : PrimitiveCharacter d,
          primitivePrefixAmplitude vonMangoldtIntegerCoeff N d ψ) ≤
        directConductorWeight Q d *
          (∑ _ψ : PrimitiveCharacter d, X) := by
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ψ _ => hSW d hd ψ) hw
    _ = (directConductorWeight Q d *
          Fintype.card (PrimitiveCharacter d)) * X := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            ring

def apNormalizedPrimitiveMeanOn
    (a : ℤ → ℂ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, ((d.totient : ℝ)⁻¹) *
    ∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ

def primitivePrefixSquareLedgerOn
    (a : ℤ → ℂ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, ((d : ℝ) / (d.totient : ℝ)) *
    ∑ ψ : PrimitiveCharacter d,
      primitiveCharacterPrefixMaxSquare a 0 N d ψ

def highConductorHarmonicFactor (Q R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc (R + 1) Q, ((d : ℝ)⁻¹)

theorem apNormalizedPrimitiveMeanOn_high_sq_le
    (a : ℤ → ℂ) (N Q R : ℕ)
    (hcard : ∀ d ∈ Finset.Icc (R + 1) Q,
      Fintype.card (PrimitiveCharacter d) ≤ d.totient) :
    apNormalizedPrimitiveMeanOn a N (Finset.Icc (R + 1) Q) ^ 2 ≤
      highConductorHarmonicFactor Q R *
        primitivePrefixSquareLedgerOn a N (Finset.Icc (R + 1) Q) := by
  let T : ℕ → ℝ := fun d => ((d.totient : ℝ)⁻¹) *
    ∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ
  let B : ℕ → ℝ := fun d => ((d : ℝ) / (d.totient : ℝ)) *
    ∑ ψ : PrimitiveCharacter d,
      primitiveCharacterPrefixMaxSquare a 0 N d ψ
  have hTB (d : ℕ) (hd : d ∈ Finset.Icc (R + 1) Q) :
      (d : ℝ) * T d ^ 2 ≤ B d := by
    have hd0 : 0 < d := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    have hφ : (0 : ℝ) < d.totient := by
      exact_mod_cast Nat.totient_pos.mpr hd0
    let A : PrimitiveCharacter d → ℝ := fun ψ => primitivePrefixAmplitude a N d ψ
    have hs := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (PrimitiveCharacter d))) (f := A)
    have hs' : (∑ ψ : PrimitiveCharacter d, A ψ) ^ 2 ≤
        (d.totient : ℝ) * ∑ ψ : PrimitiveCharacter d, A ψ ^ 2 := by
      refine hs.trans ?_
      gcongr
      exact_mod_cast hcard d hd
    have hamp : (∑ ψ : PrimitiveCharacter d, A ψ ^ 2) =
        ∑ ψ : PrimitiveCharacter d,
          primitiveCharacterPrefixMaxSquare a 0 N d ψ := by
      apply Finset.sum_congr rfl
      intro ψ hψ
      exact primitivePrefixAmplitude_sq a N d ψ
    dsimp [T, B]
    rw [hamp] at hs'
    rw [div_eq_mul_inv]
    field_simp
    nlinarith
  have hsplit : apNormalizedPrimitiveMeanOn a N (Finset.Icc (R + 1) Q) =
      ∑ d ∈ Finset.Icc (R + 1) Q,
        (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ) * T d) := by
    unfold apNormalizedPrimitiveMeanOn
    apply Finset.sum_congr rfl
    intro d hd
    have hd0N : 0 < d := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0N
    have hsne : Real.sqrt (d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd0
    dsimp [T]
    field_simp
  rw [hsplit]
  refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (R + 1) Q)
    (fun d => (Real.sqrt (d : ℝ))⁻¹)
    (fun d => Real.sqrt (d : ℝ) * T d)).trans ?_
  have hfirst :
      (∑ d ∈ Finset.Icc (R + 1) Q, (Real.sqrt (d : ℝ))⁻¹ ^ 2) =
        highConductorHarmonicFactor Q R := by
    unfold highConductorHarmonicFactor
    apply Finset.sum_congr rfl
    intro d hd
    rw [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)]
  rw [hfirst]
  apply mul_le_mul_of_nonneg_left
  · unfold primitivePrefixSquareLedgerOn
    apply Finset.sum_le_sum
    intro d hd
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)]
    exact hTB d hd
  · unfold highConductorHarmonicFactor
    positivity

theorem highConductorHarmonicFactor_le (Q R : ℕ) :
    highConductorHarmonicFactor Q R ≤ conductorHarmonicFactor Q := by
  unfold highConductorHarmonicFactor conductorHarmonicFactor
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_left (by omega)
  · intro d hd hnot
    positivity

def highConductorVaughanTypeIMean (N Q C u v : ℕ) : ℝ :=
  apNormalizedPrimitiveMeanOn
    (vaughanTypeICoeff vaughanUnitIntegerCoeff u v) N
    (highConductorSet N Q C)

def highConductorVaughanTypeIIMean (N Q C u v : ℕ) : ℝ :=
  apNormalizedPrimitiveMeanOn
    (vaughanTypeIICoeff vaughanUnitIntegerCoeff u v) N
    (highConductorSet N Q C)

def highConductorVaughanSmallMean (N Q C v : ℕ) : ℝ :=
  apNormalizedPrimitiveMeanOn
    (vaughanSmallCoeff vaughanUnitIntegerCoeff v) N
    (highConductorSet N Q C)

structure StandardBVPhysicalTerms where
  nonprincipal : ℝ
  principal : ℝ
  principalBad : ℝ
  primePower : ℝ
  chebyshevToLi : ℝ

def StandardBVPhysicalTerms.total (P : StandardBVPhysicalTerms) (abel : ℝ) : ℝ :=
  abel * (P.nonprincipal + P.principal + P.principalBad + P.primePower) +
    P.chebyshevToLi

def nonprincipalLambdaPhysical (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
    ∑ χ ∈ nonprincipalCharacters q,
      lambdaCharacterPrefixMaxAmplitude N q χ

def principalGlobalPhysical (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
    principalLambdaPrefixMaxError N 1

def principalBadPhysical (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
    ((Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ))

def primePowerPhysical (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, lambdaPrimePowerCorrectionPrefixMaxError N q

def chebyshevToLiPhysical (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
    globalChebyshevToLiSourcePrefixMaxError N

def concreteStandardBVPhysicalTerms (N Q : ℕ) : StandardBVPhysicalTerms where
  nonprincipal := nonprincipalLambdaPhysical N Q
  principal := principalGlobalPhysical N Q
  principalBad := principalBadPhysical N Q
  primePower := primePowerPhysical N Q
  chebyshevToLi := chebyshevToLiPhysical N Q

theorem sum_standardPrimeAPPrefixMaxError_le_concretePhysical
    (N Q : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ Finset.Icc 1 Q,
      MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPPrefixMaxError N q) ≤
      (concreteStandardBVPhysicalTerms N Q).total
        (discreteAbelAmplifierPrefixMax N) := by
  have hsplit :
      (∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
        (principalLambdaPrefixMaxError N 1 +
          (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) +
          ∑ χ ∈ nonprincipalCharacters q,
            lambdaCharacterPrefixMaxAmplitude N q χ)) =
        nonprincipalLambdaPhysical N Q + principalGlobalPhysical N Q +
          principalBadPhysical N Q := by
    unfold nonprincipalLambdaPhysical principalGlobalPhysical principalBadPhysical
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q,
        (discreteAbelAmplifierPrefixMax N *
          ((q.totient : ℝ)⁻¹ *
              (principalLambdaPrefixMaxError N 1 +
                (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) +
                ∑ χ ∈ nonprincipalCharacters q,
                  lambdaCharacterPrefixMaxAmplitude N q χ) +
            lambdaPrimePowerCorrectionPrefixMaxError N q) +
          (q.totient : ℝ)⁻¹ * globalChebyshevToLiSourcePrefixMaxError N) := by
          apply Finset.sum_le_sum
          intro q hq
          exact standardPrimeAPPrefixMaxError_le_global_principal_bridge
            (Finset.mem_Icc.mp hq).1 hN
    _ = (concreteStandardBVPhysicalTerms N Q).total
        (discreteAbelAmplifierPrefixMax N) := by
          change _ =
            discreteAbelAmplifierPrefixMax N *
                (nonprincipalLambdaPhysical N Q + principalGlobalPhysical N Q +
                  principalBadPhysical N Q + primePowerPhysical N Q) +
              chebyshevToLiPhysical N Q
          unfold primePowerPhysical chebyshevToLiPhysical
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_add_distrib, hsplit]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedNonquadraticPointwiseSiegelWalfisz

open Set Function Filter Complex Real MeasureTheory

namespace AnalyticNumberTheory.LargeSieve

noncomputable section

def nonquadraticPointwiseSWHeightExponent (D : ℕ) : ℕ := 2 * D + 30

def nonquadraticPointwiseSWHeight (D N : ℕ) : ℝ :=
  Real.log (N : ℝ) ^ nonquadraticPointwiseSWHeightExponent D

def nonquadraticPointwiseSWEpsilon (D N : ℕ) : ℝ :=
  (Real.log (N : ℝ) ^ (D + 3))⁻¹

def nonquadraticPointwiseSWDelta (N : ℕ) : ℝ :=
  (Real.log (N : ℝ))⁻¹

theorem dirichletLTwistedSmoothedConductorLogLM_le_loglog_pointwise
    (C D N q : ℕ) [NeZero q] (hlog : Real.exp 1 ≤ Real.log (N : ℝ))
    (hq : q ≤ logConductorThreshold N C) :
    dirichletLTwistedSmoothedConductorLogLM q
        (nonquadraticPointwiseSWHeight D N) ≤
      (C + nonquadraticPointwiseSWHeightExponent D + 3 : ℕ) *
        Real.log (Real.log (N : ℝ)) := by
  let L := Real.log (N : ℝ)
  let B := nonquadraticPointwiseSWHeightExponent D
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hlog
  have hL1 : 1 ≤ L := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le.trans hlog
  have hlogL1 : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hLpos).2 hlog
  have hqR : (q : ℝ) ≤ L ^ C := by
    calc
      (q : ℝ) ≤ logConductorThreshold N C := by exact_mod_cast hq
      _ ≤ L ^ C := by
        dsimp only [logConductorThreshold, L]
        simpa only [L] using
          (Nat.floor_le (pow_nonneg hLpos.le C))
  have hfloor :
      (⌊nonquadraticPointwiseSWHeight D N⌋₊ : ℝ) ≤
        nonquadraticPointwiseSWHeight D N := by
    exact Nat.floor_le (by
      dsimp only [nonquadraticPointwiseSWHeight]
      positivity)
  have hheight :
      (dirichletLNonquadraticConductorLogHeightBlock
          (nonquadraticPointwiseSWHeight D N) : ℝ) ≤ 2 * L ^ B := by
    dsimp only [dirichletLNonquadraticConductorLogHeightBlock]
    rw [Nat.cast_add, Nat.cast_one]
    calc
      (⌊nonquadraticPointwiseSWHeight D N⌋₊ : ℝ) + 1 ≤
          nonquadraticPointwiseSWHeight D N + 1 := by linarith
      _ = L ^ B + 1 := by rfl
      _ ≤ 2 * L ^ B := by
        have hpow : 1 ≤ L ^ B := one_le_pow₀ hL1
        linarith
  have hcut :
      (dirichletLTwistedSmoothedConductorLogCutoff q
          (nonquadraticPointwiseSWHeight D N) : ℝ) ≤
        2 * L ^ (C + B) := by
    dsimp only [dirichletLTwistedSmoothedConductorLogCutoff,
      dirichletLNonquadraticConductorLogCutoff]
    rw [Nat.cast_mul]
    calc
      (q : ℝ) * dirichletLNonquadraticConductorLogHeightBlock
          (nonquadraticPointwiseSWHeight D N) ≤ L ^ C * (2 * L ^ B) :=
        mul_le_mul hqR hheight (by positivity) (by positivity)
      _ = 2 * L ^ (C + B) := by rw [pow_add]; ring
  have hcutpos :
      0 < (dirichletLTwistedSmoothedConductorLogCutoff q
          (nonquadraticPointwiseSWHeight D N) : ℝ) := by
    have hq0 : 0 < q := NeZero.pos q
    have hh0 : 0 < dirichletLNonquadraticConductorLogHeightBlock
        (nonquadraticPointwiseSWHeight D N) := by
      dsimp only [dirichletLNonquadraticConductorLogHeightBlock]
      omega
    dsimp only [dirichletLTwistedSmoothedConductorLogCutoff,
      dirichletLNonquadraticConductorLogCutoff]
    exact_mod_cast Nat.mul_pos hq0 hh0
  have hlogcut := Real.log_le_log hcutpos hcut
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ (ne_of_gt hLpos)),
    Real.log_pow] at hlogcut
  norm_num only [Nat.cast_add] at hlogcut
  have hlog2 : Real.log (2 : ℝ) ≤ Real.log L := by
    apply Real.log_le_log (by norm_num)
    exact (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]).trans hlog
  dsimp only [dirichletLTwistedSmoothedConductorLogLM]
  calc
    1 + Real.log (dirichletLTwistedSmoothedConductorLogCutoff q
        (nonquadraticPointwiseSWHeight D N) : ℝ) ≤
        1 + (Real.log 2 + (C + B) * Real.log L) := by linarith
    _ ≤ (C + B + 3 : ℕ) * Real.log L := by
      norm_num only [Nat.cast_add, Nat.cast_ofNat]
      nlinarith

theorem eventually_nonquadraticPointwiseSW_leftEdge
    (C D E : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ _inst : NeZero q,
      q ≤ logConductorThreshold N C →
      (N : ℝ) ^ (dirichletLTwistedSmoothedConductorLogFinalLeft q
          (nonquadraticPointwiseSWHeight D N)) ≤
        (N : ℝ) / Real.log (N : ℝ) ^ E := by
  let B := nonquadraticPointwiseSWHeightExponent D
  let A : ℝ := C + B + 3
  let M : ℝ := E + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  let c : ℝ := (4 * 4398046511104 * A ^ 9 * M)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (10 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound hc
  have hlogtop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmallN : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (Real.log (N : ℝ)) ^ (10 : ℝ)‖ ≤
        c * ‖Real.log (N : ℝ) ^ (1 : ℝ)‖ := hlogtop.eventually hsmall
  filter_upwards [hsmallN,
      hlogtop.eventually (eventually_ge_atTop (Real.exp 1)),
      eventually_gt_atTop (0 : ℕ)] with N hsmallN hlog hN0
  intro q _inst hq
  let L := Real.log (N : ℝ)
  let z := Real.log L
  let LM := dirichletLTwistedSmoothedConductorLogLM q
    (nonquadraticPointwiseSWHeight D N)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hlog
  have hz1 : 1 ≤ z := (Real.le_log_iff_exp_le hLpos).2 hlog
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hLM := dirichletLTwistedSmoothedConductorLogLM_le_loglog_pointwise
    C D N q hlog hq
  have hLMpos : 0 < LM := by
    dsimp only [LM, dirichletLTwistedSmoothedConductorLogLM]
    have hcut : 0 < (dirichletLTwistedSmoothedConductorLogCutoff q
        (nonquadraticPointwiseSWHeight D N) : ℝ) := by
      have hq0 : 0 < q := NeZero.pos q
      have hh0 : 0 < dirichletLNonquadraticConductorLogHeightBlock
          (nonquadraticPointwiseSWHeight D N) := by
        dsimp only [dirichletLNonquadraticConductorLogHeightBlock]
        omega
      dsimp only [dirichletLTwistedSmoothedConductorLogCutoff,
        dirichletLNonquadraticConductorLogCutoff]
      exact_mod_cast Nat.mul_pos hq0 hh0
    have hcut1 : 1 ≤ dirichletLTwistedSmoothedConductorLogCutoff q
        (nonquadraticPointwiseSWHeight D N) := by exact_mod_cast hcut
    have hlogcut : 0 ≤ Real.log (dirichletLTwistedSmoothedConductorLogCutoff q
        (nonquadraticPointwiseSWHeight D N) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hcut1)
    linarith
  have hLM' : LM ≤ A * z := by
    simpa only [LM, A, B, z, Nat.cast_add, Nat.cast_ofNat] using hLM
  have hLM9 : LM ^ 9 ≤ A ^ 9 * z ^ 9 := by
    calc
      LM ^ 9 ≤ (A * z) ^ 9 := pow_le_pow_left₀ hLMpos.le hLM' 9
      _ = A ^ 9 * z ^ 9 := by rw [mul_pow]
  have hsmall' : z ^ 10 ≤ c * L := by
    have hsmallR : z ^ (10 : ℝ) ≤ c * L := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hzpos.le 10),
        Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le 1), Real.rpow_one] at hsmallN
      exact hsmallN
    rw [← Real.rpow_natCast]
    exact hsmallR
  have hkey : 4 * 4398046511104 * LM ^ 9 * M * z ≤ L := by
    calc
      4 * 4398046511104 * LM ^ 9 * M * z ≤
          4 * 4398046511104 * (A ^ 9 * z ^ 9) * M * z := by gcongr
      _ = (4 * 4398046511104 * A ^ 9 * M) * z ^ 10 := by ring
      _ ≤ (4 * 4398046511104 * A ^ 9 * M) * (c * L) := by gcongr
      _ = L := by
        dsimp only [c]
        field_simp
  have hwidth : M * z ≤
      dirichletLTwistedSmoothedConductorLogEdgeWidth q
          (nonquadraticPointwiseSWHeight D N) / 4 * L := by
    dsimp only [dirichletLTwistedSmoothedConductorLogEdgeWidth]
    change M * z ≤ (1 / (4398046511104 * LM ^ 9)) / 4 * L
    rw [div_mul_eq_mul_div, one_div, inv_mul_eq_div, div_div]
    rw [le_div_iff₀ (show 0 < (4398046511104 * LM ^ 9) * 4 by positivity)]
    nlinarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hexp : Real.exp (-(dirichletLTwistedSmoothedConductorLogEdgeWidth q
      (nonquadraticPointwiseSWHeight D N) / 4 * L)) ≤ Real.exp (-M * z) := by
    exact Real.exp_le_exp.mpr (by linarith)
  have hL1 : 1 ≤ L := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le.trans hlog
  have hpow : Real.exp (-M * z) ≤ (Real.log (N : ℝ) ^ E)⁻¹ := by
    calc
      Real.exp (-M * z) = L ^ (-M) := by
        rw [Real.rpow_def_of_pos hLpos]
        congr 1
        dsimp only [z]
        ring
      _ ≤ L ^ (-(E : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [M]; linarith)
      _ = (Real.log (N : ℝ) ^ E)⁻¹ := by
        rw [Real.rpow_neg hLpos.le, Real.rpow_natCast]
  rw [dirichletLTwistedSmoothedConductorLogFinalLeft,
    Real.rpow_def_of_pos hNpos]
  rw [show Real.log (N : ℝ) *
      (1 - dirichletLTwistedSmoothedConductorLogEdgeWidth q
        (nonquadraticPointwiseSWHeight D N) / 4) =
      Real.log (N : ℝ) +
        (-(dirichletLTwistedSmoothedConductorLogEdgeWidth q
          (nonquadraticPointwiseSWHeight D N) / 4 * L)) by
      dsimp only [L]; ring, Real.exp_add, Real.exp_log hNpos]
  calc
    (N : ℝ) * Real.exp (-(dirichletLTwistedSmoothedConductorLogEdgeWidth q
        (nonquadraticPointwiseSWHeight D N) / 4 * L)) ≤
        (N : ℝ) * Real.exp (-M * z) := by gcongr
    _ ≤ (N : ℝ) * (Real.log (N : ℝ) ^ E)⁻¹ := by gcongr
    _ = (N : ℝ) / Real.log (N : ℝ) ^ E := by rw [div_eq_mul_inv]

private theorem wu133_rpow_one_add_inv_log_nat (N : ℕ) (hN : 1 < N) :
    (N : ℝ) ^ (1 + (Real.log (N : ℝ))⁻¹) = Real.exp 1 * N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hlog : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hN)).ne'
  rw [Real.rpow_add hNr, Real.rpow_one, Real.rpow_def_of_pos hNr]
  rw [mul_inv_cancel₀ hlog]
  ring

theorem norm_lambdaCharacterPrefix_le_const_mul_self
    (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖lambdaCharacterPrefix N q χ‖ ≤ (Real.log 4 + 4) * N := by
  rw [lambdaCharacterPrefix]
  calc
    ‖∑ n ∈ Finset.range (N + 1), DirichletCharacter.twistedVonMangoldtCoeff χ n‖ ≤
        ∑ n ∈ Finset.range (N + 1), ‖DirichletCharacter.twistedVonMangoldtCoeff χ n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [DirichletCharacter.twistedVonMangoldtCoeff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (DirichletCharacter.norm_le_one χ n)
    _ = Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi_eq_sum_range]
      norm_num
    _ ≤ (Real.log 4 + 4) * N :=
      Chebyshev.psi_le_const_mul_self (by positivity)

theorem exists_uniform_twistedSmoothedPsiClose
    {SmoothingF : ℝ → ℝ} (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (X : ℝ), 3 < X → ∀ (ε : ℝ), 0 < ε → ε < 1 → 2 < X * ε →
      ‖DirichletCharacter.twistedSmoothedPsi χ SmoothingF ε X -
        lambdaCharacterPrefix ⌊X⌋₊ q χ‖ ≤ C * ε * X * Real.log X := by
  have _ := diffSmoothingF
  obtain ⟨c₁, c₁_pos, c₁_eq, hc₁⟩ :=
    Smooth1Properties_below suppSmoothingF mass_one
  obtain ⟨c₂, c₂_pos, c₂_eq, hc₂⟩ :=
    Smooth1Properties_above suppSmoothingF
  have c₁_lt : c₁ < 1 := by
    rw [c₁_eq]
    exact lt_trans Real.log_two_lt_d9 (by norm_num)
  have c₂_lt : c₂ < 2 := by
    rw [c₂_eq]
    nth_rewrite 3 [← mul_one 2]
    apply mul_lt_mul'
    · rfl
    · exact lt_trans Real.log_two_lt_d9 (by norm_num)
    · exact Real.log_nonneg (by norm_num)
    · positivity
  let C₀ : ℝ := 6 * (3 * c₁ + c₂)
  have C₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨2 * C₀, mul_pos (by norm_num) C₀_pos, ?_⟩
  intro q _ χ X X_gt_three ε ε_pos ε_lt_one Xε_gt_two
  have X_pos : 0 < X := by linarith
  have n_div_X_pos {n : ℕ} (hn : 0 < n) : 0 < (n : ℝ) / X := by positivity
  have smoothAbove (n : ℕ) (hn : 0 < n) :
      Smooth1 SmoothingF ε (n / X) ≤ 1 :=
    Smooth1LeOne SmoothingFnonneg mass_one ε_pos (n_div_X_pos hn)
  have smoothBelow (n : ℕ) (hn : 0 < n) :
      0 ≤ Smooth1 SmoothingF ε (n / X) :=
    Smooth1Nonneg SmoothingFnonneg (n_div_X_pos hn) ε_pos
  have smoothOne (n : ℕ) (hn : 0 < n)
      (hnle : (n : ℝ) ≤ X * (1 - c₁ * ε)) :
      Smooth1 SmoothingF ε (n / X) = 1 := by
    apply hc₁ (ε := ε) (n / X) ε_pos (n_div_X_pos hn)
    exact (div_le_iff₀' X_pos).mpr hnle
  have smoothZero (n : ℕ)
      (hn : 1 + c₂ * ε ≤ (n : ℝ) / X) :
      Smooth1 SmoothingF ε (n / X) = 0 :=
    hc₂ (ε := ε) (n / X) ⟨ε_pos, ε_lt_one⟩ hn
  have X_bound_1 : 1 ≤ X * ε * c₁ := by
    rw [c₁_eq, ← div_le_iff₀]
    · have h : 1 / Real.log 2 < 2 := by
        nth_rewrite 2 [← one_div_one_div 2]
        rw [one_div_lt_one_div]
        · exact lt_of_le_of_lt (by norm_num) Real.log_two_gt_d9
        · exact Real.log_pos (by norm_num)
        · norm_num
      exact le_of_lt (h.trans Xε_gt_two)
    · exact Real.log_pos (by norm_num)
  have X_bound_2 : 1 ≤ X * ε * c₂ := by
    rw [c₂_eq, ← div_le_iff₀]
    · have h : 1 / (2 * Real.log 2) < 2 := by
        nth_rewrite 3 [← one_div_one_div 2]
        rw [one_div_lt_one_div, ← one_mul (1 / 2)]
        · apply mul_lt_mul
          · norm_num
          · exact le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
          · norm_num
          · norm_num
        · norm_num
          exact Real.log_pos (by norm_num)
        · norm_num
      exact le_of_lt (h.trans Xε_gt_two)
    · norm_num
      exact Real.log_pos (by norm_num)
  exact DirichletCharacter.twistedSmoothedPsiClose_aux
    SmoothingF c₁ c₁_pos c₁_lt c₂ c₂_pos c₂_lt hc₂ C₀ rfl
    ε ε_pos ε_lt_one X X_pos X_gt_three X_bound_1 X_bound_2
    smoothAbove smoothBelow smoothOne smoothZero χ

theorem exists_nonquadraticExactPrefix_of_four_payments
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) :
    ∃ K > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {T d ε X R : ℝ}, χ ^ 2 ≠ 1 → 3 ≤ T → 0 < d → d ≤ 1 →
      0 < ε → ε < 1 → 3 < X → 2 < X * ε → 0 ≤ R →
      T * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
          X ^ (dirichletLTwistedSmoothedConductorLogFinalLeft q T) / ε ≤ R →
      (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 * X ^ (1 + d) /
          (ε * (1 + T ^ 2)) ≤ R →
      X ^ (1 + d) * (1 + d⁻¹ ^ 2) / (ε * T) ≤ R →
      ε * X * Real.log X ≤ R →
      ‖lambdaCharacterPrefix ⌊X⌋₊ q χ‖ ≤ K * R := by
  obtain ⟨K₀, hK₀, hcontour⟩ :=
    exists_dirichletLTwistedSmoothedNonquadraticErrorAssembly
      diffν νpos suppν mass_one
  obtain ⟨C₀, hC₀, hclose⟩ :=
    exists_uniform_twistedSmoothedPsiClose diffν suppν νpos mass_one
  let K := 3 * K₀ + C₀ + 1
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro q _ χ T d ε X R hχ hT hd hd1 hε hε1 hX hXε hR
    hleft hhoriz htail hsmooth
  have hs := hcontour (X := X) χ hχ hT hd hd1 hε hε1 (by linarith)
  have hc := hclose χ X hX ε hε hε1 hXε
  have hsmoothed : ‖DirichletCharacter.twistedSmoothedPsi χ ν ε X‖ ≤
      3 * K₀ * R := by
    calc
      _ ≤ K₀ *
          (T * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
                X ^ (dirichletLTwistedSmoothedConductorLogFinalLeft q T) / ε +
            (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 * X ^ (1 + d) /
                (ε * (1 + T ^ 2)) +
            X ^ (1 + d) * (1 + d⁻¹ ^ 2) / (ε * T)) := hs
      _ ≤ K₀ * (R + R + R) := by gcongr
      _ = 3 * K₀ * R := by ring
  have hremove :
      ‖DirichletCharacter.twistedSmoothedPsi χ ν ε X -
          lambdaCharacterPrefix ⌊X⌋₊ q χ‖ ≤ C₀ * R := by
    calc
      _ ≤ C₀ * ε * X * Real.log X := hc
      _ = C₀ * (ε * X * Real.log X) := by ring
      _ ≤ C₀ * R := mul_le_mul_of_nonneg_left hsmooth hC₀.le
  calc
    ‖lambdaCharacterPrefix ⌊X⌋₊ q χ‖ =
        ‖DirichletCharacter.twistedSmoothedPsi χ ν ε X -
          (DirichletCharacter.twistedSmoothedPsi χ ν ε X -
            lambdaCharacterPrefix ⌊X⌋₊ q χ)‖ := by ring_nf
    _ ≤ ‖DirichletCharacter.twistedSmoothedPsi χ ν ε X‖ +
        ‖DirichletCharacter.twistedSmoothedPsi χ ν ε X -
          lambdaCharacterPrefix ⌊X⌋₊ q χ‖ := norm_sub_le _ _
    _ ≤ 3 * K₀ * R + C₀ * R := add_le_add hsmoothed hremove
    _ ≤ K * R := by dsimp only [K]; nlinarith

set_option maxRecDepth 1024 in

theorem eventually_nonquadraticPointwiseSW_four_payments (C D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ _inst : NeZero q,
      q ≤ logConductorThreshold N C →
      let P := D + 20
      let T := nonquadraticPointwiseSWHeight P N
      let d := nonquadraticPointwiseSWDelta N
      let ε := nonquadraticPointwiseSWEpsilon P N
      let R := (N : ℝ) / Real.log (N : ℝ) ^ D
      3 ≤ T ∧ 0 < d ∧ d ≤ 1 ∧ 0 < ε ∧ ε < 1 ∧ 3 < (N : ℝ) ∧
      2 < (N : ℝ) * ε ∧ 0 ≤ R ∧
      T * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
          (N : ℝ) ^ (dirichletLTwistedSmoothedConductorLogFinalLeft q T) / ε ≤ R ∧
      (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
          (N : ℝ) ^ (1 + d) / (ε * (1 + T ^ 2)) ≤ R ∧
      (N : ℝ) ^ (1 + d) * (1 + d⁻¹ ^ 2) / (ε * T) ≤ R ∧
      ε * (N : ℝ) * Real.log (N : ℝ) ≤ R := by
  let P := D + 20
  let B := nonquadraticPointwiseSWHeightExponent P
  let A : ℝ := C + B + 3
  let E := B + P + D + 20
  have hleft := eventually_nonquadraticPointwiseSW_leftEdge C P E
  have hlogtop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpoly := hlogtop.eventually
    (eventually_ge_atTop (max (Real.exp 1) (max (A ^ 11) 4)))
  have hsqrtReal :=
    (Real.isLittleO_pow_log_id_atTop (n := 2 * (P + 4))).eventuallyLE
  have hsqrtNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsqrtReal
  have hsqrt : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ^ (P + 4) ≤ Real.sqrt N := by
    filter_upwards [hsqrtNat, eventually_ge_atTop (2 : ℕ)] with N hlog hN2
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ N by omega))
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0 _),
      Real.norm_eq_abs, id_eq, abs_of_nonneg hN0] at hlog
    rw [show 2 * (P + 4) = (P + 4) * 2 by omega, pow_mul] at hlog
    nlinarith [Real.sq_sqrt hN0, Real.sqrt_nonneg (N : ℝ)]
  filter_upwards [hleft, hpoly, hsqrt, eventually_ge_atTop (4 : ℕ)] with
      N hleft hLlarge hsqrt hN
  intro q _inst hq
  let L := Real.log (N : ℝ)
  let T := nonquadraticPointwiseSWHeight P N
  let d := nonquadraticPointwiseSWDelta N
  let ε := nonquadraticPointwiseSWEpsilon P N
  let R := (N : ℝ) / L ^ D
  have hexpL : Real.exp 1 ≤ L := (le_max_left _ _).trans hLlarge
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hexpL
  have hL1 : 1 ≤ L := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le.trans
    hexpL
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hA11 : A ^ 11 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hLlarge)
  have hlogL : Real.log L ≤ L := Real.log_le_self hLpos.le
  have hLM0 := dirichletLTwistedSmoothedConductorLogLM_le_loglog_pointwise
    C P N q hexpL hq
  have hLM : dirichletLTwistedSmoothedConductorLogLM q T ≤ A * L := by
    calc
      _ ≤ (C + nonquadraticPointwiseSWHeightExponent P + 3 : ℕ) * L :=
        hLM0.trans (mul_le_mul_of_nonneg_left hlogL (by positivity))
      _ = A * L := by norm_num [A, B]
  have hLMpos : 0 < dirichletLTwistedSmoothedConductorLogLM q T := by
    dsimp only [dirichletLTwistedSmoothedConductorLogLM]
    have hc : (1 : ℝ) ≤ dirichletLTwistedSmoothedConductorLogCutoff q T := by
      exact_mod_cast (show 1 ≤ dirichletLTwistedSmoothedConductorLogCutoff q T by
        dsimp only [dirichletLTwistedSmoothedConductorLogCutoff,
          dirichletLNonquadraticConductorLogCutoff,
          dirichletLNonquadraticConductorLogHeightBlock]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne q) (by omega)))
    linarith [Real.log_nonneg hc]
  have hLM11 : (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 ≤ L ^ 12 := by
    calc
      _ ≤ (A * L) ^ 11 := pow_le_pow_left₀ hLMpos.le hLM 11
      _ = A ^ 11 * L ^ 11 := by rw [mul_pow]
      _ ≤ L * L ^ 11 := mul_le_mul_of_nonneg_right hA11 (pow_nonneg hLpos.le _)
      _ = L ^ 12 := by ring
  have hT : T = L ^ B := rfl
  have hd : d = L⁻¹ := rfl
  have heps : ε = (L ^ (P + 3))⁻¹ := rfl
  have hNpos : (0 : ℝ) < N := by positivity
  have hNpow : (N : ℝ) ^ (1 + d) = Real.exp 1 * N := by
    simpa only [hd] using wu133_rpow_one_add_inv_log_nat N (by omega)
  have hR0 : 0 ≤ R := div_nonneg (by positivity) (pow_nonneg hLpos.le _)
  have hleftN := hleft q _inst hq
  have hleftPay :
      T * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
          (N : ℝ) ^ (dirichletLTwistedSmoothedConductorLogFinalLeft q T) / ε ≤ R := by
    rw [hT, heps, div_inv_eq_mul]
    calc
      L ^ B * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
          (N : ℝ) ^ (dirichletLTwistedSmoothedConductorLogFinalLeft q T) * L ^ (P + 3) ≤
          L ^ B * L ^ 12 * ((N : ℝ) / L ^ E) * L ^ (P + 3) := by gcongr
      _ ≤ (N : ℝ) / L ^ D := by
        rw [div_eq_mul_inv]
        field_simp
        dsimp only [E, B, P, nonquadraticPointwiseSWHeightExponent]
        ring_nf
        gcongr
        omega
  have hhorizPay :
      (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
          (N : ℝ) ^ (1 + d) / (ε * (1 + T ^ 2)) ≤ R := by
    rw [hNpow, heps, hT]
    have hden : 0 < (L ^ (P + 3))⁻¹ * (1 + (L ^ B) ^ 2) := by positivity
    rw [div_le_iff₀ hden]
    calc
      (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 * (Real.exp 1 * N) ≤
          L ^ 12 * (4 * N) := by gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ ≤ R * ((L ^ (P + 3))⁻¹ * (1 + (L ^ B) ^ 2)) := by
        dsimp only [R]
        field_simp
        dsimp only [B, P, nonquadraticPointwiseSWHeightExponent]
        ring_nf
        have h4L : (4 : ℝ) ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLlarge)
        calc
          L ^ 35 * L ^ (D * 2) * 4 ≤ L ^ 35 * L ^ (D * 2) * L := by gcongr
          _ ≤ L ^ 140 * L ^ (D * 4) := by
            calc
              L ^ 35 * L ^ (D * 2) * L = L ^ 36 * L ^ (D * 2) := by ring
              _ ≤ L ^ 140 * L ^ (D * 4) :=
                mul_le_mul
                  (pow_le_pow_right₀ hL1 (by norm_num))
                  (pow_le_pow_right₀ hL1 (show D * 2 ≤ D * 4 by omega))
                  (pow_nonneg hLpos.le _) (pow_nonneg hLpos.le _)
          _ ≤ 1 + L ^ 140 * L ^ (D * 4) := by linarith
  have htailPay :
      (N : ℝ) ^ (1 + d) * (1 + d⁻¹ ^ 2) / (ε * T) ≤ R := by
    rw [hNpow, hd, heps, hT]
    have hdinv : (L⁻¹)⁻¹ = L := inv_inv L
    rw [hdinv]
    have hden : 0 < (L ^ (P + 3))⁻¹ * L ^ B := by positivity
    rw [div_le_iff₀ hden]
    calc
      Real.exp 1 * N * (1 + L ^ 2) ≤ 8 * N * L ^ 2 := by
        have he : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have htwo : 1 + L ^ 2 ≤ 2 * L ^ 2 := by nlinarith [sq_nonneg L, hL1]
        calc
          _ ≤ 4 * N * (1 + L ^ 2) := by gcongr
          _ ≤ 4 * N * (2 * L ^ 2) := by gcongr
          _ = 8 * N * L ^ 2 := by ring
      _ ≤ R * ((L ^ (P + 3))⁻¹ * L ^ B) := by
        dsimp only [R]
        field_simp
        dsimp only [B, P, nonquadraticPointwiseSWHeightExponent]
        ring_nf
        have h4L : (4 : ℝ) ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLlarge)
        have h8L2 : (8 : ℝ) ≤ L ^ 2 := by
          calc
            (8 : ℝ) ≤ 4 ^ 2 := by norm_num
            _ ≤ L ^ 2 := by gcongr
        calc
          L ^ 25 * L ^ (D * 2) * 8 ≤ L ^ 25 * L ^ (D * 2) * L ^ 2 := by gcongr
          _ = L ^ 27 * L ^ (D * 2) := by ring
          _ ≤ L ^ 70 * L ^ (D * 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega))
              (pow_nonneg hLpos.le _)
  have hsmoothPay : ε * (N : ℝ) * L ≤ R := by
    rw [heps]
    dsimp only [R]
    field_simp
    rw [mul_comm L, ← pow_succ]
    exact pow_le_pow_right₀ hL1 (by omega)
  have hT3 : 3 ≤ T := by
    rw [hT]
    have h4L : (4 : ℝ) ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hLlarge)
    have hLB : L ≤ L ^ B := by
      simpa only [pow_one] using pow_le_pow_right₀ hL1 (show 1 ≤ B by
        dsimp only [B, nonquadraticPointwiseSWHeightExponent]; omega)
    exact (show (3 : ℝ) ≤ 4 by norm_num).trans (h4L.trans hLB)
  have hdpos : 0 < d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := by rw [hd]; exact (inv_le_one₀ hLpos).2 hL1
  have hepspos : 0 < ε := by rw [heps]; positivity
  have heps1 : ε < 1 := by
    rw [heps]
    have hLgt1 : 1 < L := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hexpL
    exact (inv_lt_one₀ (pow_pos hLpos _)).2 (one_lt_pow₀ hLgt1 (by omega))
  have hXeps : 2 < (N : ℝ) * ε := by
    rw [heps]
    have hsqrtpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by positivity)
    rw [← div_eq_mul_inv]
    apply (lt_div_iff₀ (pow_pos hLpos _)).2
    have h2L : (2 : ℝ) ≤ L := (show (2 : ℝ) ≤ 4 by norm_num).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hLlarge))
    calc
      2 * L ^ (P + 3) ≤ L * L ^ (P + 3) :=
        mul_le_mul_of_nonneg_right h2L (pow_nonneg hLpos.le _)
      _ = L ^ (P + 4) := by rw [← pow_succ']
      _ ≤ Real.sqrt (N : ℝ) := hsqrt
      _ < (N : ℝ) := by
        have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
        exact Real.sqrt_lt_self_iff.mpr hNr
  exact ⟨hT3, hdpos, hd1, hepspos, heps1, by exact_mod_cast (show 3 < N by omega),
    hXeps, hR0, hleftPay, hhorizPay, htailPay, hsmoothPay⟩

set_option maxRecDepth 1024 in

theorem exists_nonquadraticPointwiseSiegelWalfisz_uniform
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    (C D : ℕ) :
    ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ _inst : NeZero q,
      q ≤ logConductorThreshold N C → ∀ χ : DirichletCharacter ℂ q,
        χ ^ 2 ≠ 1 → ∀ y : ℕ, y ≤ N →
          ‖lambdaCharacterPrefix y q χ‖ ≤
            K * (N : ℝ) / Real.log (N : ℝ) ^ D := by
  obtain ⟨K₀, hK₀, hexact⟩ :=
    exists_nonquadraticExactPrefix_of_four_payments diffν νpos suppν mass_one
  let c : ℝ := Real.log 4 + 4
  let K : ℝ := K₀ + 2 * c
  have hc : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hK₀K : K₀ ≤ K :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) hc)
  have h2cK : 2 * c ≤ K := le_add_of_nonneg_left hK₀.le
  refine ⟨K, hK₀.trans_le hK₀K, ?_⟩
  have hpay := eventually_nonquadraticPointwiseSW_four_payments C D
  have hsqrtReal :=
    (Real.isLittleO_pow_log_id_atTop (n := 2 * D)).eventuallyLE
  have hsqrtNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsqrtReal
  have hsqrt : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ^ D ≤ Real.sqrt N := by
    filter_upwards [hsqrtNat, eventually_ge_atTop (2 : ℕ)] with N hlog hN2
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ N by omega))
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0 _),
      Real.norm_eq_abs, id_eq, abs_of_nonneg hN0] at hlog
    rw [show 2 * D = D * 2 by omega, pow_mul] at hlog
    nlinarith [Real.sq_sqrt hN0, Real.sqrt_nonneg (N : ℝ)]
  let P := D + 20
  have hsqrtStrongReal :=
    (Real.isLittleO_pow_log_id_atTop (n := 2 * (P + 4))).eventuallyLE
  have hsqrtStrongNat :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsqrtStrongReal
  have hsqrtStrong : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ^ (P + 4) ≤ Real.sqrt N := by
    filter_upwards [hsqrtStrongNat, eventually_ge_atTop (2 : ℕ)] with N hlog hN2
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ N by omega))
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0 _),
      Real.norm_eq_abs, id_eq, abs_of_nonneg hN0] at hlog
    rw [show 2 * (P + 4) = (P + 4) * 2 by omega, pow_mul] at hlog
    nlinarith [Real.sq_sqrt hN0, Real.sqrt_nonneg (N : ℝ)]
  have hlogtop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog4ev := hlogtop.eventually (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hpay, hsqrt, hsqrtStrong, hlog4ev,
      eventually_ge_atTop (4 : ℕ)] with N hpay hsqrt hsqrtStrong hlog4 hN
  intro q _inst hq χ hχ y hy
  let T := nonquadraticPointwiseSWHeight P N
  let d := nonquadraticPointwiseSWDelta N
  let ε := nonquadraticPointwiseSWEpsilon P N
  let R := (N : ℝ) / Real.log (N : ℝ) ^ D
  obtain ⟨hT, hd, hd1, hε, hε1, hN3, hNε, hR,
    hleft, hhoriz, htail, hsmooth⟩ := hpay q _inst hq
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < N by omega))
  have hRpos : 0 < R := div_pos (by positivity) (pow_pos hlogpos _)
  by_cases hsmall : (y : ℝ) ≤ 2 * Real.sqrt N
  · have helem := norm_lambdaCharacterPrefix_le_const_mul_self y q χ
    have hsqrtN : Real.sqrt (N : ℝ) * Real.sqrt N = N := by
      rw [← pow_two, Real.sq_sqrt (by positivity)]
    have hsmallR : 2 * c * Real.sqrt N ≤ 2 * c * R := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hc)
      rw [show R = (N : ℝ) / Real.log (N : ℝ) ^ D by rfl,
        le_div_iff₀ (pow_pos hlogpos _)]
      calc
        Real.sqrt N * Real.log (N : ℝ) ^ D ≤ Real.sqrt N * Real.sqrt N := by gcongr
        _ = N := hsqrtN
    calc
      ‖lambdaCharacterPrefix y q χ‖ ≤ c * y := helem
      _ ≤ c * (2 * Real.sqrt N) := by gcongr
      _ = 2 * c * Real.sqrt N := by ring
      _ ≤ 2 * c * R := hsmallR
      _ ≤ K * R := mul_le_mul_of_nonneg_right h2cK hR
      _ = K * (N : ℝ) / Real.log (N : ℝ) ^ D := by rw [show R = (N : ℝ) /
          Real.log (N : ℝ) ^ D by rfl, mul_div_assoc]
  · have hlarge : 2 * Real.sqrt N < (y : ℝ) := lt_of_not_ge hsmall
    have hypos : (0 : ℝ) < y := lt_trans (by positivity : (0 : ℝ) < 2 * Real.sqrt N) hlarge
    have hNr4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt N := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity), Real.sqrt_nonneg (N : ℝ)]
    have hy3 : (3 : ℝ) < y := by nlinarith
    have hyN : (y : ℝ) ≤ N := by exact_mod_cast hy
    have hLMone : 1 ≤ dirichletLTwistedSmoothedConductorLogLM q T := by
      dsimp only [dirichletLTwistedSmoothedConductorLogLM]
      have hc : (1 : ℝ) ≤ dirichletLTwistedSmoothedConductorLogCutoff q T := by
        exact_mod_cast (show 1 ≤ dirichletLTwistedSmoothedConductorLogCutoff q T by
          dsimp only [dirichletLTwistedSmoothedConductorLogCutoff,
            dirichletLNonquadraticConductorLogCutoff,
            dirichletLNonquadraticConductorLogHeightBlock]
          exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne q) (by omega)))
      linarith [Real.log_nonneg hc]
    have hfinal0 : 0 ≤ dirichletLTwistedSmoothedConductorLogFinalLeft q T := by
      dsimp only [dirichletLTwistedSmoothedConductorLogFinalLeft,
        dirichletLTwistedSmoothedConductorLogEdgeWidth]
      have hp9 : 1 ≤ (dirichletLTwistedSmoothedConductorLogLM q T) ^ 9 :=
        one_le_pow₀ hLMone
      have hden : (4 : ℝ) ≤ 4 * (4398046511104 *
          (dirichletLTwistedSmoothedConductorLogLM q T) ^ 9) := by nlinarith
      rw [div_div]
      have hden' : (1 : ℝ) ≤ 4398046511104 *
          (dirichletLTwistedSmoothedConductorLogLM q T) ^ 9 * 4 := by
        nlinarith
      exact sub_nonneg.mpr ((div_le_one (by positivity)).2 hden')
    have hrpowLeft :
        (y : ℝ) ^ dirichletLTwistedSmoothedConductorLogFinalLeft q T ≤
          (N : ℝ) ^ dirichletLTwistedSmoothedConductorLogFinalLeft q T :=
      Real.rpow_le_rpow (by positivity) hyN hfinal0
    have hrpowRight : (y : ℝ) ^ (1 + d) ≤ (N : ℝ) ^ (1 + d) := by
      apply Real.rpow_le_rpow (by positivity) hyN
      linarith
    have hleftY : T * (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
        (y : ℝ) ^ (dirichletLTwistedSmoothedConductorLogFinalLeft q T) / ε ≤ R := by
      apply le_trans _ hleft
      gcongr
    have hhorizY : (dirichletLTwistedSmoothedConductorLogLM q T) ^ 11 *
        (y : ℝ) ^ (1 + d) / (ε * (1 + T ^ 2)) ≤ R := by
      apply le_trans _ hhoriz
      gcongr
    have htailY : (y : ℝ) ^ (1 + d) * (1 + d⁻¹ ^ 2) / (ε * T) ≤ R := by
      apply le_trans _ htail
      gcongr
    have hsmoothY : ε * (y : ℝ) * Real.log (y : ℝ) ≤ R := by
      apply le_trans _ hsmooth
      have hlogy : Real.log (y : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hypos hyN
      gcongr
    have hyε : 2 < (y : ℝ) * ε := by
      have hεdef : ε = (Real.log (N : ℝ) ^ (P + 3))⁻¹ := rfl
      rw [hεdef, ← div_eq_mul_inv]
      apply (lt_div_iff₀ (pow_pos hlogpos _)).2
      calc
        2 * Real.log (N : ℝ) ^ (P + 3) ≤
            2 * Real.log (N : ℝ) ^ (P + 4) := by
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by linarith [hlog4]) (by omega)) (by norm_num)
        _ ≤ 2 * Real.sqrt N := by gcongr
        _ < (y : ℝ) := hlarge
    have hbound := hexact χ (T := T) (d := d) (ε := ε) (X := (y : ℝ)) (R := R)
      hχ hT hd hd1 hε hε1 hy3 hyε hR hleftY hhorizY htailY hsmoothY
    have hfloor : ⌊(y : ℝ)⌋₊ = y := Nat.floor_natCast y
    rw [hfloor] at hbound
    calc
      ‖lambdaCharacterPrefix y q χ‖ ≤ K₀ * R := hbound
      _ ≤ K * R := mul_le_mul_of_nonneg_right hK₀K hR
      _ = K * (N : ℝ) / Real.log (N : ℝ) ^ D := by rw [show R = (N : ℝ) /
          Real.log (N : ℝ) ^ D by rfl, mul_div_assoc]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIActualDyadicClosure

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

theorem card_primitiveCharacter_le_totient (q : ℕ) :
    0 < q → Fintype.card (PrimitiveCharacter q) ≤ q.totient := by
  intro hq
  exact primitiveCharacter_card_le_totient_basic q hq

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVExactLowHighConnector

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

theorem lambdaCharacterPrefix_eq_integerInterval
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    lambdaCharacterPrefix y q χ =
      ∑ n ∈ Finset.Icc (1 : ℤ) (y : ℤ),
        vonMangoldtIntegerCoeff n * χ (n : ZMod q) := by
  have hrange : Finset.range (y + 1) = insert 0 (Finset.Icc 1 y) := by
    ext n
    simp
    omega
  have hnatInt :
      (∑ n ∈ Finset.Icc 1 y, lambdaNatCoeff n * χ (n : ZMod q)) =
        ∑ n ∈ Finset.Icc (1 : ℤ) (y : ℤ),
          vonMangoldtIntegerCoeff n * χ (n : ZMod q) := by
    refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      have h := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · intro a₁ ha₁ a₂ ha₂ h
      exact_mod_cast h
    · intro z hz
      have hz' := Finset.mem_Icc.mp hz
      have hz0 : 0 ≤ z := by omega
      refine ⟨z.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · simpa using Int.toNat_le_toNat hz'.1
      · rw [← Int.ofNat_le]
        simpa [Int.toNat_of_nonneg hz0] using hz'.2
      · exact Int.toNat_of_nonneg hz0
    · intro n hn
      simp [lambdaNatCoeff, vonMangoldtIntegerCoeff]
  unfold lambdaCharacterPrefix
  rw [hrange, Finset.sum_insert]
  · simpa [lambdaNatCoeff] using hnatInt
  · simp

theorem norm_lambdaCharacterPrefix_sq_le_characterPrefixMaxSquare
    (N y q : ℕ) (hy : y ≤ N) (χ : DirichletCharacter ℂ q) :
    ‖lambdaCharacterPrefix y q χ‖ ^ 2 ≤
      characterPrefixMaxSquare χ vonMangoldtIntegerCoeff 0 N := by
  rw [lambdaCharacterPrefix_eq_integerInterval]
  unfold characterPrefixMaxSquare
  apply Finset.le_max'
  refine Finset.mem_image.mpr ⟨y, ?_, ?_⟩
  · simpa [Finset.mem_range] using hy
  · unfold characterPrefixSquare
    norm_num

theorem lambdaCharacterPrefixMaxAmplitude_le_nonprincipalPrefixAmplitude
    (N q : ℕ) (χ : DirichletCharacter ℂ q) :
    lambdaCharacterPrefixMaxAmplitude N q χ ≤
      nonprincipalPrefixAmplitude vonMangoldtIntegerCoeff N q χ := by
  unfold lambdaCharacterPrefixMaxAmplitude
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  have hyN : y ≤ N := by simpa [Finset.mem_range] using hy

  exact Real.le_sqrt_of_sq_le
    (norm_lambdaCharacterPrefix_sq_le_characterPrefixMaxSquare N y q hyN χ)

theorem nonprincipalLambdaPhysical_le_directAllCharacterMean (N Q : ℕ) :
    nonprincipalLambdaPhysical N Q ≤
      directAllCharacterMean vonMangoldtIntegerCoeff N Q := by
  unfold nonprincipalLambdaPhysical directAllCharacterMean
  apply Finset.sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left
  · exact Finset.sum_le_sum fun χ hχ =>
      lambdaCharacterPrefixMaxAmplitude_le_nonprincipalPrefixAmplitude N q χ
  · positivity

theorem lambdaToLowHighConductorConnector
    (N Q C : ℕ) :
    nonprincipalLambdaPhysical N Q ≤
      2 * (lowConductorPhysical N Q C + highConductorPhysical N Q C) +
        2 * directConductorCorrectionMean vonMangoldtIntegerCoeff N Q := by
  calc
    nonprincipalLambdaPhysical N Q ≤
        directAllCharacterMean vonMangoldtIntegerCoeff N Q :=
      nonprincipalLambdaPhysical_le_directAllCharacterMean N Q
    _ ≤ 2 * (∑ d ∈ Finset.Icc 2 Q, directConductorWeight Q d *
          ∑ ψ : PrimitiveCharacter d,
            primitivePrefixAmplitude vonMangoldtIntegerCoeff N d ψ) +
        2 * directConductorCorrectionMean vonMangoldtIntegerCoeff N Q :=
      directAllCharacterMean_le_conductor vonMangoldtIntegerCoeff N Q
    _ = 2 * (lowConductorPhysical N Q C + highConductorPhysical N Q C) +
        2 * directConductorCorrectionMean vonMangoldtIntegerCoeff N Q := by
      rw [directConductorMean_low_high vonMangoldtIntegerCoeff N Q C]
      rfl

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DampedArctanRankOneSeparation

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

theorem log_div_int_mul_eq_sub_log_sub_log
    {y : ℝ} {m n : ℤ} (hy : 0 < y) (hm : 0 < m) (hn : 0 < n) :
    Real.log (y / ((m * n : ℤ) : ℝ)) =
      (Real.log y - Real.log (m : ℝ)) - Real.log (n : ℝ) := by
  rw [Real.log_div hy.ne' (by positivity : (((m * n : ℤ) : ℝ) ≠ 0))]
  rw [show (((m * n : ℤ) : ℝ) = (m : ℝ) * (n : ℝ)) by norm_num]
  rw [Real.log_mul (by positivity : (m : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0)]
  ring

def leftSinTwist (a : ℤ → ℂ) (y t : ℝ) (m : ℤ) : ℂ :=
  a m * (Real.sin (t * (Real.log y - Real.log (m : ℝ))) : ℂ)

def leftCosTwist (a : ℤ → ℂ) (y t : ℝ) (m : ℤ) : ℂ :=
  a m * (Real.cos (t * (Real.log y - Real.log (m : ℝ))) : ℂ)

def rightSinTwist (b : ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  b n * (Real.sin (t * Real.log (n : ℝ)) : ℂ)

def rightCosTwist (b : ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  b n * (Real.cos (t * Real.log (n : ℝ)) : ℂ)

def rectangularKernelCharacterSum
    (a b : ℤ → ℂ) (y t : ℝ) (Ma Mb : ℤ) (Na Nb q : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  ∑ m ∈ Finset.Icc (Ma + 1) (Ma + Na),
    ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb),
      a m * b n * χ.1 ((m * n : ℤ) : ZMod q) *
        (truncatedPerronIntegrand (Real.log (y / ((m * n : ℤ) : ℝ))) t : ℂ)

theorem sum_norm_sq_leftSinTwist_le
    (a : ℤ → ℂ) (y t L : ℝ) (s : Finset ℤ)
    (hL : 0 ≤ L) (hlog : ∀ m ∈ s, |Real.log y - Real.log (m : ℝ)| ≤ L) :
    ∑ m ∈ s, ‖leftSinTwist a y t m‖ ^ 2 ≤
      (min 1 (L * |t|)) ^ 2 * ∑ m ∈ s, ‖a m‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  simp only [leftSinTwist, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hs1 : |Real.sin (t * (Real.log y - Real.log (m : ℝ)))| ≤ 1 :=
    Real.abs_sin_le_one _
  have hsL : |Real.sin (t * (Real.log y - Real.log (m : ℝ)))| ≤ L * |t| := by
    calc
      |Real.sin (t * (Real.log y - Real.log (m : ℝ)))| ≤
          |t * (Real.log y - Real.log (m : ℝ))| := Real.abs_sin_le_abs
      _ = |t| * |Real.log y - Real.log (m : ℝ)| := abs_mul _ _
      _ ≤ |t| * L := mul_le_mul_of_nonneg_left (hlog m hm) (abs_nonneg t)
      _ = L * |t| := by ring
  have hs : |Real.sin (t * (Real.log y - Real.log (m : ℝ)))| ≤ min 1 (L * |t|) :=
    le_min hs1 hsL
  have hmin : 0 ≤ min 1 (L * |t|) :=
    le_min (by norm_num) (mul_nonneg hL (abs_nonneg t))
  have hs2 : |Real.sin (t * (Real.log y - Real.log (m : ℝ)))| ^ 2 ≤
      min 1 (L * |t|) ^ 2 := (sq_le_sq₀ (abs_nonneg _) hmin).2 hs
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hs2 (sq_nonneg ‖a m‖)

theorem sum_norm_sq_leftCosTwist_le
    (a : ℤ → ℂ) (y t : ℝ) (s : Finset ℤ) :
    ∑ m ∈ s, ‖leftCosTwist a y t m‖ ^ 2 ≤ ∑ m ∈ s, ‖a m‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro m hm
  simp only [leftCosTwist, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hc := Real.abs_cos_le_one (t * (Real.log y - Real.log (m : ℝ)))
  have hc2 : |Real.cos (t * (Real.log y - Real.log (m : ℝ)))| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (Real.cos (t * (Real.log y - Real.log (m : ℝ))))]
  simpa using mul_le_mul_of_nonneg_left hc2 (sq_nonneg ‖a m‖)

theorem sum_norm_sq_rightSinTwist_le
    (b : ℤ → ℂ) (t L : ℝ) (s : Finset ℤ)
    (hL : 0 ≤ L) (hlog : ∀ n ∈ s, |Real.log (n : ℝ)| ≤ L) :
    ∑ n ∈ s, ‖rightSinTwist b t n‖ ^ 2 ≤
      (min 1 (L * |t|)) ^ 2 * ∑ n ∈ s, ‖b n‖ ^ 2 := by

  simpa [leftSinTwist, rightSinTwist, mul_neg, Real.sin_neg] using
    sum_norm_sq_leftSinTwist_le b 1 t L s hL (by simpa using hlog)

theorem sum_norm_sq_rightCosTwist_le
    (b : ℤ → ℂ) (t : ℝ) (s : Finset ℤ) :
    ∑ n ∈ s, ‖rightCosTwist b t n‖ ^ 2 ≤ ∑ n ∈ s, ‖b n‖ ^ 2 := by

  simpa [leftCosTwist, rightCosTwist, mul_neg, Real.cos_neg] using
    sum_norm_sq_leftCosTwist_le b 1 t s

theorem abs_log_int_le_log
    {M : ℕ} (_hM : 1 ≤ M) {n : ℤ} (hn1 : 1 ≤ n) (hnM : n ≤ (M : ℤ)) :
    |Real.log (n : ℝ)| ≤ Real.log (M : ℝ) := by
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnMreal : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
  rw [abs_of_nonneg (Real.log_nonneg hnreal)]
  exact Real.log_le_log (by positivity) hnMreal

theorem abs_log_div_int_le_two_log
    {M : ℕ} (hM : 3 ≤ M) {y : ℝ} (hy0 : 1 / 2 ≤ y)
    (hyM : y ≤ (M : ℝ) + 1 / 2) {m : ℤ} (hm1 : 1 ≤ m) (hmM : m ≤ (M : ℤ)) :
    |Real.log y - Real.log (m : ℝ)| ≤ 2 * Real.log (M : ℝ) := by
  have hMr : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMrpos : 0 < (M : ℝ) := lt_of_lt_of_le (by norm_num) hMr

  have hmreal1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmrealM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
  have hmrealpos : 0 < (m : ℝ) := lt_of_lt_of_le (by norm_num) hmreal1
  have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hy0
  have hloRatio : 1 / (M : ℝ) ^ 2 ≤ y / (m : ℝ) := by
    apply (le_div_iff₀ hmrealpos).2
    have hmHalf : (m : ℝ) / (M : ℝ) ^ 2 ≤ 1 / 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hMrpos)).2
      nlinarith [hmrealM]
    calc
      (1 / (M : ℝ) ^ 2) * (m : ℝ) = (m : ℝ) / (M : ℝ) ^ 2 := by ring
      _ ≤ 1 / 2 := hmHalf
      _ ≤ y := hy0
  have hhiRatio : y / (m : ℝ) ≤ (M : ℝ) ^ 2 := by
    apply (div_le_iff₀ hmrealpos).2
    have hMsq : (M : ℝ) + 1 / 2 ≤ (M : ℝ) ^ 2 := by nlinarith
    have hySq : y ≤ (M : ℝ) ^ 2 := hyM.trans hMsq
    calc
      y ≤ (M : ℝ) ^ 2 := hySq
      _ = (M : ℝ) ^ 2 * 1 := by ring
      _ ≤ (M : ℝ) ^ 2 * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hmreal1 (sq_nonneg (M : ℝ))
  have hlogLo : -2 * Real.log (M : ℝ) ≤ Real.log (y / (m : ℝ)) := by
    have h := Real.log_le_log (by positivity : 0 < 1 / (M : ℝ) ^ 2) hloRatio
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub,
      Real.log_pow] at h
    simpa [two_mul] using h
  have hlogHi : Real.log (y / (m : ℝ)) ≤ 2 * Real.log (M : ℝ) := by
    have h := Real.log_le_log (by positivity : 0 < y / (m : ℝ)) hhiRatio
    rw [Real.log_pow] at h
    simpa [two_mul] using h
  rw [← Real.log_div hypos.ne' hmrealpos.ne']
  exact (abs_le).2 ⟨by simpa only [neg_mul] using hlogLo, hlogHi⟩

theorem sum_norm_sq_rightSinTwist_Icc_le
    (b : ℤ → ℂ) (t : ℝ) (Mb : ℤ) (Nb M : ℕ)
    (hM : 1 ≤ M)
    (hn1 : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), 1 ≤ n)
    (hnM : ∀ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), n ≤ (M : ℤ)) :
    ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖rightSinTwist b t n‖ ^ 2 ≤
      (min 1 (Real.log (M : ℝ) * |t|)) ^ 2 *
        ∑ n ∈ Finset.Icc (Mb + 1) (Mb + Nb), ‖b n‖ ^ 2 := by
  apply sum_norm_sq_rightSinTwist_le
  · exact Real.log_nonneg (by exact_mod_cast hM)
  · intro n hn
    exact abs_log_int_le_log hM (hn1 n hn) (hnM n hn)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVElementaryPayments

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

lemma reciprocalLogWeight_nonneg (n : ℕ) : 0 ≤ reciprocalLogWeight n := by
  unfold reciprocalLogWeight
  split_ifs
  · positivity
  · exact le_rfl

lemma reciprocalLogWeight_antitone_of_two_le
    {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    reciprocalLogWeight n ≤ reciprocalLogWeight m := by
  have hn : 2 ≤ n := hm.trans hmn
  simp only [reciprocalLogWeight, ite_eq_left hm, ite_eq_left hn]
  have hmlog : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hlog : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
    apply Real.strictMonoOn_log.monotoneOn
    · simp only [Set.mem_Ioi]
      exact_mod_cast (show 0 < m by omega)
    · simp only [Set.mem_Ioi]
      exact_mod_cast (show 0 < n by omega)
    · exact_mod_cast hmn
  simpa only [one_div] using one_div_le_one_div_of_le hmlog hlog

theorem discreteAbelAmplifier_eq_two_inv_log_two
    {y : ℕ} (hy : 2 ≤ y) :
    discreteAbelAmplifier y = 2 * (Real.log 2)⁻¹ := by
  induction y, hy using Nat.le_induction with
  | base =>
      have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      simp [discreteAbelAmplifier, reciprocalLogWeight, Finset.sum_range_succ,
        abs_of_pos hlog]
      have harg : Real.log ((1 : ℝ) + 1) = Real.log 2 := by norm_num
      rw [harg, abs_of_pos hlog]
      ring
  | succ y hy ih =>
      have hmono : reciprocalLogWeight (y + 1) ≤ reciprocalLogWeight y :=
        reciprocalLogWeight_antitone_of_two_le hy (Nat.le_succ y)
      have hy0 := reciprocalLogWeight_nonneg y
      have hys0 := reciprocalLogWeight_nonneg (y + 1)
      unfold discreteAbelAmplifier at ih ⊢
      have ih' := ih
      rw [abs_of_nonneg hy0] at ih'
      rw [Finset.sum_range_succ, abs_of_nonneg hys0,
        abs_of_nonneg (sub_nonneg.mpr hmono)]
      linarith [ih']

theorem discreteAbelAmplifierPrefixMax_le_two_inv_log_two (N : ℕ) :
    discreteAbelAmplifierPrefixMax N ≤ 2 * (Real.log 2)⁻¹ := by
  unfold discreteAbelAmplifierPrefixMax
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  by_cases h2 : 2 ≤ y
  · exact (discreteAbelAmplifier_eq_two_inv_log_two h2).le
  · have hlog : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
    interval_cases y <;>
      norm_num [discreteAbelAmplifier, reciprocalLogWeight, hlog]

private lemma wu136_nonprincipalCharacters_card_le_totient
    {q : ℕ} (hq : 0 < q) :
    ((nonprincipalCharacters q).card : ℝ) ≤ q.totient := by
  have hchars : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    have horth := charOrthSum hq (1 : ZMod q) 1
    have hc : ((Fintype.card (DirichletCharacter ℂ q) : ℕ) : ℂ) =
        (q.totient : ℂ) := by simpa using horth
    exact_mod_cast hc
  exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq
    (by simpa using hchars)

theorem principalBadPhysical_le_explicit (N Q : ℕ) :
    principalBadPhysical N Q ≤
      (Q : ℝ) * (Nat.log2 Q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N := by
  unfold principalBadPhysical
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q,
        (Nat.log2 Q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N := by
      apply Finset.sum_le_sum
      intro q hq
      have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
      have hφ : (1 : ℝ) ≤ q.totient := by
        exact_mod_cast Nat.totient_pos.mpr hq0
      have hinv : ((q.totient : ℝ)⁻¹) ≤ 1 := by
        have hi := (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) hφ)
          (by norm_num : (0 : ℝ) < 1)).2 hφ
        simpa using hi
      have hlogq : (Nat.log2 q : ℝ) ≤ Nat.log2 Q := by
        exact_mod_cast (by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
          exact Nat.log_mono_right (Finset.mem_Icc.mp hq).2)
      have hrest : 0 ≤ (Nat.log2 N + 1 : ℝ) * Real.log N := by positivity
      calc
        ((q.totient : ℝ)⁻¹) *
            ((Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N) ≤
            1 * ((Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N) := by
          gcongr
        _ ≤ (Nat.log2 Q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N := by
          nlinarith
    _ = ((Finset.Icc 1 Q).card : ℝ) *
        ((Nat.log2 Q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N) := by simp
    _ ≤ (Q : ℝ) *
        ((Nat.log2 Q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N) := by
      gcongr
      simp
    _ = _ := by ring

theorem primePowerPhysical_le_explicit (N Q : ℕ) :
    primePowerPhysical N Q ≤
      (Q : ℝ) * primePowerCorrectionExplicitBound N := by
  exact sum_lambdaPrimePowerCorrectionPrefixMaxError_le N Q

theorem vonMangoldt_conductorErrorAmplitude_le
    {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (N : ℕ) :
    conductorErrorAmplitude χ vonMangoldtIntegerCoeff N ≤
      2 * (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N := by
  have hs := vonMangoldt_conductorErrorPrefixMaxSquare_le hq χ N
  rw [← conductorErrorAmplitude_sq] at hs
  have hx := conductorErrorAmplitude_nonneg χ vonMangoldtIntegerCoeff N
  have hC : 0 ≤ 2 * (Nat.log2 q : ℝ) *
      (Nat.log2 N + 1 : ℝ) * Real.log N := by positivity
  nlinarith

theorem directConductorCorrectionMean_vonMangoldt_le (N Q : ℕ) :
    directConductorCorrectionMean vonMangoldtIntegerCoeff N Q ≤
      (Q : ℝ) *
        (2 * (Nat.log2 Q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N) := by
  unfold directConductorCorrectionMean
  let C : ℝ :=
    2 * (Nat.log2 Q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, C := by
      apply Finset.sum_le_sum
      intro q hq
      have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
      have hφ : (0 : ℝ) < q.totient := by
        exact_mod_cast Nat.totient_pos.mpr hq0
      have hchar := wu136_nonprincipalCharacters_card_le_totient hq0
      have hqlog : (Nat.log2 q : ℝ) ≤ Nat.log2 Q := by
        exact_mod_cast (by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
          exact Nat.log_mono_right (Finset.mem_Icc.mp hq).2)
      have hpoly :
          2 * (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log N ≤ C := by
        dsimp [C]
        gcongr
      calc
        ((q.totient : ℝ)⁻¹) *
            (∑ χ ∈ nonprincipalCharacters q,
              conductorErrorAmplitude χ vonMangoldtIntegerCoeff N) ≤
            ((q.totient : ℝ)⁻¹) *
              (∑ _χ ∈ nonprincipalCharacters q, C) := by
          gcongr with χ hχ
          exact (vonMangoldt_conductorErrorAmplitude_le hq0 χ N).trans hpoly
        _ = ((q.totient : ℝ)⁻¹) *
              (((nonprincipalCharacters q).card : ℝ) * C) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((q.totient : ℝ)⁻¹) * ((q.totient : ℝ) * C) := by
          gcongr
        _ = C := by field_simp
    _ = ((Finset.Icc 1 Q).card : ℝ) * C := by simp
    _ ≤ (Q : ℝ) * C := by
      gcongr
      simp
    _ = _ := by rfl

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedSmoothedQuadraticConditionalExactPrefix

open Set Function Filter Complex Real MeasureTheory

namespace AnalyticNumberTheory.LargeSieve

private theorem wu134_quadratic_integral_lower_middle_upper
    (f : ℝ → ℂ) {T : ℝ} (hf : Integrable f) (hT : 0 ≤ T) :
    (∫ t in Iic (-T), f t) + (∫ t in Ioc (-T) T, f t) +
        (∫ t in Ici T, f t) = ∫ t, f t := by
  exact AnalyticNumberTheory.LargeSieve.integral_lower_middle_upper f hf hT

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Richert.Richert1969BombieriWeightPayment

noncomputable section

open Finset

open scoped BigOperators

namespace MathlibNt.SieveTheory.Richert1969

def lemma3NineOmegaMass (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, (9 : ℝ) ^ d.primeFactors.card / (d : ℝ)

def threeOmegaErrorMass (S : Finset ℕ) (E : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S, (3 : ℝ) ^ d.primeFactors.card * E d

theorem lemma3NineOmegaMass_le_J9Mass
    (S : Finset ℕ) (Q : ℕ)
    (hS : S ⊆ Finset.range (Q + 1))
    (hSquarefree : ∀ d ∈ S, Squarefree d) :
    lemma3NineOmegaMass S ≤ LiuWeight.liuPanPrimePowerJ9Mass Q := by
  have hrewrite :
      lemma3NineOmegaMass S =
        ∑ d ∈ S,
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) ^ 2) *
            (9 : ℝ) ^ d.primeFactors.card / d := by
    unfold lemma3NineOmegaMass
    apply Finset.sum_congr rfl
    intro d hd
    rw [SwitchingPrinciple.moebius_sq_eq_one_of_squarefree
      (hSquarefree d hd)]
    ring
  rw [hrewrite]
  unfold LiuWeight.liuPanPrimePowerJ9Mass
  apply Finset.sum_le_sum_of_subset_of_nonneg hS
  intro d hdRange hdS
  positivity

theorem lemma3NineOmegaMass_le_polylog :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (S : Finset ℕ),
      S ⊆ Finset.range (Q + 1) →
      (∀ d ∈ S, Squarefree d) →
      lemma3NineOmegaMass S ≤
        C * (Real.log (Q + 2)) ^ (9 : ℝ) := by
  obtain ⟨C, hC, hJ9⟩ := LiuWeight.liuPanPrimePowerJ9Mass_le_polylog
  refine ⟨C, hC, ?_⟩
  intro Q S hS hSquarefree
  exact (lemma3NineOmegaMass_le_J9Mass S Q hS hSquarefree).trans (hJ9 Q)

theorem weightedError_sq_le_lemma3Mass_mul_ordinary
    (S : Finset ℕ) (w E : ℕ → ℝ) (X : ℝ)
    (hd : ∀ d ∈ S, 0 < d)
    (hE : ∀ d ∈ S, 0 ≤ E d)
    (henvelope : ∀ d ∈ S, (d : ℝ) * E d ≤ X) :
    (∑ d ∈ S, w d * E d) ^ 2 ≤
      (∑ d ∈ S, w d ^ 2 / (d : ℝ)) *
        (X * ∑ d ∈ S, E d) := by
  let a : ℕ → ℝ := fun d => w d / Real.sqrt d
  let b : ℕ → ℝ := fun d => Real.sqrt d * E d
  have hab :
      (∑ d ∈ S, w d * E d) = ∑ d ∈ S, a d * b d := by
    apply Finset.sum_congr rfl
    intro d hdS
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd d hdS
    have hsqrt : Real.sqrt (d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hdR
    dsimp [a, b]
    field_simp
  rw [hab]
  refine (Finset.sum_mul_sq_le_sq_mul_sq S a b).trans ?_
  have ha :
      (∑ d ∈ S, a d ^ 2) =
        ∑ d ∈ S, w d ^ 2 / (d : ℝ) := by
    apply Finset.sum_congr rfl
    intro d hdS
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd d hdS
    dsimp [a]
    rw [div_pow, Real.sq_sqrt hdR.le]
  have hb :
      (∑ d ∈ S, b d ^ 2) ≤ X * ∑ d ∈ S, E d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hdS
    have hdR : (0 : ℝ) ≤ d := by positivity
    have hEd := hE d hdS
    calc
      b d ^ 2 = (d : ℝ) * E d ^ 2 := by
        dsimp [b]
        rw [mul_pow, Real.sq_sqrt hdR]
      _ = ((d : ℝ) * E d) * E d := by ring
      _ ≤ X * E d := mul_le_mul_of_nonneg_right (henvelope d hdS) hEd
  rw [ha]
  exact mul_le_mul_of_nonneg_left hb
    (Finset.sum_nonneg fun d hdS => div_nonneg (sq_nonneg _) (by positivity))

end MathlibNt.SieveTheory.Richert1969

end

end

section

-- Source: MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanCofactorFinite

namespace AnalyticNumberTheory.LargeSieve.PanCofactor

open Finset

open scoped BigOperators

theorem sum_divisors_eq_hyperbola (G : ℕ → ℕ → ℝ) (D : ℕ) :
    (∑ q ∈ Icc 1 D, ∑ d ∈ q.divisors, G (q / d) d) =
      ∑ m ∈ Icc 1 D, ∑ d ∈ Icc 1 (D / m), G m d := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1 / x.2, x.2⟩)
    (fun x _ => ⟨x.1 * x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨q, d⟩ hx
    obtain ⟨hq, hd⟩ := mem_sigma.mp hx
    obtain ⟨hqpos, hqD⟩ := mem_Icc.mp hq
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdpos := Nat.pos_of_dvd_of_pos hdvd hqpos
    have hmpos := Nat.div_pos (Nat.le_of_dvd hqpos hdvd) hdpos
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmpos, (Nat.div_le_self q d).trans hqD⟩,
      mem_Icc.mpr ⟨hdpos, ?_⟩⟩
    exact (Nat.le_div_iff_mul_le hmpos).mpr (by
      rw [Nat.mul_div_cancel' hdvd]
      exact hqD)
  · rintro ⟨m, d⟩ hy
    obtain ⟨hm, hd⟩ := mem_sigma.mp hy
    obtain ⟨hmpos, _hmD⟩ := mem_Icc.mp hm
    obtain ⟨hdpos, hdD⟩ := mem_Icc.mp hd
    have hprodpos := Nat.mul_pos hmpos hdpos
    have hprodD : m * d ≤ D := by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hmpos).mp hdD
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hprodpos, hprodD⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left d m, Nat.ne_of_gt hprodpos⟩⟩
  · rintro ⟨q, d⟩ hx
    have hdvd := (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1
    simp only [Nat.div_mul_cancel hdvd]
  · rintro ⟨m, d⟩ hy
    have hdpos := (mem_Icc.mp (mem_sigma.mp hy).2).1
    simp [Nat.ne_of_gt hdpos]
  · intro x _hx
    rfl

theorem weighted_sum_divisors_eq_hyperbola (F : ℕ → ℕ → ℝ) (D : ℕ) :
    (∑ q ∈ Icc 1 D, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors, F (q / d) d) =
      ∑ m ∈ Icc 1 D, ∑ d ∈ Icc 1 (D / m),
        ((m * d).totient : ℝ)⁻¹ * F m d := by
  calc
    _ = ∑ q ∈ Icc 1 D, ∑ d ∈ q.divisors,
        (((q / d) * d).totient : ℝ)⁻¹ * F (q / d) d := by
      apply sum_congr rfl
      intro q _hq
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      rw [Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]
    _ = _ := sum_divisors_eq_hyperbola (fun m d => ((m * d).totient : ℝ)⁻¹ * F m d) D

theorem weighted_sum_divisors_le_rectangle
    (F : ℕ → ℕ → ℝ) (hF : ∀ m d, 0 ≤ F m d) (D : ℕ) :
    (∑ q ∈ Icc 1 D, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors, F (q / d) d) ≤
      ∑ m ∈ Icc 1 D, (m.totient : ℝ)⁻¹ *
        ∑ d ∈ Icc 1 D, (d.totient : ℝ)⁻¹ * F m d := by
  rw [weighted_sum_divisors_eq_hyperbola]
  apply sum_le_sum
  intro m hm
  calc
    _ ≤ ∑ d ∈ Icc 1 (D / m),
        (m.totient : ℝ)⁻¹ * ((d.totient : ℝ)⁻¹ * F m d) := by
      apply sum_le_sum
      intro d hd
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right
        (multiple_inv_totient_le_product m d (mem_Icc.mp hm).1
          (mem_Icc.mp hd).1) (hF m d)
    _ ≤ ∑ d ∈ Icc 1 D,
        (m.totient : ℝ)⁻¹ * ((d.totient : ℝ)⁻¹ * F m d) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact Icc_subset_Icc_right (Nat.div_le_self D m)
      · intro d _hd _hnot
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hF m d))
    _ = _ := (mul_sum _ _ _).symm

end AnalyticNumberTheory.LargeSieve.PanCofactor

end
