import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Resonance

open Finset Filter

namespace BilateralAnchor

noncomputable def qModel (d n : ℕ) : ℝ :=
  if n.Coprime d then (d : ℝ) / d.totient else 0

/-- Progression estimates for the reduced classes imply a Fourier estimate
near any rational of denominator d. In non-reduced classes only prime
divisors of d can contribute. -/
theorem q_near (a b d L : ℕ) [NeZero L] (hd : 0 < d) (r : ZMod L) (B : ℝ)
    (hB : 0 ≤ B) (hap : ∀ x ∈ Icc a b, ∀ y < d, y.Coprime d →
      |(∑ n ∈ Icc a x with n % d = y, w n) - ((Icc a x).card : ℝ) / d.totient| ≤ B) :
    ‖arcSum r (fun n => w n - qModel d n) a b‖ ≤
      ((d : ℝ) + ((Icc a b).card : ℝ) * ‖1 - ZMod.stdAddChar ((d : ZMod L) * r)‖) *
        (B + (d : ℝ)^2 + (d : ℝ)) := by
  by_cases hab : a ≤ b
  · rw [Nat.card_Icc]
    refine near_interval a b d L hd hab r (fun n => w n - qModel d n)
      (B + (d : ℝ)^2 + (d : ℝ)) (by positivity) ?_
    intro x hx y hy'
    have hy := mem_range.mp hy'
    let E := (Icc a x).filter (fun n => n % d = y)
    let m : ℝ := (Icc a x).card
    have hcop (n : ℕ) (hn : n ∈ E) : n.Coprime d ↔ y.Coprime d := by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
        (mem_filter.mp hn).2, Nat.coprime_iff_gcd_eq_one]
    rw [sum_sub_distrib]
    by_cases hc : y.Coprime d
    · have hd' : (d : ℝ) ≠ 0 := by positivity
      have hφ : (1 : ℝ) ≤ d.totient := by
        exact_mod_cast (show 1 ≤ d.totient from Nat.totient_pos.mpr hd)
      have hcnt : |(E.card : ℝ) - m / d| ≤ 1 := by
        have hE : E = (Icc a x).filter (fun n => n ≡ y [MOD d]) := by
          ext n
          simp only [E, mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hy]
        rw [hE]
        exact arc_residue a x d y hd
      have hmodel : (∑ n ∈ E, qModel d n) =
          m / d.totient + ((E.card : ℝ) - m / d) * (d / (d.totient : ℝ)) := by
        have hconst : (∑ n ∈ E, qModel d n) = ∑ _n ∈ E, (d : ℝ) / d.totient :=
          sum_congr rfl fun n hn => ite_eq_left ((hcop n hn).mpr hc)
        rw [hconst, sum_const, nsmul_eq_mul, ← mul_div_assoc ((E.card : ℝ) - m / d),
          sub_mul, div_mul_cancel₀ m hd']
        ring
      rw [hmodel, ← sub_sub]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (hap x hx y hy hc).trans (le_add_of_nonneg_right (sq_nonneg _))
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / d.totient)]
        exact (mul_le_of_le_one_left (by positivity) hcnt).trans
          (div_le_self (by positivity) hφ)
    · have hz : (∑ n ∈ E, qModel d n) = 0 :=
        sum_eq_zero fun n hn => ite_eq_right (mt (hcop n hn).mp hc)
      rw [hz, sub_zero, abs_of_nonneg (sum_nonneg fun n _ => w_nonneg n)]
      calc
        _ ≤ ∑ n ∈ E, if n ∈ Icc 1 d then (d : ℝ) else 0 := by
          refine sum_le_sum fun n hn => ?_
          unfold w
          split
          next hp =>
            have hv : n ∣ d := by
              by_contra h
              exact hc ((hcop n hn).mp (hp.coprime_iff_not_dvd.mpr h))
            have hle := Nat.le_of_dvd hd hv
            rw [ite_eq_left (mem_Icc.mpr ⟨hp.one_le, hle⟩)]
            exact (Real.log_le_self (Nat.cast_nonneg n)).trans (Nat.cast_le.mpr hle)
          next => split <;> simp
        _ ≤ (d : ℝ)^2 := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, sq]
          have hcard : (E.filter (fun n => n ∈ Icc 1 d)).card ≤ d := by
            have hs : E.filter (fun n => n ∈ Icc 1 d) ⊆ Icc 1 d :=
              fun n hn => (mem_filter.mp hn).2
            simpa [Nat.card_Icc] using card_le_card hs
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ ≤ _ := (le_add_of_nonneg_left hB).trans (le_add_of_nonneg_right (by positivity))
  · simp only [arcSum, Icc_eq_empty_of_lt (lt_of_not_ge hab), sum_empty, norm_zero,
      card_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

private theorem q_coprime_expand (d n : ℕ) (hd : 0 < d) (A : ℝ) :
    (if n.Coprime d then A else 0) = A * ∑ U ∈ d.primeFactors.powerset,
      (-1 : ℝ)^U.card * (if (∏ p ∈ U, p) ∣ n then 1 else 0) := by
  let f := fun p : ℕ => if p ∣ n then (-1 : ℝ) else 0
  have he : (if n.Coprime d then A else 0) =
      A * ∏ p ∈ d.primeFactors, (1 + f p) := by
    split
    next hc =>
      have hp : ∏ p ∈ d.primeFactors, (1 + f p) = 1 := by
        refine prod_eq_one fun p hp => ?_
        obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        have hpn : ¬p ∣ n := fun h =>
          (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpr, h, hpd⟩) hc
        simp [f, hpn]
      rw [hp, mul_one]
    next hc =>
      obtain ⟨p, hpr, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      rw [prod_eq_zero (hpr.mem_primeFactors hpd hd.ne') (by simp [f, hpn]), mul_zero]
  rw [he, prod_one_add]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  by_cases hu : (∏ p ∈ U, p) ∣ n
  · rw [ite_eq_left hu, mul_one]
    have hf (p : ℕ) (hp : p ∈ U) : f p = -1 :=
      ite_eq_left (dvd_trans (dvd_prod_of_mem (fun p => p) hp) hu)
    rw [prod_congr rfl hf, prod_const]
  · have hb : ¬ ∀ p ∈ U, p ∣ n := fun hv => hu <|
      prod_primes_dvd n (fun p hp => (Nat.prime_of_mem_primeFactors
        (mem_powerset.mp hU hp)).prime) hv
    push Not at hb
    obtain ⟨p, hp, hn⟩ := hb
    rw [ite_eq_right hu, mul_zero, prod_eq_zero hp (by simp [f, hn])]

private theorem q_divisor_estimate (a b m L : ℕ) [NeZero L] (hm : 0 < m) (r : ZMod L) :
    ‖∑ n ∈ (Icc a b).filter (fun n => m ∣ n), ZMod.stdAddChar ((n : ZMod L) * r)‖ ≤
      1 + ((Icc a b).card : ℝ) / m := by
  refine (norm_sum_le _ _).trans ?_
  have hmod := (abs_le.mp (arc_residue a b m 0 hm)).2
  simp only [Nat.modEq_zero_iff_dvd] at hmod
  have hχ (z : ZMod L) : ‖ZMod.stdAddChar z‖ = 1 := Circle.norm_coe _
  simp only [hχ, sum_const, nsmul_eq_mul, mul_one]
  exact sub_le_iff_le_add.mp hmod

theorem q_far (d M k a b L : ℕ) [NeZero L] (hd : 0 < d) (r : ZMod L)
    (δ : ℝ) (hδ : 0 < δ) (hr : Far M k r δ) :
    ‖arcSum r (fun n => if n.Coprime d then (d : ℝ) / d.totient else 0) a b‖ ≤
      (d : ℝ) / d.totient * ((d.primeFactors.powerset.card : ℝ) * (2 / δ + 1) +
        ((Icc a b).card : ℝ) * (∑ U ∈ d.primeFactors.powerset,
          if U ⊆ primesTo M ∧ U.card ≤ k then (0 : ℝ) else 1 / (∏ p ∈ U, (p : ℝ)))) := by
  let A := (d : ℝ) / d.totient
  let D := fun U : Finset ℕ => ∏ p ∈ U, p
  let χ := fun n : ℕ => ZMod.stdAddChar ((n : ZMod L) * r)
  have hA : 0 ≤ A := by unfold A; positivity
  have hexp :
      arcSum r (fun n => if n.Coprime d then A else 0) a b =
        ∑ U ∈ d.primeFactors.powerset, (A : ℂ) * (-1 : ℂ) ^ U.card *
          ∑ n ∈ (Icc a b).filter (fun n => D U ∣ n), χ n := by
    simp only [arcSum, q_coprime_expand d _ hd A, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, mul_sum, sum_mul, D, χ]
    rw [sum_comm]
    refine sum_congr rfl fun U _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split <;> simp [mul_assoc]
  rw [hexp, ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun U hU => ?_)
  have hp : 0 < D U :=
    prod_pos fun p h => (Nat.prime_of_mem_primeFactors (mem_powerset.mp hU h)).pos
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA,
    norm_pow, norm_neg, norm_one, one_pow, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ hA
  split
  next h =>
    rw [mul_zero, add_zero]
    exact (far_divisor r δ hδ (D U) hp (hr U (mem_powerset.mpr h.1) h.2) a b).trans
      (le_add_of_nonneg_right zero_le_one)
  next _ =>
    rw [← Nat.cast_prod, ← mul_div_assoc, mul_one]
    exact (q_divisor_estimate a b (D U) L hp r).trans
      (add_le_add_left (le_add_of_nonneg_left (by positivity)) _)

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

theorem q_card (d : ℕ) (hd : 0 < d) : (d.primeFactors.powerset.card : ℝ) ≤ d := by
  apply Nat.cast_le.mpr
  rw [card_powerset, ← prod_const]
  exact (prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)).trans
    (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))

private theorem q_sub {d N : ℕ} (hdn : d ≤ N) : d.primeFactors ⊆ primesTo N := by
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.two_le, (Nat.le_of_mem_primeFactors hp).trans hdn⟩, h⟩

theorem q_scale (N d : ℕ) (hn : 3 ≤ N) (hd : 0 < d) (hdn : d ≤ N) :
    (d : ℝ) / d.totient ≤ scaleM N := by
  by_cases hd1 : d = 1
  · simpa [hd1] using (scaleM_bound N hn).1
  have ht := Nat.totient_pos.mpr hd
  have h1 (p : ℕ) (hp : p ∈ primesTo N) : 1 ≤ (p : ℝ) / (p - 1 : ℝ) := by
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    exact (one_le_div (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)
  have hprod : 0 < ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    refine prod_pos fun p hp => ?_
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  calc
    _ = ∏ p ∈ d.primeFactors, (p : ℝ) / (p - 1 : ℝ) := by
      rw [prod_div_distrib, div_eq_div_iff (by positivity) hprod.ne', mul_comm _ (d.totient : ℝ)]
      have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors d)
      simp only [Nat.cast_mul, Nat.cast_prod] at he
      rw [he]
      congr 1
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ (q_sub hdn)
      (fun p hp => zero_le_one.trans (h1 p (q_sub hdn hp))) (fun p hp _ => h1 p hp)

private theorem q_log_card {d N : ℕ} (hd : 0 < d) (hdn : d ≤ N) :
    (d.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
  have h := (q_card d hd).trans (Nat.cast_le.mpr hdn)
  rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat] at h
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [hh, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) d.primeFactors.card)]

private noncomputable def qPrice (U : Finset ℕ) : ℝ := ∏ p ∈ U, 2 / (p : ℝ)

private theorem qPrice_nonneg (U : Finset ℕ) : 0 ≤ qPrice U :=
  prod_nonneg fun _ _ => by positivity

private theorem qPrice_sum {N : ℕ} {P : Finset ℕ} (hP : P ⊆ primesTo N) :
    ∑ U ∈ P.powerset, qPrice U ≤ (scaleM N)^2 := by
  have h : (∏ p ∈ primesTo N, (1 + 2 / (p : ℝ))) ≤ (scaleM N)^2 := by
    rw [scaleM, ← prod_pow]
    refine prod_le_prod₀ (fun p hp => by positivity) ?_
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have h0 : (0 : ℝ) < p := by linarith
    have h1 : 0 < (p : ℝ) - 1 := by linarith
    field_simp
    ring_nf
    linarith
  rw [prod_one_add] at h
  refine le_trans ?_ h
  exact sum_le_sum_of_subset_of_nonneg
    (fun U hU => mem_powerset.mpr ((mem_powerset.mp hU).trans hP))
    (fun U _ _ => qPrice_nonneg U)

private theorem q_erase_sum {N M p : ℕ} {P : Finset ℕ}
    (hP : P ⊆ primesTo N) (hp : p ∈ P) :
    (∑ U ∈ P.powerset, if p ∈ U then qPrice (U.erase p) / M else 0) ≤
      (scaleM N)^2 / M := by
  have h := sum_powerset_insert (notMem_erase p P)
    (fun U => if p ∈ U then qPrice (U.erase p) / M else 0)
  rw [insert_erase hp] at h
  rw [h, ← sum_add_distrib]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (qPrice_sum ((erase_subset p P).trans hP)) (Nat.cast_nonneg M))
  rw [sum_div]
  refine sum_le_sum fun U hu => ?_
  have hn : p ∉ U := fun h' => notMem_erase p P (mem_powerset.mp hu h')
  simp [hn]

private theorem q_one_le (U : Finset ℕ) :
    1 / (∏ p ∈ U, (p : ℝ)) ≤ qPrice U := by
  rw [qPrice, prod_div_distrib, prod_const]
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)

private theorem q_point (d M k : ℕ) (hM : 3 ≤ M) (U : Finset ℕ)
    (hu : U ∈ d.primeFactors.powerset) :
    (if U ⊆ primesTo M ∧ U.card ≤ k then (0 : ℝ) else 1 / (∏ p ∈ U, (p : ℝ))) ≤
    qPrice U / 2^k + ∑ p ∈ d.primeFactors, if p ∈ U then qPrice (U.erase p) / M else 0 := by
  have h0 : 0 ≤ qPrice U / 2^k := div_nonneg (qPrice_nonneg U) (by positivity)
  have h1 (p : ℕ) (_ : p ∈ d.primeFactors) :
      0 ≤ (if p ∈ U then qPrice (U.erase p) / M else 0) := by
    split
    · exact div_nonneg (qPrice_nonneg _) (by positivity)
    · exact le_rfl
  split
  · exact add_nonneg h0 (sum_nonneg h1)
  next hbad =>
    by_cases hk : U.card ≤ k
    · have hn : ¬ U ⊆ primesTo M := fun h => hbad ⟨h, hk⟩
      obtain ⟨p, hp, hp'⟩ := Finset.not_subset.mp hn
      have hpd := mem_powerset.mp hu hp
      have hpr := Nat.prime_of_mem_primeFactors hpd
      have hpM : M ≤ p := le_of_not_ge
        (fun hh => hp' (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hh⟩, hpr⟩))
      refine le_add_of_nonneg_of_le h0 (le_trans ?_ (single_le_sum h1 hpd))
      rw [ite_eq_left hp]
      calc
        _ = (1 / (∏ q ∈ U.erase p, (q : ℝ))) / p := by
          rw [← mul_prod_erase U (fun q => (q : ℝ)) hp]
          ring
        _ ≤ qPrice (U.erase p) / M := by
          have hm0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
          exact (div_le_div_of_nonneg_right (q_one_le _) (Nat.cast_nonneg p)).trans
            (div_le_div_of_nonneg_left (qPrice_nonneg _) hm0 (Nat.cast_le.mpr hpM))
    · refine le_add_of_le_of_nonneg ?_ (sum_nonneg h1)
      rw [qPrice, prod_div_distrib, prod_const, le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hk)) (by positivity)

theorem q_tail (N d M k : ℕ) (hn : 3 ≤ N) (hd : 0 < d) (hdn : d ≤ N) (hM : 3 ≤ M) :
    (∑ U ∈ d.primeFactors.powerset,
      if U ⊆ primesTo M ∧ U.card ≤ k then (0 : ℝ) else 1 / (∏ p ∈ U, (p : ℝ))) ≤
    (scaleM N)^2 * (1 / 2^k + 2 * Real.log N / M) := by
  have hs := q_sub hdn
  have hs0 := zero_le_one.trans (scaleM_bound N hn).1
  refine (sum_le_sum (q_point d M k hM)).trans ?_
  rw [sum_add_distrib, ← sum_div, sum_comm]
  refine (add_le_add (div_le_div_of_nonneg_right (qPrice_sum hs) (by positivity : (0 : ℝ) ≤ 2^k))
    (sum_le_sum fun p hp => q_erase_sum (M := M) hs hp)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (q_log_card hd hdn)
    (div_nonneg (pow_nonneg hs0 2) (Nat.cast_nonneg M)))).trans ?_
  exact le_of_eq (by ring)

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

noncomputable def polyDen (N : ℕ) := ⌊(arcScale N)^4⌋₊

theorem poly_exp_pow (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (Real.log N)^k ≤ (expCut N : ℝ) := by
  have ht := ((mild_log.pow k).add (Mild.const zero_lt_one)).exp_saving
    (Mild.const zero_lt_one) (c := 1) zero_lt_one
  filter_upwards [ht, eventually_height] with N h hN
  let U := 2 * H N + 1
  have h₁ : (Real.log N)^k + 1 ≤ Real.exp ((Real.log (H N : ℝ))^(1/10:ℝ)) := by
    rw [neg_mul, one_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _), one_mul] at h
    exact h
  have h₂ : Real.log (H N : ℝ) ≤ Real.log (U : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hN.2.2) (Nat.cast_le.mpr (by unfold U; omega))
  have h₃ := h₁.trans (Real.exp_le_exp.mpr
    (Real.rpow_le_rpow (Real.log_natCast_nonneg _) h₂ (by norm_num : (0 : ℝ) ≤ 1/10)))
  have h₄ : Real.exp ((Real.log (U : ℝ))^(1/10:ℝ)) < (expCut N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith only [h₃,h₄]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem poly_pay {X T h D S R P : ℝ}
    (hx : 10000 ≤ X) (ht : X^207 ≤ T) (hh : T^99 ≤ h)
    (hd : 0 ≤ D) (hd' : D ≤ T^4) (hs : 0 ≤ S) (hs' : S ≤ X^3)
    (hr : X^220 ≤ R) (hp : R ≤ P) :
    (D + 65 * h * (T^8/h)) * (D^2 + D) +
      S * (D * (2/(T^8/h) + 1) + 65 * h * (S^2 * (1/P + 2*X/R))) ≤
      h / (4 * X^207) / 2 := by
  have hx' : 1 ≤ X := by linarith only [hx]
  have hx0 : 0 < X := zero_lt_one.trans_le hx'
  have hxt : X ≤ T := (le_self_pow₀ hx' (by decide : 207 ≠ 0)).trans ht
  have ht' : 1 ≤ T := hx'.trans hxt
  have ht0 := zero_lt_one.trans_le ht'
  have hh0 := (pow_pos ht0 99).trans_le hh
  have hr0 := (pow_pos hx0 220).trans_le hr
  have hp0 := hr0.trans_le hp
  have hsT : S ≤ T := hs'.trans ((pow_le_pow_right₀ hx' (by decide : 3 ≤ 207)).trans ht)
  have h48 : T^4 ≤ T^8 := pow_le_pow_right₀ ht' (by decide)
  have h8 : T^8 ≤ h := (pow_le_pow_right₀ ht' (by decide : 8 ≤ 99)).trans hh
  have hD : D^2 + D ≤ 2*T^8 := by
    have h₂ := pow_le_pow_left₀ hd hd' 2
    rw [← pow_mul] at h₂
    change D^2 ≤ T^8 at h₂
    linarith only [h₂, hd', h48]
  have hA : D + 65 * h * (T^8/h) ≤ 66 * T^8 := by
    rw [mul_assoc, mul_div_cancel₀ _ hh0.ne']
    linarith only [hd',h48]
  have hA' : T^16 ≤ h/T^3 := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact (pow_le_pow_right₀ ht' (by decide : 16+3 ≤ 99)).trans hh
  have h₁ : (D + 65 * h * (T^8/h)) * (D^2 + D) ≤ 132 * (h/T^3) := by
    refine (mul_le_mul hA hD (by positivity) (by positivity)).trans ?_
    exact (show 66 * T^8 * (2*T^8) = 132 * T^16 by ring).le.trans
      (mul_le_mul_of_nonneg_left hA' (by norm_num))
  have h₂ : S * (D * (2/(T^8/h) + 1)) ≤ 3 * (h/T^3) := by
    have hq : 2/(T^8/h) + 1 ≤ 3*h/T^8 := by
      rw [div_div_eq_mul_div]
      field_simp
      linarith only [h8]
    refine (mul_le_mul hsT (mul_le_mul hd' hq (by positivity) (by positivity))
      (by positivity) ht0.le).trans_eq ?_
    field_simp
  have h₃ : S * (65*h*(S^2 * (1/P + 2*X/R))) ≤ h / (16 * X^207) := by
    have hq : 1/P + 2*X/R ≤ 3*X/R := by
      have hle : 1/P ≤ X/R := by gcongr
      refine (add_le_add hle (le_refl (2*X/R))).trans_eq ?_
      ring
    have hr' : 3120 * X^217 ≤ R := by
      refine le_trans ?_ hr
      have ha : 3120 ≤ X^3 := le_trans (by linarith only [hx] : (3120 : ℝ) ≤ X)
        (le_self_pow₀ hx' (by decide))
      exact (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ X^217)).trans_eq
        (by ring)
    calc
      _ ≤ X^3 * (65*h*((X^3)^2 * (3*X/R))) := by gcongr
      _ ≤ h / (16 * X^207) := by
        field_simp
        linarith only [hr']
  have h₄ : 135 * (h/T^3) ≤ h / (16 * X^207) := by
    have hsq : 2160 ≤ T^2 := (show 2160 ≤ T by linarith only [hx,hxt]).trans
      (le_self_pow₀ ht' (by decide))
    have hb := mul_le_mul hsq ht (by positivity) (sq_nonneg _)
    field_simp
    linarith only [hb]
  rw [show h / (4 * X^207) / 2 = 2 * (h / (16 * X^207)) by field_simp; norm_num]
  linarith only [h₁,h₂,h₃,h₄]

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

noncomputable def polyCost (N L t : ℕ) : ℝ :=
  ((polyDen N : ℝ) + 65 * H N * arcRadius N) *
    apCost N L (polyDen N) (arcWidth N) t

theorem polyCost_nonneg (N L t : ℕ) : 0 ≤ polyCost N L t := by
  have ht : 0 ≤ arcScale N := by unfold arcScale; positivity
  exact mul_nonneg (by unfold arcRadius; positivity) (apCost_nonneg ..)

theorem polyDen_le : ∀ᶠ N : ℕ in atTop, polyDen N ≤ N := by
  filter_upwards [scale_bounds, eventually_height] with N hs hh
  obtain ⟨_,_,_,_,_,hv,hv',_,_,_,hT,_⟩ := hs
  have ha : (polyDen N : ℝ) ≤ H N := by
    refine (Nat.floor_le (by positivity : 0 ≤ (arcScale N)^4)).trans ?_
    exact (pow_le_pow_right₀ (hv.trans hv') (by decide : 4 ≤ 99)).trans hT
  have h' := Nat.cast_le.mp ha
  have := hh.1
  omega

theorem poly_packet {C : ℝ} (hc : 0 < C) (hms : WindowMS C) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, L ≤ 50 * H N →
      (Real.log N)^208 * (∑ t ∈ range (N / H N + 1), polyCost N L t) ≤ (N:ℝ)/16 := by
  filter_upwards [scale_bounds, eventually_height, polyDen_le,
    scale_tendsto.eventually_ge_atTop 1000, scale_tendsto.eventually_ge_atTop (130 * Real.sqrt C),
    log_power_le_arcBudget 208] with N hb hn hD ht hC hp
  intro L hL
  let T := arcScale N
  let D := polyDen N
  obtain ⟨_, hj, hj', hx, hx', _, hv', _, _, _, hh, hs', hjt, hqn⟩ := hb
  have hhm : (H N : ℝ) ≤ N := by exact_mod_cast (show H N ≤ N by have := hn.1; omega)
  have hd : (D : ℝ) ≤ T^4 := Nat.floor_le (by positivity)
  have hpay := pay_packet ht hhm hh (Nat.cast_nonneg D) hd (by positivity)
    hqn hx hx' (Nat.cast_pos.mpr hj) hjt hs' hC (one_le_pow₀ hx (n := 208)) (hp.trans hv')
  have hacc := sum_apCost N L D (arcWidth N) hL hn.2.2 hn.2.1 hD hj hj' C hc hms
  unfold polyCost
  rw [← mul_sum, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hacc (by unfold arcRadius; positivity)).trans hpay

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

def polyFar (N : ℕ) {L : ℕ} [NeZero L] (r : ZMod L) : Prop :=
  ∀ d ∈ Icc 1 (polyDen N), arcRadius N ≤ ‖1 - ZMod.stdAddChar ((d : ZMod L) * r)‖

theorem poly_neg (N : ℕ) {L : ℕ} [NeZero L] (r : ZMod L) :
    polyFar N (-r) ↔ polyFar N r := by
  have h (z : ℂ) : ‖1 - (starRingEnd ℂ) z‖ = ‖1 - z‖ := by
    simpa only [map_sub, map_one] using Complex.norm_conj (1 - z)
  simp only [polyFar, mul_neg, AddChar.map_neg_eq_conj, h]

set_option maxRecDepth 16384 in
theorem poly_errors : ∀ᶠ N : ℕ in atTop,
    let D := (polyDen N : ℝ)
    let h := (H N : ℝ)
    let S := scaleM N
    let δ := arcRadius N
    (D + 65*h*δ) * (D^2 + D) +
      S * (D*(2/δ + 1) + 65*h*(S^2*(1/2^(mixDepth N) + 2*Real.log N/expCut N))) ≤
        peakSize N / 2 := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [scale_bounds, log_power_le_arcBudget 207, poly_exp_pow 220,
    mix_sizes, eventually_ge_atTop 3, ht.eventually_ge_atTop 10000]
    with N hs hx he hm hn hx'
  obtain ⟨_,_,_,_,_,_,hv,_,_,_,hh,_⟩ := hs
  have h1 : 1 ≤ Real.log N := by linarith only [hx']
  have h2 : scaleM N ≤ (Real.log N)^3 := by
    refine (scaleM_log N hn).trans ?_
    calc
      _ ≤ 16 * (2 * Real.log N)^2 := by gcongr; linarith
      _ = 64 * (Real.log N)^2 := by ring
      _ ≤ Real.log N * (Real.log N)^2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hx']) (sq_nonneg _)
      _ = _ := by ring
  have h3 : (expCut N : ℝ) ≤ (2:ℝ)^(mixDepth N) := by
    refine le_trans ?_ hm.2.1
    have hy := hm.1
    have hr : 1 ≤ (expCut N : ℝ) := by exact_mod_cast (show 1 ≤ expCut N by omega)
    exact (le_self_pow₀ hr (by decide : 8 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact poly_pay hx' (hx.trans hv) hh (Nat.cast_nonneg (polyDen N))
    (Nat.floor_le (by positivity)) (zero_le_one.trans (scaleM_bound N hn).1) h2 he h3

set_option maxHeartbeats 1100000 in
theorem poly_local : ∀ᶠ N : ℕ in atTop,
    ∀ (L : ℕ) [NeZero L], L ≤ 50 * H N → ∀ t : ℕ, ∀ r : ZMod L,
      Far (expCut N) (mixDepth N) r (arcRadius N) → ¬ polyFar N r →
      ∀ a b : ℕ, Icc a b ⊆ windows N L t →
      ‖arcSum r w a b‖ ≤ polyCost N L t + peakSize N / 2 := by
  filter_upwards [eventually_height, scale_bounds, polyDen_le, expCut_three,
    scale_tendsto.eventually_gt_atTop 0, poly_errors] with N hN hs hD hM ht he
  intro L _ hu t r hf hr a b hsub
  unfold polyFar at hr
  push Not at hr
  obtain ⟨d,hd,hnear⟩ := hr
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  have hn : 3 ≤ N := by have := hN.1; omega
  let X := Real.log N
  let M := expCut N
  let k := mixDepth N
  let δ := arcRadius N
  let S := scaleM N
  let D := polyDen N
  let A := apCost N L D (arcWidth N) t
  let h := (H N : ℝ)
  have hδ : 0 < δ := div_pos (pow_pos ht _) (Nat.cast_pos.mpr hN.2.2)
  have hS : 0 ≤ S := zero_le_one.trans (scaleM_bound _ hn).1
  have hA : 0 ≤ A := apCost_nonneg ..
  have h₁ : (d : ℝ) ≤ D := Nat.cast_le.mpr hd₂
  have h₂ : ((Icc a b).card : ℝ) ≤ 65 * h := by
    unfold h
    exact_mod_cast (card_le_card hsub).trans (windows_card N L t hN.2.2 hu)
  have h₃ := (q_card d hd₁).trans h₁
  have h₄ := q_scale N d hn hd₁ (hd₂.trans hD)
  have h₅ := q_tail N d M k hn hd₁ (hd₂.trans hD) hM
  have hap (x : ℕ) (hx : x ∈ Icc a b) (y : ℕ) (hy : y < d) (hc : y.Coprime d) :
      |(∑ n ∈ Icc a x with n % d = y, w n) - ((Icc a x).card : ℝ) / d.totient| ≤ A :=
    apCost_spec N L D (arcWidth N) t d y a x hN.2.1 hs.2.1 hd hy hc
      ((Icc_subset_Icc_right (mem_Icc.mp hx).2).trans hsub)
  have hmain : ‖arcSum r (fun n => w n - qModel d n) a b‖ ≤
      ((D:ℝ) + 65*h*δ) * (A + (D:ℝ)^2 + D) := by
    refine (q_near a b d L hd₁ r A hA hap).trans ?_
    have hne : ‖1 - ZMod.stdAddChar ((d : ZMod L)*r)‖ ≤ δ := hnear.le
    gcongr
  have hmod : ‖arcSum r (qModel d) a b‖ ≤
      S * ((D:ℝ)*(2/δ+1) + 65*h*(S^2 * (1/2^k + 2*X/M))) := by
    refine (q_far d M k a b L hd₁ r δ hδ hf).trans ?_
    refine (mul_le_mul_of_nonneg_right h₄ ?_).trans ?_
    swap
    · exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right h₃ (by positivity))
        (mul_le_mul h₂ h₅ (sum_nonneg fun U _ => by split <;> positivity)
          (by positivity))) hS
    · exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun U _ => by split <;> positivity))
  rw [arcSum_sub] at hmain
  have htri' := norm_add_le (arcSum r w a b - arcSum r (qModel d) a b) (arcSum r (qModel d) a b)
  rw [sub_add_cancel] at htri'
  dsimp only [polyCost, X, M, k, δ, S, D, A, h] at hmain hmod he ⊢
  linarith only [hmain,hmod,htri',he]

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

noncomputable def expensiveBlocks (N L : ℕ) : Finset ℕ := by
  classical
  exact (range (N / H N + 1)).filter fun t => peakSize N / 2 ≤ polyCost N L t

set_option maxRecDepth 16384 in
theorem expensive_card {C : ℝ} (hc : 0 < C) (hms : WindowMS C) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, L ≤ 50 * H N →
      Real.log N * ((expensiveBlocks N L).card : ℝ) * H N ≤ (N:ℝ)/2 := by
  classical
  filter_upwards [poly_packet hc hms, scale_bounds] with N hp hs
  intro L hu
  let S := expensiveBlocks N L
  let B := range (N / H N + 1)
  have hsub : S ⊆ B := filter_subset _ _
  let X := Real.log N
  have hX : 0 < X := zero_lt_one.trans_le hs.2.2.2.1
  have hbox : (S.card : ℝ) * (peakSize N / 2) ≤ ∑ t ∈ B, polyCost N L t := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun t ht => (mem_filter.mp ht).2).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => polyCost_nonneg N L t)
  have h := (mul_le_mul_of_nonneg_left hbox (pow_pos hX 208).le).trans (hp L hu)
  have he : X^208 * ((S.card : ℝ) * (peakSize N / 2)) =
      X * (S.card : ℝ) * H N / 8 := by
    change X^208 * ((S.card : ℝ) * ((H N:ℝ)/(4*X^207) / 2)) = _
    field_simp
    ring
  rw [he] at h
  change X * (S.card:ℝ) * H N ≤ _
  linarith only [h]

set_option maxRecDepth 16384 in
theorem poly_peak : ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (L : ℕ) [Fact L.Prime], L ≤ 50 * H N → ∀ t ∈ range (N / H N + 1),
      t ∉ expensiveBlocks N L → ∀ k : ZMod L,
        Far (expCut N) (mixDepth N) k (arcRadius N) →
        peakSize N < ‖ZMod.dft (fun z => (wing N L t (leftPart N t w) z : ℂ)) k‖ →
          polyFar N k := by
  classical
  filter_upwards [poly_local, eventually_height] with N hloc hh
  intro he L _ hu t ht hok k hf hf'
  by_contra hnear
  have hN : ¬ N.Prime := by
    intro hp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp he)
    have := hh.1
    omega
  have hpay : polyCost N L t < peakSize N / 2 :=
    lt_of_not_ge fun h => hok (mem_filter.mpr ⟨ht,h⟩)
  have hB : 0 ≤ polyCost N L t + peakSize N / 2 := by
    have h := polyCost_nonneg N L t
    unfold peakSize
    positivity
  have hw := left_sum_bound N L t k w _ hB (by simp [w]) (by simp [w,hN])
    (fun a b h => hloc L hu t (-k) ((far_neg ..).mpr hf)
      (fun g => hnear ((poly_neg ..).mp g)) a b (h.trans subset_union_left))
  linarith only [hf',hw,hpay]

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

def innerFar (N : ℕ) {L : ℕ} [NeZero L] (s : ZMod L) : Prop :=
  ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (arcScale N)^2 →
    (arcScale N)^5 / (H N : ℝ) ≤ ‖1 - ZMod.stdAddChar ((m : ZMod L) * s)‖

private theorem sync_add {L : ℕ} [NeZero L] (x y : ZMod L) :
    ‖1 - ZMod.stdAddChar (x + y)‖ ≤
      ‖1 - ZMod.stdAddChar x‖ + ‖1 - ZMod.stdAddChar y‖ := by
  rw [AddChar.map_add_eq_mul]
  have he (a b : ℂ) : 1 - a * b = (1 - a) + a * (1 - b) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, show ‖ZMod.stdAddChar x‖ = 1 from Circle.norm_coe _, one_mul]

private theorem sync_mul {L : ℕ} [NeZero L] (m : ℕ) (x : ZMod L) :
    ‖1 - ZMod.stdAddChar ((m : ZMod L) * x)‖ ≤
      (m : ℝ) * ‖1 - ZMod.stdAddChar x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact (sync_add _ _).trans (add_le_add_left ih _)

private theorem sync_six {L : ℕ} [Fact L.Prime] (hL : 3 < L) : (6 : ZMod L) ≠ 0 := by
  have hsmall {n : ℕ} (hn : 0 < n) (hnL : n < L) : (n : ZMod L) ≠ 0 := by
    intro he
    exact hnL.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n L).mp he))
  have h2 : (2 : ZMod L) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using hsmall (show 0 < 2 by decide) (by omega)
  have h3 : (3 : ZMod L) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using hsmall (show 0 < 3 by decide) hL
  rw [show (6 : ZMod L) = 2 * 3 by ring]
  exact mul_ne_zero h2 h3

set_option maxRecDepth 8192 in
theorem inner_sync : ∀ᶠ N : ℕ in atTop, ∀ (L : ℕ) [Fact L.Prime], 3 < L →
    ∀ r k : ZMod L, stepArc N r →
    (∀ d ∈ Icc 1 ⌊(arcScale N)^4⌋₊,
      arcRadius N ≤ ‖1 - ZMod.stdAddChar ((d : ZMod L) * k)‖) →
    innerFar N k ∧ innerFar N (r / 6 - 2 * k) ∧ innerFar N (k - r / 6) := by
  filter_upwards [log_power_le_arcBudget 100, log_power_le_arcBudget 630,
    scale_bounds, scale_tendsto.eventually_ge_atTop 12] with N h100 h630 hs hT
  intro L hprime hL r k hr hk
  obtain ⟨d, hd, hd', hdr⟩ := hr
  let T := arcScale N
  change 12 ≤ T at hT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hB : arcBudget N ≤ T := hs.2.2.2.2.2.2.1
  have hdt : (d : ℝ) ≤ T := hd'.trans (h100.trans hB)
  have hrT : ‖1 - ZMod.stdAddChar (r * (d : ZMod L))‖ ≤ T / (H N : ℝ) :=
    hdr.le.trans (div_le_div_of_nonneg_right (h630.trans hB) (Nat.cast_nonneg _))
  have h6 := sync_six hL
  have aux (t : ℕ) (ht : 0 < t) (ht' : t ≤ 2) :
      innerFar N ((t : ZMod L) * k - r / 6) := by
    intro m hm hm'
    let q := 6 * d * m * t
    let s := (t : ZMod L) * k - r / 6
    have hq : (q : ℝ) ≤ T^4 := by
      have ht2 : (t : ℝ) ≤ 2 := by exact_mod_cast ht'
      unfold q
      push_cast
      calc
        _ ≤ 6 * T * T^2 * 2 := mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left hdt (by norm_num)) hm' (by positivity) (by positivity))
            ht2 (by positivity) (by positivity)
        _ = 12 * T^3 := by ring
        _ ≤ T * T^3 := mul_le_mul_of_nonneg_right hT (by positivity)
        _ = T^4 := by ring
    have hqk := hk q (mem_Icc.mpr ⟨by change 0 < q; unfold q; positivity, Nat.le_floor hq⟩)
    have heq : (q : ZMod L) * k =
        (m : ZMod L) * (r * (d : ZMod L)) + ((6 * d : ℕ) : ZMod L) * ((m : ZMod L) * s) := by
      unfold q s
      push_cast
      field_simp
      ring
    rw [heq] at hqk
    by_contra! hbad
    have hmd : 0 < ((6 * d : ℕ) : ℝ) := by positivity
    have hlt := mul_lt_mul_of_pos_left hbad hmd
    have hub : (m : ℝ) * (T / (H N : ℝ)) +
        ((6 * d : ℕ) : ℝ) * (T^5 / (H N : ℝ)) ≤ arcRadius N := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      push_cast
      calc
        _ ≤ T^2 * T + 6 * T * T^5 := add_le_add
          (mul_le_mul_of_nonneg_right hm' hT0.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt (by norm_num))
            (by positivity))
        _ = T^3 + 6 * T^6 := by ring
        _ ≤ T^6 + 6 * T^6 := add_le_add_left (pow_le_pow_right₀ hT1 (by decide : 3 ≤ 6)) _
        _ = 7 * T^6 := by ring
        _ ≤ T * T^6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T^7 := by ring
        _ ≤ T^8 := pow_le_pow_right₀ hT1 (by decide)
    exact (not_lt_of_ge hqk) (((sync_add _ _).trans
      (add_le_add (sync_mul _ _) (sync_mul _ _))).trans_lt
      ((add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hrT (Nat.cast_nonneg _)) hlt).trans_le hub))
  refine ⟨?_, ?_, ?_⟩
  · intro m hm hm'
    have hq := hm'.trans (pow_le_pow_right₀ hT1 (by decide : 2 ≤ 4))
    exact (div_le_div_of_nonneg_right (pow_le_pow_right₀ hT1 (by decide : 5 ≤ 8))
      (Nat.cast_nonneg (H N))).trans (hk m (mem_Icc.mpr ⟨hm, Nat.le_floor hq⟩))
  · intro m hm hm'
    have h := aux 2 (by decide) le_rfl m hm hm'
    have hconj (z : ℂ) : ‖1 - (starRingEnd ℂ) z‖ = ‖1 - z‖ := by
      simpa only [map_sub, map_one] using Complex.norm_conj (1 - z)
    rw [← neg_sub (2 * k) (r / 6), mul_neg, AddChar.map_neg_eq_conj, hconj]
    simpa only [Nat.cast_ofNat] using h
  · simpa only [Nat.cast_one, one_mul] using aux 1 (by decide) (by decide)

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

/-- All three frequencies must avoid a polynomial range of denominators.
The left frequency obeys the stronger bound for the original modulus. -/
def minorTriple (N L t : ℕ) [Fact L.Prime] : Prop :=
  ∃ r k : ZMod L, stepArc N r ∧ polyFar N k ∧ innerFar N k ∧
    innerFar N (r / 6 - 2*k) ∧ innerFar N (k - r / 6) ∧
    peakSize N < ‖ZMod.dft (fun z => (center N L t w z : ℂ)) (r / 6 - 2*k)‖ ∧
    peakSize N < ‖ZMod.dft (fun z => (wing N L t (leftPart N t w) z : ℂ)) k‖ ∧
    peakSize N < ‖ZMod.dft (fun z => (wing N L t (rightPart N t w) z : ℂ)) (k - r / 6)‖

set_option maxRecDepth 8192 in
theorem minor_of_peak : ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (L : ℕ) [Fact L.Prime], 25 * H N < L → L ≤ 50 * H N →
      ∀ t ∈ range (N / H N + 1), t ∉ expensiveBlocks N L →
        Resonant N L t → minorTriple N L t := by
  filter_upwards [poly_peak, inner_sync, eventually_height] with N hp hs hh
  rintro he L hprime hL hu t ht hok ⟨k,hfar,⟨r,hr,h₁,h₃⟩,h₂⟩
  have hk := hp he L hu t ht hok k hfar h₂
  obtain ⟨hB,hA,hC⟩ := hs L (by have := hh.2.2; omega) r k hr hk
  exact ⟨r,k,hr,hk,hB,hA,hC,h₁,h₂,h₃⟩

end BilateralAnchor
