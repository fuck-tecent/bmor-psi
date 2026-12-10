import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step2GrhShortL2A
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.WheelSingular

/-!
# Step 3A-1: Ramanujan Sums, Squarefree Divisor Expansions, and Finite-Truncation Rankin Tail

Provides:
1. `ramSum q n`, `ramSum_one`, `ramSum_prime`, `ramSum_mul_coprime`, `ramSum_prod_primes`,
   `ramSum_sqfree_eq_prod`, `norm_ramSum_sqfree_eq_totient_gcd`, `ramSum_conj`.
2. `sum_divisors_prod_primes`, `sum_divisors_moebius_ramSum_eq_wheel`,
   `sum_divisors_moebius_sq_ramSum_eq_Sq`.
3. `nat_div_totient_le_four_rpow`, `sum_sqfree_divisors_rpow_neg_38_le`,
   and `rankin_singular_tail_le` (`≤ (256 * 2^65536 + 8) * Q0^{-1/2} * d^{1/64}`).
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset Complex Real ArithmeticFunction KcDev.SingularWheel

noncomputable section

/-- Classical Ramanujan sum `c_q(n) = ∑_{a < q, (a,q)=1} e(a * n / q)`. -/
def ramSum (q n : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), eC ((a : ℝ) * (n : ℝ) / (q : ℝ))

lemma ramSum_one (n : ℕ) : ramSum 1 n = 1 := by
  unfold ramSum
  have h1 : (Finset.range 1).filter (fun a => a.Coprime 1) = {0} := by decide
  rw [h1, Finset.sum_singleton]; simp [eC_zero]

lemma ramSum_prime {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ramSum p n = if p ∣ n then ((p : ℂ) - 1) else -1 := by
  unfold ramSum
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hfilt : (Finset.range p).filter (fun a => a.Coprime p) = (Finset.range p).erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hcop⟩
      refine ⟨?_, ha⟩
      intro h0; subst h0; rw [Nat.coprime_zero_left] at hcop; exact hp.ne_one hcop
    · rintro ⟨ha0, ha⟩
      refine ⟨ha, ?_⟩
      exact (hp.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd; omega)).symm
  rw [hfilt]
  have hfull : (∑ a ∈ (Finset.range p).erase 0, eC ((a : ℝ) * (n : ℝ) / (p : ℝ))) + 1 =
      ∑ a ∈ Finset.range p, eC ((a : ℝ) * (n : ℝ) / (p : ℝ)) := by
    have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have hadd := Finset.add_sum_erase (Finset.range p) (fun a => eC ((a : ℝ) * (n : ℝ) / (p : ℝ))) h0
    simp only [Nat.cast_zero, zero_mul, zero_div, eC_zero] at hadd
    linear_combination hadd
  have hgeom : (∑ a ∈ Finset.range p, eC ((a : ℝ) * (n : ℝ) / (p : ℝ))) =
      if p ∣ n then (p : ℂ) else 0 := by
    have hpow (a : ℕ) : eC ((a : ℝ) * (n : ℝ) / (p : ℝ)) = (eC ((n : ℝ) / (p : ℝ))) ^ a := by
      rw [mul_div_assoc, eC_nat_mul]
    simp_rw [hpow]
    by_cases hdiv : p ∣ n
    · rw [ite_eq_left hdiv]
      obtain ⟨k, rfl⟩ := hdiv
      have he1 : eC (((p * k : ℕ) : ℝ) / (p : ℝ)) = 1 := by
        rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp_pos.ne']
        exact eC_int (k : ℤ)
      rw [he1]; simp
    · rw [ite_eq_right hdiv]
      have hne1 : eC ((n : ℝ) / (p : ℝ)) ≠ 1 := by
        intro heq
        unfold eC at heq
        rw [Complex.exp_eq_one_iff] at heq
        obtain ⟨k, hk⟩ := heq
        have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hkn : (((n : ℝ) / (p : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpiI
          linear_combination hk
        have hknR : (n : ℝ) / (p : ℝ) = (k : ℝ) := by
          have := congrArg Complex.re hkn
          simpa using this
        have hn_eq : (n : ℝ) = (k : ℝ) * (p : ℝ) := (div_eq_iff hp_pos.ne').mp hknR
        have hk_nn : 0 ≤ k := by
          have h1 : (0 : ℝ) ≤ (k : ℝ) * (p : ℝ) := by rw [← hn_eq]; exact Nat.cast_nonneg n
          have h2 : (0 : ℝ) ≤ (k : ℝ) := nonneg_of_mul_nonneg_left h1 hp_pos
          exact_mod_cast h2
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nn
        have hnN : n = m * p := by exact_mod_cast hn_eq
        exact hdiv ⟨m, by rw [hnN, mul_comm]⟩
      rw [geom_sum_eq hne1]
      have hp_pow : (eC ((n : ℝ) / (p : ℝ))) ^ p = 1 := by
        rw [← eC_nat_mul, mul_div_cancel₀ _ hp_pos.ne']
        exact eC_int (n : ℤ)
      rw [hp_pow, sub_self, zero_div]
  by_cases hdiv : p ∣ n
  · rw [ite_eq_left hdiv] at hgeom ⊢; linear_combination hfull + hgeom
  · rw [ite_eq_right hdiv] at hgeom ⊢; linear_combination hfull + hgeom

lemma ramSum_mul_coprime {q1 q2 : ℕ} (hq1 : 0 < q1) (hq2 : 0 < q2) (hcop : Nat.Coprime q1 q2) (n : ℕ) :
    ramSum (q1 * q2) n = ramSum q1 n * ramSum q2 n := by
  unfold ramSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hq1R : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1
  have hq2R : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq2
  let U1 := (Finset.range q1).filter (fun a => a.Coprime q1)
  let U2 := (Finset.range q2).filter (fun a => a.Coprime q2)
  let U12 := (Finset.range (q1 * q2)).filter (fun a => a.Coprime (q1 * q2))
  let φ : ℕ × ℕ → ℕ := fun ab => (ab.1 * q2 + ab.2 * q1) % (q1 * q2)
  have hmaps : ∀ ab ∈ U1 ×ˢ U2, φ ab ∈ U12 := by
    intro ab hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨_, hca⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hcb⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hq1 hq2)), ?_⟩
    dsimp only [φ]
    have hcop_sum : Nat.Coprime (ab.1 * q2 + ab.2 * q1) (q1 * q2) := by
      rw [Nat.coprime_mul_iff_right]
      constructor
      · have h1 : Nat.Coprime (ab.1 * q2 + ab.2 * q1) q1 ↔ Nat.Coprime (ab.1 * q2) q1 :=
          Nat.coprime_add_mul_right_left (ab.1 * q2) q1 ab.2
        rw [h1]; exact hca.mul_left hcop.symm
      · have h2 : Nat.Coprime (ab.1 * q2 + ab.2 * q1) q2 ↔ Nat.Coprime (ab.2 * q1) q2 := by
          rw [add_comm]; exact Nat.coprime_add_mul_right_left (ab.2 * q1) q2 ab.1
        rw [h2]; exact hcb.mul_left hcop
    exact (coprime_mod_iff (ab.1 * q2 + ab.2 * q1) (q1 * q2)).mpr hcop_sum
  have hinj : Set.InjOn φ ((U1 ×ˢ U2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hy)
    have hx1lt : x.1 < q1 := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
    have hx2lt : x.2 < q2 := Finset.mem_range.mp (Finset.mem_filter.mp hx2).1
    have hy1lt : y.1 < q1 := Finset.mem_range.mp (Finset.mem_filter.mp hy1).1
    have hy2lt : y.2 < q2 := Finset.mem_range.mp (Finset.mem_filter.mp hy2).1
    have hmod12 : x.1 * q2 + x.2 * q1 ≡ y.1 * q2 + y.2 * q1 [MOD q1 * q2] := hxy
    have hmod1 : x.1 * q2 ≡ y.1 * q2 [MOD q1] := by
      have h1 := hmod12.of_dvd (dvd_mul_right q1 q2)
      have hl : x.1 * q2 + x.2 * q1 ≡ x.1 * q2 [MOD q1] := by
        simpa [Nat.ModEq] using Nat.add_mul_mod_self_right (x.1 * q2) q1 x.2
      have hr : y.1 * q2 + y.2 * q1 ≡ y.1 * q2 [MOD q1] := by
        simpa [Nat.ModEq] using Nat.add_mul_mod_self_right (y.1 * q2) q1 y.2
      exact hl.symm.trans (h1.trans hr)
    have hmod2 : x.2 * q1 ≡ y.2 * q1 [MOD q2] := by
      have h2 := hmod12.of_dvd (dvd_mul_left q2 q1)
      have hl : x.1 * q2 + x.2 * q1 ≡ x.2 * q1 [MOD q2] := by
        rw [add_comm]; simpa [Nat.ModEq] using Nat.add_mul_mod_self_right (x.2 * q1) q2 x.1
      have hr : y.1 * q2 + y.2 * q1 ≡ y.2 * q1 [MOD q2] := by
        rw [add_comm]; simpa [Nat.ModEq] using Nat.add_mul_mod_self_right (y.2 * q1) q2 y.1
      exact hl.symm.trans (h2.trans hr)
    have h1eq : x.1 = y.1 := by
      have h := Nat.ModEq.cancel_right_of_coprime hcop hmod1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx1lt, Nat.mod_eq_of_lt hy1lt] at h; exact h
    have h2eq : x.2 = y.2 := by
      have h := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx2lt, Nat.mod_eq_of_lt hy2lt] at h; exact h
    exact Prod.ext h1eq h2eq
  have hcard_U (m : ℕ) : ((Finset.range m).filter (fun a => a.Coprime m)).card = m.totient := by
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun a _ => a) ?_ (fun _ _ _ _ h => h) ?_
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨ha.1, ha.2.symm⟩
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨a, ⟨ha.1, ha.2.symm⟩, rfl⟩
  have himg : (U1 ×ˢ U2).image φ = U12 := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨ab, hab, rfl⟩; exact hmaps ab hab
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hcard_U, hcard_U, hcard_U,
        Nat.totient_mul hcop]
  change (∑ a ∈ U12, eC ((a : ℝ) * (n : ℝ) / ((q1 * q2 : ℕ) : ℝ))) =
    ∑ ab ∈ U1 ×ˢ U2, eC ((ab.1 : ℝ) * (n : ℝ) / (q1 : ℝ)) * eC ((ab.2 : ℝ) * (n : ℝ) / (q2 : ℝ))
  rw [← himg, Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)]
  symm
  refine Finset.sum_congr rfl fun ab _ => ?_
  dsimp only [φ]
  have hdiv := Nat.div_add_mod (ab.1 * q2 + ab.2 * q1) (q1 * q2)
  set k := (ab.1 * q2 + ab.2 * q1) / (q1 * q2)
  set r := (ab.1 * q2 + ab.2 * q1) % (q1 * q2)
  have hphase : ((ab.1 : ℝ) * (n : ℝ) / (q1 : ℝ)) + ((ab.2 : ℝ) * (n : ℝ) / (q2 : ℝ)) =
      ((r : ℝ) * (n : ℝ) / ((q1 * q2 : ℕ) : ℝ)) + (((k * n : ℕ) : ℤ) : ℝ) := by
    have hsumR : (ab.1 : ℝ) * (q2 : ℝ) + (ab.2 : ℝ) * (q1 : ℝ) =
        ((q1 : ℝ) * (q2 : ℝ)) * (k : ℝ) + (r : ℝ) := by
      have : ab.1 * q2 + ab.2 * q1 = (q1 * q2) * k + r := hdiv.symm
      exact_mod_cast this
    rw [Nat.cast_mul]
    push_cast
    field_simp [hq1R.ne', hq2R.ne']
    linear_combination (n : ℝ) * hsumR
  rw [← eC_add, hphase, eC_add, eC_int, mul_one]

lemma ramSum_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ramSum (∏ p ∈ s, p) n = ∏ p ∈ s, (if p ∣ n then ((p : ℂ) - 1) else -1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ramSum_one]
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hprod_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hsp q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hpp (hsp q hq)).mpr (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      ramSum_mul_coprime hpp.pos hprod_pos hcop n, ramSum_prime hpp n, ih hsp]

lemma ramSum_sqfree_eq_prod {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    ramSum q n = ∏ p ∈ q.primeFactors, (if p ∣ n then ((p : ℂ) - 1) else -1) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hq]
  exact ramSum_prod_primes q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) n

lemma norm_ramSum_sqfree_eq_totient_gcd {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    ‖ramSum q n‖ = ((Nat.gcd q n).totient : ℝ) := by
  rw [ramSum_sqfree_eq_prod hq n, norm_prod]
  have hgcd_sqf : Squarefree (Nat.gcd q n) := hq.squarefree_of_dvd (Nat.gcd_dvd_left q n)
  have hgcd_eq : Nat.gcd q n = ∏ p ∈ q.primeFactors.filter (fun p => p ∣ n), p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hgcd_sqf]
    congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
    have hq0 : q ≠ 0 := hq.ne_zero
    have hg0 : Nat.gcd q n ≠ 0 := fun h => hq0 (Nat.gcd_eq_zero_iff.mp h).1
    tauto
  rw [hgcd_eq, totient_prod_primes _ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1),
    Nat.cast_prod, ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ∣ n)]
  have hnot : (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ n), ‖if p ∣ n then ((p : ℂ) - 1) else -1‖) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    rw [ite_eq_right (Finset.mem_filter.mp hp).2, norm_neg, norm_one]
  rw [hnot, mul_one]
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨hp_pf, hpn⟩ := Finset.mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hp_pf
  rw [ite_eq_left hpn, show ((p : ℂ) - 1) = (((p - 1 : ℕ) : ℝ) : ℂ) by
    rw [Nat.cast_sub hpr.one_le, Nat.cast_one]; push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma coprime_sub_self_aux {a q : ℕ} (ha : a ≤ q) (hcop : a.Coprime q) :
    (q - a).Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd (q - a) q ∣ q - a := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (q - a) q ∣ q := Nat.gcd_dvd_right _ _
  have hd_a : Nat.gcd (q - a) q ∣ a := by
    have : (q - a) + a = q := Nat.sub_add_cancel ha
    exact (Nat.dvd_add_right hd1).mp (this.symm ▸ hd2)
  have hgd : Nat.gcd (q - a) q ∣ Nat.gcd a q := Nat.dvd_gcd hd_a hd2
  rw [hcop.gcd_eq_one] at hgd
  exact Nat.dvd_one.mp hgd

lemma ramSum_conj (q n : ℕ) : starRingEnd ℂ (ramSum q n) = ramSum q n := by
  unfold ramSum
  by_cases hq : q = 0
  · subst hq; simp
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  by_cases hq1 : q = 1
  · subst hq1
    have h1 : (Finset.range 1).filter (fun a => a.Coprime 1) = {0} := by decide
    rw [h1]; simp [eC_zero]
  rw [map_sum]
  refine Finset.sum_nbij' (fun a => q - a) (fun a => q - a) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨har, hcop⟩ := Finset.mem_filter.mp ha
    have halt : a < q := Finset.mem_range.mp har
    have ha0 : 0 < a := by
      by_contra h0; have haeq : a = 0 := by omega
      rw [haeq, Nat.coprime_zero_left] at hcop; exact hq1 hcop
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), coprime_sub_self_aux halt.le hcop⟩
  · intro a ha
    obtain ⟨har, hcop⟩ := Finset.mem_filter.mp ha
    have halt : a < q := Finset.mem_range.mp har
    have ha0 : 0 < a := by
      by_contra h0; have haeq : a = 0 := by omega
      rw [haeq, Nat.coprime_zero_left] at hcop; exact hq1 hcop
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), coprime_sub_self_aux halt.le hcop⟩
  · intro a ha; have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; omega
  · intro a ha; have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; omega
  · intro a ha
    have halt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    rw [← eC_neg]
    have hph : -((a : ℝ) * (n : ℝ) / (q : ℝ)) =
        (((q - a : ℕ) : ℝ) * (n : ℝ) / (q : ℝ)) + ((-(n : ℤ) : ℤ) : ℝ) := by
      rw [Nat.cast_sub halt.le]; push_cast; field_simp [hqR.ne']; ring
    rw [hph, eC_add, eC_int, mul_one]

lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul (Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hpp (hsp q hq)).mpr (fun he => hp (he ▸ hq)))).mpr ⟨hpp.squarefree, ih hsp⟩

lemma moebius_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    ((moebius (∏ p ∈ s, p) : ℤ) : ℂ) = ∏ _p ∈ s, (-1 : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hpp (hsp q hq)).mpr (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      Int.cast_mul, ArithmeticFunction.moebius_apply_prime hpp, ih hsp]
    simp

/-- Helper: sum over divisors of a squarefree product of primes `∏ p ∈ s, p`. -/
lemma sum_divisors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (f g : ℕ → ℂ) (hf : ∀ t ⊆ s, f (∏ p ∈ t, p) = ∏ p ∈ t, g p) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, f d = ∏ p ∈ s, (1 + g p) := by
  classical
  have hprod_ne : (∏ p ∈ s, p) ≠ 0 := (Finset.prod_pos fun p hp => (hs p hp).pos).ne'
  have hsq_prod : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes hs
  have hdiv_eq : (∏ p ∈ s, p).divisors = s.powerset.image (fun t => ∏ p ∈ t, p) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hdvd, _⟩
      have hd_sqf : Squarefree d := hsq_prod.squarefree_of_dvd hdvd
      refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hd_sqf⟩
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp_prod : p ∣ ∏ q ∈ s, q := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
      obtain ⟨q, hqs, hpq⟩ := hpr.prime.exists_mem_finset_dvd hp_prod
      have heq := (Nat.prime_dvd_prime_iff_eq hpr (hs q hqs)).mp hpq
      rwa [heq]
    · rintro ⟨t, hts, rfl⟩
      exact ⟨Finset.prod_dvd_prod_of_subset t s id hts, hprod_ne⟩
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (s.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 heq
    dsimp only at heq
    have ht1s : t1 ⊆ s := Finset.mem_powerset.mp (Finset.mem_coe.mp ht1)
    have ht2s : t2 ⊆ s := Finset.mem_powerset.mp (Finset.mem_coe.mp ht2)
    have hpf1 : (∏ p ∈ t1, p).primeFactors = t1 := Nat.primeFactors_prod fun p hp => hs p (ht1s hp)
    have hpf2 : (∏ p ∈ t2, p).primeFactors = t2 := Nat.primeFactors_prod fun p hp => hs p (ht2s hp)
    rw [← hpf1, ← hpf2, heq]
  rw [hdiv_eq, Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)]
  have hcongr : ∑ t ∈ s.powerset, f (∏ p ∈ t, p) = ∑ t ∈ s.powerset, ∏ p ∈ t, g p :=
    Finset.sum_congr rfl fun t ht => hf t (Finset.mem_powerset.mp ht)
  rw [hcongr]
  have hpa := Finset.prod_add g (fun _ : ℕ => (1 : ℂ)) s
  simp only [Finset.prod_const_one, mul_one] at hpa
  rw [← hpa]
  refine Finset.prod_congr rfl fun p _ => add_comm _ _

/-- Exact Ramanujan expansion of the wheel weight `(V / φ(V)) * 1_{(p, V) = 1}` for squarefree `V`. -/
theorem sum_divisors_moebius_ramSum_eq_wheel {V : ℕ} (hV : Squarefree V) (p : ℕ) :
    (∑ q ∈ V.divisors, (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ramSum q p) =
      if Nat.Coprime p V then ((V : ℂ) / (V.totient : ℂ)) else 0 := by
  have hVpos : 0 < V := Nat.pos_of_ne_zero hV.ne_zero
  have hV_eq : V = ∏ r ∈ V.primeFactors, r := (Nat.prod_primeFactors_of_squarefree hV).symm
  have hpr : ∀ r ∈ V.primeFactors, Nat.Prime r := fun _ hr => Nat.prime_of_mem_primeFactors hr
  have hf : ∀ t ⊆ V.primeFactors,
      (((moebius (∏ r ∈ t, r) : ℤ) : ℂ) / ((∏ r ∈ t, r).totient : ℂ)) * ramSum (∏ r ∈ t, r) p =
      ∏ r ∈ t, ((-(1 : ℂ) / ((r : ℂ) - 1)) * (if r ∣ p then ((r : ℂ) - 1) else -1)) := by
    intro t ht
    have htp : ∀ r ∈ t, Nat.Prime r := fun r hr => hpr r (ht hr)
    have htot : ((∏ r ∈ t, r).totient : ℂ) = ∏ r ∈ t, ((r : ℂ) - 1) := by
      rw [totient_prod_primes t htp, Nat.cast_prod]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Nat.cast_sub (htp r hr).one_le, Nat.cast_one]
    rw [moebius_prod_primes htp, htot, ramSum_prod_primes t htp p,
      ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  conv_lhs => rw [hV_eq]
  rw [sum_divisors_prod_primes hpr _ _ hf]
  have hterm (r : ℕ) (hr : r ∈ V.primeFactors) :
      1 + (-(1 : ℂ) / ((r : ℂ) - 1)) * (if r ∣ p then ((r : ℂ) - 1) else -1) =
      if r ∣ p then 0 else (r : ℂ) / ((r : ℂ) - 1) := by
    have hne : ((r : ℂ) - 1) ≠ 0 := by
      have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hpr r hr).two_le
      intro h; have := congrArg Complex.re h; simp at this; linarith
    split_ifs <;> field_simp [hne] <;> ring
  rw [Finset.prod_congr rfl hterm]
  by_cases hcop : Nat.Coprime p V
  · rw [ite_eq_left hcop]
    have hno (r : ℕ) (hr : r ∈ V.primeFactors) : ¬ r ∣ p := by
      intro hrp
      have hrV := Nat.dvd_of_mem_primeFactors hr
      have := Nat.dvd_gcd hrp hrV
      rw [hcop.gcd_eq_one] at this
      exact (hpr r hr).ne_one (Nat.dvd_one.mp this)
    have hprod_eq : (∏ r ∈ V.primeFactors, if r ∣ p then (0 : ℂ) else (r : ℂ) / ((r : ℂ) - 1)) =
        ∏ r ∈ V.primeFactors, ((r : ℂ) / ((r : ℂ) - 1)) :=
      Finset.prod_congr rfl fun r hr => ite_eq_right (hno r hr)
    rw [hprod_eq, Finset.prod_div_distrib]
    have hnum : (∏ r ∈ V.primeFactors, (r : ℂ)) = (V : ℂ) := by rw [← Nat.cast_prod, ← hV_eq]
    have hden : (∏ r ∈ V.primeFactors, ((r : ℂ) - 1)) = (V.totient : ℂ) := by
      conv_rhs => rw [hV_eq, totient_prod_primes _ hpr, Nat.cast_prod]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Nat.cast_sub (hpr r hr).one_le, Nat.cast_one]
    rw [hnum, hden]
  · rw [ite_eq_right hcop]
    have hex : ∃ r ∈ V.primeFactors, r ∣ p := by
      have hg1 : Nat.gcd p V ≠ 1 := hcop
      obtain ⟨r, hpr_r, hrd⟩ := Nat.exists_prime_and_dvd hg1
      refine ⟨r, Nat.mem_primeFactors.mpr ⟨hpr_r, hrd.trans (Nat.gcd_dvd_right p V), hVpos.ne'⟩,
        hrd.trans (Nat.gcd_dvd_left p V)⟩
    obtain ⟨r, hr, hrp⟩ := hex
    exact Finset.prod_eq_zero hr (ite_eq_left hrp)

/-- Exact Ramanujan expansion of `Sq V d` for ANY squarefree `V` and ANY `d : ℕ`. -/
theorem sum_divisors_moebius_sq_ramSum_eq_Sq {V : ℕ} (hV : Squarefree V) (d : ℕ) :
    (∑ q ∈ V.divisors, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) =
      (Sq V d : ℂ) := by
  have hV_eq : V = ∏ r ∈ V.primeFactors, r := (Nat.prod_primeFactors_of_squarefree hV).symm
  have hpr : ∀ r ∈ V.primeFactors, Nat.Prime r := fun _ hr => Nat.prime_of_mem_primeFactors hr
  have hf : ∀ t ⊆ V.primeFactors,
      ((((moebius (∏ r ∈ t, r) : ℝ) ^ 2 / ((∏ r ∈ t, r).totient : ℝ) ^ 2) : ℝ) : ℂ) *
        ramSum (∏ r ∈ t, r) d =
      ∏ r ∈ t, ((1 / ((r : ℂ) - 1) ^ 2) * (if r ∣ d then ((r : ℂ) - 1) else -1)) := by
    intro t ht
    have htp : ∀ r ∈ t, Nat.Prime r := fun r hr => hpr r (ht hr)
    have hmu2 : (((moebius (∏ r ∈ t, r) : ℝ) ^ 2 : ℝ) : ℂ) = 1 := by
      have h1 := moebius_prod_primes htp
      have h2 : (((moebius (∏ r ∈ t, r) : ℝ) : ℂ) ^ 2) = (∏ _r ∈ t, (-1 : ℂ)) ^ 2 := by
        simpa using congrArg (· ^ 2) h1
      rw [Complex.ofReal_pow, h2, ← Finset.prod_pow]
      simp
    have htot : ((((∏ r ∈ t, r).totient : ℝ) ^ 2 : ℝ) : ℂ) = ∏ r ∈ t, ((r : ℂ) - 1) ^ 2 := by
      rw [totient_prod_primes t htp, Nat.cast_prod, ← Finset.prod_pow]
      push_cast
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Nat.cast_sub (htp r hr).one_le, Nat.cast_one]
    rw [Complex.ofReal_div, hmu2, htot, ramSum_prod_primes t htp d,
      show (1 : ℂ) / (∏ r ∈ t, ((r : ℂ) - 1) ^ 2) = ∏ r ∈ t, (1 / ((r : ℂ) - 1) ^ 2) by
        rw [Finset.prod_div_distrib, Finset.prod_const_one],
      ← Finset.prod_mul_distrib]
  conv_lhs => rw [hV_eq]
  rw [sum_divisors_prod_primes hpr _ _ hf]
  have hSq_prod : (Sq V d : ℂ) =
      ∏ r ∈ V.primeFactors, ((r : ℂ) / ((r : ℂ) - 1) ^ 2 * (goldbachCoprimeCount d r : ℂ)) := by
    unfold Sq
    conv_lhs => rw [hV_eq, totient_prod_primes _ hpr, goldbachCoprimeCount_prod_primes d _ hpr]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← Finset.prod_pow]
    refine congrArg₂ (· * ·) (congrArg₂ (· / ·) rfl ?_) rfl
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Nat.cast_sub (hpr r hr).one_le, Nat.cast_one]
  rw [hSq_prod]
  refine Finset.prod_congr rfl fun r hr => ?_
  have hrr := hpr r hr
  have hne : ((r : ℂ) - 1) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrr.two_le
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [goldbachCoprimeCount_prime d r hrr]
  by_cases hrd : r ∣ d
  · rw [ite_eq_left hrd, ite_eq_left hrd, Nat.cast_sub hrr.one_le, Nat.cast_one]
    field_simp [hne]; ring
  · rw [ite_eq_right hrd, ite_eq_right hrd, Nat.cast_sub hrr.two_le, Nat.cast_ofNat]
    field_simp [hne]; ring

/-! ### Elementary Totient, Divisor, and Finite-Truncation Rankin Tail Bounds -/

lemma finset_prod_rpow_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow ha0 (Finset.prod_nonneg hs0), ih hs0]

/-- Universal totient ratio bound `m / φ(m) ≤ 4 * m^{1/8}` for `1 ≤ m`. -/
lemma nat_div_totient_le_four_rpow {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) / (m.totient : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 8 : ℝ) := by
  have hm0 : 0 < m := by omega
  rw [nat_div_totient_eq_prod hm0]
  have hlarge (p : ℕ) (hp7 : 7 ≤ p) :
      (p : ℝ) / ((p : ℝ) - 1) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
    have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpow : ((p : ℝ) / ((p : ℝ) - 1)) ^ 8 ≤ (p : ℝ) := by
      have hratio : (p : ℝ) / ((p : ℝ) - 1) ≤ 7 / 6 := by
        rw [div_le_div_iff₀ hp1_pos (by norm_num)]; linarith
      calc ((p : ℝ) / ((p : ℝ) - 1)) ^ 8 ≤ (7 / 6 : ℝ) ^ 8 :=
            pow_le_pow_left₀ (div_nonneg (by linarith) hp1_pos.le) hratio 8
        _ ≤ 7 := by norm_num
        _ ≤ (p : ℝ) := hpR
    have h1 := Real.rpow_le_rpow (pow_nonneg (div_nonneg (by linarith) hp1_pos.le) 8) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (by linarith) hp1_pos.le)] at h1
    norm_num at h1
    exact h1
  let S_small := m.primeFactors.filter (fun p => p < 7)
  let S_big := m.primeFactors.filter (fun p => ¬ p < 7)
  rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p => p < 7)]
  have hsmall_le : (∏ p ∈ S_small, (p : ℝ) / ((p : ℝ) - 1)) ≤ 4 := by
    have hsub : S_small ⊆ ({2, 3, 5} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have h2 := hpr.two_le
      have h4 : p ≠ 4 := fun h => by subst h; exact absurd hpr (by decide)
      have h6 : p ≠ 6 := fun h => by subst h; exact absurd hpr (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hprod_le : (∏ p ∈ S_small, (p : ℝ) / ((p : ℝ) - 1)) ≤
        ∏ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1) := by
      have hsplit_s : ({2, 3, 5} : Finset ℕ) = S_small ∪ (({2, 3, 5} : Finset ℕ) \ S_small) :=
        (Finset.union_sdiff_of_subset hsub).symm
      rw [hsplit_s, Finset.prod_union Finset.disjoint_sdiff]
      have h1 : (1 : ℝ) ≤ ∏ p ∈ ({2, 3, 5} : Finset ℕ) \ S_small, (p : ℝ) / ((p : ℝ) - 1) := by
        rw [← Finset.prod_const_one (s := ({2, 3, 5} : Finset ℕ) \ S_small)]
        refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
        have hmem := (Finset.mem_sdiff.mp hp).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> norm_num
      have h0 : 0 ≤ ∏ p ∈ S_small, (p : ℝ) / ((p : ℝ) - 1) :=
        Finset.prod_nonneg fun p hp => by
          have h2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          exact div_nonneg (by linarith) (by linarith)
      nlinarith
    have h235 : (∏ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1)) ≤ 4 := by norm_num
    exact hprod_le.trans h235
  have hbig_le : (∏ p ∈ S_big, (p : ℝ) / ((p : ℝ) - 1)) ≤ (m : ℝ) ^ (1 / 8 : ℝ) := by
    calc ∏ p ∈ S_big, (p : ℝ) / ((p : ℝ) - 1)
        ≤ ∏ p ∈ S_big, (p : ℝ) ^ (1 / 8 : ℝ) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have h2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            exact div_nonneg (by linarith) (by linarith))
            (fun p hp => hlarge p (by have := (Finset.mem_filter.mp hp).2; omega))
      _ = ((∏ p ∈ S_big, p : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
          rw [Nat.cast_prod, finset_prod_rpow_aux _ _ (fun _ _ => Nat.cast_nonneg _)]
      _ ≤ (m : ℝ) ^ (1 / 8 : ℝ) := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
          have hdvd : (∏ p ∈ S_big, p) ∣ m :=
            (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
              (Nat.prod_primeFactors_dvd m)
          exact_mod_cast Nat.le_of_dvd hm0 hdvd
  exact mul_le_mul hsmall_le hbig_le (Finset.prod_nonneg fun p hp => by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    exact div_nonneg (by linarith) (by linarith)) (by norm_num)

/-- Sum of `g^{-3/8}` over squarefree divisors of `d` is `≤ 2^65536 * d^{1/64}`. -/
lemma sum_sqfree_divisors_rpow_neg_38_le {d : ℕ} (hd : 1 ≤ d) :
    ∑ g ∈ d.divisors.filter Squarefree, (g : ℝ) ^ (-(3 / 8 : ℝ)) ≤
      (2 : ℝ) ^ 65536 * (d : ℝ) ^ (1 / 64 : ℝ) := by
  have hd0 : 0 < d := by omega
  have hpr : ∀ p ∈ d.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have heq : d.divisors.filter Squarefree = d.primeFactors.powerset.image (fun t => ∏ p ∈ t, p) := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hg_dvd, _⟩, hg_sqf⟩
      exact ⟨g.primeFactors, Nat.primeFactors_mono hg_dvd hd0.ne', Nat.prod_primeFactors_of_squarefree hg_sqf⟩
    · rintro ⟨t, hts, rfl⟩
      exact ⟨⟨(Finset.prod_dvd_prod_of_subset t _ id hts).trans (Nat.prod_primeFactors_dvd d), hd0.ne'⟩,
        squarefree_prod_primes (fun p hp => hpr p (hts hp))⟩
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (d.primeFactors.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 h
    dsimp only at h
    have h1 := Nat.primeFactors_prod (fun p hp => hpr p (Finset.mem_powerset.mp (Finset.mem_coe.mp ht1) hp))
    have h2 := Nat.primeFactors_prod (fun p hp => hpr p (Finset.mem_powerset.mp (Finset.mem_coe.mp ht2) hp))
    rw [← h1, ← h2, h]
  rw [heq, Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)]
  have hprod_id : (∑ t ∈ d.primeFactors.powerset, ((∏ p ∈ t, p : ℕ) : ℝ) ^ (-(3 / 8 : ℝ))) =
      ∏ p ∈ d.primeFactors, (1 + (p : ℝ) ^ (-(3 / 8 : ℝ))) := by
    have hterm (t : Finset ℕ) : ((∏ p ∈ t, p : ℕ) : ℝ) ^ (-(3 / 8 : ℝ)) = ∏ p ∈ t, (p : ℝ) ^ (-(3 / 8 : ℝ)) := by
      rw [Nat.cast_prod, finset_prod_rpow_aux _ _ (fun _ _ => Nat.cast_nonneg _)]
    simp_rw [hterm]
    have hpa := Finset.prod_add (fun p : ℕ => (p : ℝ) ^ (-(3 / 8 : ℝ))) (fun _ => (1 : ℝ)) d.primeFactors
    simp only [Finset.prod_const_one, mul_one] at hpa
    rw [← hpa]
    refine Finset.prod_congr rfl fun p _ => add_comm _ _
  rw [hprod_id, ← Finset.prod_filter_mul_prod_filter_not d.primeFactors (fun p => p < 65536)]
  have hsmall : (∏ p ∈ d.primeFactors.filter (fun p => p < 65536), (1 + (p : ℝ) ^ (-(3 / 8 : ℝ)))) ≤ (2 : ℝ) ^ 65536 := by
    calc ∏ p ∈ d.primeFactors.filter (fun p => p < 65536), (1 + (p : ℝ) ^ (-(3 / 8 : ℝ)))
        ≤ ∏ _p ∈ d.primeFactors.filter (fun p => p < 65536), (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => by
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hpr p (Finset.mem_filter.mp hp).1).one_le
            have h1 : (p : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
            linarith
      _ = (2 : ℝ) ^ (d.primeFactors.filter (fun p => p < 65536)).card := by rw [Finset.prod_const]
      _ ≤ (2 : ℝ) ^ 65536 := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          have hsub : d.primeFactors.filter (fun p => p < 65536) ⊆ Finset.range 65536 :=
            fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  have hbig : (∏ p ∈ d.primeFactors.filter (fun p => ¬ p < 65536), (1 + (p : ℝ) ^ (-(3 / 8 : ℝ)))) ≤
      (d : ℝ) ^ (1 / 64 : ℝ) := by
    have hpt (p : ℕ) (hp : p ∈ d.primeFactors.filter (fun p => ¬ p < 65536)) :
        1 + (p : ℝ) ^ (-(3 / 8 : ℝ)) ≤ (p : ℝ) ^ (1 / 64 : ℝ) := by
      have hp_ge : (65536 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 65536 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hlog1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
        have h1 : Real.exp 1 ≤ (p : ℝ) := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h1
        rwa [Real.log_exp] at this
      have hp38 : (64 : ℝ) ≤ (p : ℝ) ^ (3 / 8 : ℝ) := by
        have h216 : (2 : ℝ) ^ (16 : ℝ) = 65536 := by
          rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        have h1 : (2 : ℝ) ^ (16 : ℝ) ≤ (p : ℝ) := by linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 8)
        rw [← Real.rpow_mul (by norm_num)] at h2
        have h3 : (2 : ℝ) ^ ((16 : ℝ) * (3 / 8 : ℝ)) = 64 := by
          rw [show (16 : ℝ) * (3 / 8 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        linarith
      have hneg : (p : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 / 64 := by
        rw [Real.rpow_neg hp0.le, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hp38
      calc 1 + (p : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 + Real.log (p : ℝ) / 64 := by linarith
        _ ≤ Real.exp (Real.log (p : ℝ) / 64) := by linarith [Real.add_one_le_exp (Real.log (p : ℝ) / 64)]
        _ = (p : ℝ) ^ (1 / 64 : ℝ) := by rw [Real.rpow_def_of_pos hp0]; congr 1; ring
    calc ∏ p ∈ d.primeFactors.filter (fun p => ¬ p < 65536), (1 + (p : ℝ) ^ (-(3 / 8 : ℝ)))
        ≤ ∏ p ∈ d.primeFactors.filter (fun p => ¬ p < 65536), (p : ℝ) ^ (1 / 64 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hpt
      _ = ((∏ p ∈ d.primeFactors.filter (fun p => ¬ p < 65536), p : ℕ) : ℝ) ^ (1 / 64 : ℝ) := by
          rw [Nat.cast_prod, finset_prod_rpow_aux _ _ (fun _ _ => Nat.cast_nonneg _)]
      _ ≤ (d : ℝ) ^ (1 / 64 : ℝ) := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
          exact_mod_cast Nat.le_of_dvd hd0
            ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd d))
  exact mul_le_mul hsmall hbig (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

/-- Elementary `p`-series tail: for `1 ≤ a`, `∑ m ∈ Icc a b, (m : ℝ)^(-7/4) ≤ 4 * (a : ℝ)^(-3/4)`. -/
lemma sum_Icc_rpow_neg_74_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (m : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 4 * (a : ℝ) ^ (-(3 / 4 : ℝ)) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  push Not at hab
  have hsplit : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hfirst : (a : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (a : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) (by norm_num)
  have hstep (m : ℕ) (hm : 2 ≤ m) :
      (m : ℝ) ^ (-(7 / 4 : ℝ)) ≤
      (4 / 3 : ℝ) * (((m - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (m : ℝ) ^ (-(3 / 4 : ℝ))) := by
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.sub_le m 1)
    have hderiv : ∀ x ∈ Set.uIcc ((m - 1 : ℕ) : ℝ) (m : ℝ),
        HasDerivAt (fun t : ℝ => -(4 / 3 : ℝ) * t ^ (-(3 / 4 : ℝ))) (x ^ (-(7 / 4 : ℝ))) x := fun x hx => by
      rw [Set.uIcc_of_le hm1_le] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => t ^ (-(3 / 4 : ℝ))) ((-(3 / 4 : ℝ)) * x ^ (-(3 / 4 : ℝ) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx0)
      have h2 := h1.const_mul (-(4 / 3 : ℝ))
      convert h2 using 1
      rw [show (-(3 / 4 : ℝ) - 1) = -(7 / 4 : ℝ) by norm_num]; ring
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-(7 / 4 : ℝ))) (Set.Icc ((m - 1 : ℕ) : ℝ) (m : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by rw [Set.uIcc_of_le hm1_le] at *; exact hcont.intervalIntegrable_of_Icc hm1_le)
    have hmono : (∫ _x in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (m : ℝ) ^ (-(7 / 4 : ℝ))) ≤
        ∫ x in ((m - 1 : ℕ) : ℝ)..(m : ℝ), x ^ (-(7 / 4 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hm1_le intervalIntegrable_const
        (hcont.intervalIntegrable_of_Icc hm1_le) fun x hx => ?_
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by norm_num)
    rw [intervalIntegral.integral_const, smul_eq_mul, hint_eq] at hmono
    have hsub1 : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hsub1, one_mul] at hmono
    linarith
  have htail : ∑ m ∈ Finset.Icc (a + 1) b, (m : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (4 / 3 : ℝ) * (a : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have htele : ∀ k : ℕ,
        ∑ m ∈ Finset.Icc (a + 1) (a + k),
          (((m - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (m : ℝ) ^ (-(3 / 4 : ℝ))) =
        (a : ℝ) ^ (-(3 / 4 : ℝ)) - ((a + k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hinc : Finset.Icc (a + 1) (a + (k + 1)) = insert (a + k + 1) (Finset.Icc (a + 1) (a + k)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hinc, Finset.sum_insert (by simp), ih]
        have hsub : a + k + 1 - 1 = a + k := by omega
        rw [hsub, show a + (k + 1) = a + k + 1 by omega]
        ring
    have hbk : b = a + (b - a) := by omega
    calc ∑ m ∈ Finset.Icc (a + 1) b, (m : ℝ) ^ (-(7 / 4 : ℝ))
        ≤ ∑ m ∈ Finset.Icc (a + 1) b,
            (4 / 3 : ℝ) * (((m - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (m : ℝ) ^ (-(3 / 4 : ℝ))) :=
          Finset.sum_le_sum fun m hm => hstep m (by have := (Finset.mem_Icc.mp hm).1; omega)
      _ = (4 / 3 : ℝ) * ∑ m ∈ Finset.Icc (a + 1) (a + (b - a)),
            (((m - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (m : ℝ) ^ (-(3 / 4 : ℝ))) := by
          rw [← Finset.mul_sum, ← hbk]
      _ = (4 / 3 : ℝ) * ((a : ℝ) ^ (-(3 / 4 : ℝ)) - ((a + (b - a) : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
          rw [htele (b - a)]
      _ ≤ (4 / 3 : ℝ) * (a : ℝ) ^ (-(3 / 4 : ℝ)) := by
          have hnn : 0 ≤ ((a + (b - a) : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
          linarith
  have ha_nn : 0 ≤ (a : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
  linarith

set_option maxHeartbeats 800000 in
/-- Rankin tail of the truncated singular series `∑_{q ≤ Q0} (μ(q)^2/φ(q)^2) c_q(d) - S(d)`. -/
theorem rankin_singular_tail_le {Q0 d : ℕ} (hQ0 : 1 ≤ Q0) (hd : 0 < d) (hdeven : Even d) :
    ‖(∑ q ∈ Finset.Icc 1 Q0, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) -
      (S d : ℂ)‖ ≤
      (256 * (2 : ℝ) ^ 65536 + 8) * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) := by
  have hQ0R : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (show 0 < Q0 by omega)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hQ0_ge1 : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let M : ℕ := max (max Q0 d) (max 8 (Nat.ceil (S d * (Q0 : ℝ))))
  have hM_Q0 : Q0 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_d : d ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_8 : 8 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_S : S d * (Q0 : ℝ) ≤ (M : ℝ) := by
    have h1 : Nat.ceil (S d * (Q0 : ℝ)) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  -- Step 1: |S d - Sq (V M) d| ≤ 8 / Q0 via abs_SAB_sub_SqVAB_le at A = 1, B = 1
  have hSq_S_err : ‖(Sq (V M) d : ℂ) - (S d : ℂ)‖ ≤ 8 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) := by
    have habs := abs_SAB_sub_SqVAB_le (z := M) (A := 1) (B := 1) (n := d)
      hM_8 zero_lt_one zero_lt_one odd_one odd_one hdeven hd (by simp)
    have hVAB_eq : VAB M 1 1 = V M := by
      unfold VAB; rw [V_eq_prod_primesLE]
      congr 1; ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hp h1; exact (Nat.prime_of_mem_primesLE hp).ne_one (Nat.dvd_one.mp (by simpa using h1))
    have hSAB_eq : SAB 1 1 d = S d := by unfold SAB uAB; simp
    have hsig0 : sigmaZ M d = 0 := by
      unfold sigmaZ
      refine Finset.sum_eq_zero fun p hp => ?_
      exfalso
      obtain ⟨hpf, hgt⟩ := Finset.mem_filter.mp hp
      have := Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors hpf)
      omega
    rw [hVAB_eq, hSAB_eq, hsig0, mul_zero, zero_add] at habs
    have h1 : |Sq (V M) d - S d| ≤ 8 / (Q0 : ℝ) := by
      rw [abs_sub_comm]
      refine habs.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ hM_pos hQ0R]
      linarith
    have hQ_rpow : 1 / (Q0 : ℝ) ≤ (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hQ0R.le, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc (Q0 : ℝ) ^ (1 / 2 : ℝ) ≤ (Q0 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ0_ge1 (by norm_num)
        _ = (Q0 : ℝ) := Real.rpow_one _
    have hd_rpow : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 64 : ℝ) := Real.one_le_rpow hd_ge1 (by norm_num)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |Sq (V M) d - S d| ≤ 8 * (1 / (Q0 : ℝ)) := by linarith [show 8 / (Q0 : ℝ) = 8 * (1 / (Q0 : ℝ)) by ring]
      _ ≤ 8 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * 1 := by linarith [mul_le_mul_of_nonneg_left hQ_rpow (by norm_num : (0 : ℝ) ≤ 8)]
      _ ≤ 8 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) := by gcongr
  -- Step 2: Expand Sq (V M) d as divisor sum and isolate q > Q0
  have hSq_eq := sum_divisors_moebius_sq_ramSum_eq_Sq (V_squarefree M) d
  have hdiff_eq :
      (∑ q ∈ Finset.Icc 1 Q0, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) -
        (Sq (V M) d : ℂ) =
      -(∑ q ∈ (V M).divisors.filter (fun q => Q0 < q),
        ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) := by
    rw [← hSq_eq]
    have hsplit_VM :
        (∑ q ∈ (V M).divisors, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) =
        (∑ q ∈ (V M).divisors.filter (fun q => q ≤ Q0),
          ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) +
        (∑ q ∈ (V M).divisors.filter (fun q => Q0 < q),
          ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (V M).divisors (fun q => q ≤ Q0)
        (fun q => ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d)).symm
      rw [h1]; congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q; simp only [Finset.mem_filter, not_le]
    have hlow_eq :
        (∑ q ∈ (V M).divisors.filter (fun q => q ≤ Q0),
          ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) =
        ∑ q ∈ Finset.Icc 1 Q0, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d := by
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        obtain ⟨hdvd, hqle⟩ := Finset.mem_filter.mp hq
        have hqpos : 0 < q := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdvd).1 (V_pos M)
        exact Finset.mem_Icc.mpr ⟨hqpos, hqle⟩
      · intro q hqI hnot
        have hnot_sqf : ¬ Squarefree q := by
          intro hsq
          apply hnot
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, (V_pos M).ne'⟩, (Finset.mem_Icc.mp hqI).2⟩
          exact dvd_V_of_squarefree hsq fun p hp =>
            (Nat.le_of_dvd (Finset.mem_Icc.mp hqI).1 (Nat.dvd_of_mem_primeFactors hp)).trans
              ((Finset.mem_Icc.mp hqI).2.trans hM_Q0)
        have hmu0 : moebius q = 0 := by
          unfold moebius; simp [hnot_sqf]
        simp [hmu0]
    rw [hsplit_VM, hlow_eq]; ring
  -- Step 3: Bound the tail ∑ q ∈ (V M).divisors.filter (Q0 < ·) by grouping on g = gcd q d
  have htail_bd :
      ‖∑ q ∈ (V M).divisors.filter (fun q => Q0 < q),
        ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d‖ ≤
      256 * (2 : ℝ) ^ 65536 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) := by
    let Tset := (V M).divisors.filter (fun q => Q0 < q)
    let Gset := d.divisors.filter Squarefree
    have hmaps : ∀ q ∈ Tset, Nat.gcd q d ∈ Gset := fun q hq => by
      have hq_dvd : q ∣ V M := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1
      have hq_sqf : Squarefree q := (V_squarefree M).squarefree_of_dvd hq_dvd
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q d, hd.ne'⟩,
        hq_sqf.squarefree_of_dvd (Nat.gcd_dvd_left q d)⟩
    have hnorm_sum :
        ‖∑ q ∈ Tset, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d‖ ≤
        ∑ g ∈ Gset, ∑ q ∈ Tset.filter (fun q => Nat.gcd q d = g),
          ((g.totient : ℝ) / (q.totient : ℝ) ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hqT, hgcd⟩ := Finset.mem_filter.mp hq
      have hq_sqf : Squarefree q := (V_squarefree M).squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hqT).1).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_ramSum_sqfree_eq_totient_gcd hq_sqf d, hgcd]
      have hmu2 : (moebius q : ℝ) ^ 2 = 1 := by
        have h1 : moebius q = (-1 : ℤ) ^ q.primeFactors.card := by
          have h2 := moebius_prod_primes (s := q.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
          rw [Nat.prod_primeFactors_of_squarefree hq_sqf, Finset.prod_const] at h2
          have h3 : ((moebius q : ℤ) : ℂ) = ((((-1 : ℤ) ^ q.primeFactors.card : ℤ) : ℂ)) := by simpa using h2
          exact Int.cast_injective h3
        rw [h1]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hmu2]; ring_nf; exact le_rfl
    have hfiber (g : ℕ) (hg : g ∈ Gset) :
        ∑ q ∈ Tset.filter (fun q => Nat.gcd q d = g), ((g.totient : ℝ) / (q.totient : ℝ) ^ 2) ≤
        256 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (g : ℝ) ^ (-(3 / 8 : ℝ)) := by
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1 hd
      have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
      have hterm_le (q : ℕ) (hq : q ∈ Tset.filter (fun q => Nat.gcd q d = g)) :
          (g.totient : ℝ) / (q.totient : ℝ) ^ 2 ≤
          64 * (g : ℝ) ^ (-(7 / 8 : ℝ)) * ((q / g : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) := by
        obtain ⟨hqT, hgcd⟩ := Finset.mem_filter.mp hq
        have hq_dvd : q ∣ V M := (Nat.mem_divisors.mp (Finset.mem_filter.mp hqT).1).1
        have hq_sqf : Squarefree q := (V_squarefree M).squarefree_of_dvd hq_dvd
        have hg_dvd_q : g ∣ q := hgcd ▸ Nat.gcd_dvd_left q d
        set m := q / g
        have hq_eq : q = g * m := (Nat.mul_div_cancel' hg_dvd_q).symm
        have hcop_gm : Nat.Coprime g m := by
          rw [hq_eq] at hq_sqf
          exact Nat.coprime_of_squarefree_mul hq_sqf
        have hm_pos : 0 < m :=
          Nat.pos_of_ne_zero fun hm0 => by
            rw [hm0, mul_zero] at hq_eq
            exact (Nat.pos_of_dvd_of_pos hq_dvd (V_pos M)).ne' hq_eq
        have htot_split : q.totient = g.totient * m.totient := by
          rw [hq_eq, Nat.totient_mul hcop_gm]
        have hgtot_pos : (0 : ℝ) < (g.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg_pos
        have hmtot_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        have hg_inv : 1 / (g.totient : ℝ) ≤ 4 * (g : ℝ) ^ (-(7 / 8 : ℝ)) := by
          have h1 := nat_div_totient_le_four_rpow hg_pos
          have h2 : (g : ℝ) ^ (1 / 8 : ℝ) / (g : ℝ) = (g : ℝ) ^ (-(7 / 8 : ℝ)) := by
            rw [← Real.rpow_sub_one hgR.ne']; norm_num
          rw [← h2, ← mul_div_assoc]
          have h3 := div_le_div_of_nonneg_right h1 hgR.le
          rwa [div_right_comm, div_self hgR.ne'] at h3
        have hm_inv : 1 / (m.totient : ℝ) ^ 2 ≤ 16 * (m : ℝ) ^ (-(7 / 4 : ℝ)) := by
          have h1 := nat_div_totient_le_four_rpow hm_pos
          have h2 : 1 / (m.totient : ℝ) ≤ 4 * (m : ℝ) ^ (-(7 / 8 : ℝ)) := by
            have ha : (m : ℝ) ^ (1 / 8 : ℝ) / (m : ℝ) = (m : ℝ) ^ (-(7 / 8 : ℝ)) := by
              rw [← Real.rpow_sub_one hmR.ne']; norm_num
            rw [← ha, ← mul_div_assoc]
            have h3 := div_le_div_of_nonneg_right h1 hmR.le
            rwa [div_right_comm, div_self hmR.ne'] at h3
          have hsq := pow_le_pow_left₀ (by positivity) h2 2
          rw [one_div_pow, mul_pow] at hsq
          have hm_sq : ((m : ℝ) ^ (-(7 / 8 : ℝ))) ^ (2 : ℕ) = (m : ℝ) ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hmR.le]; norm_num
          rw [hm_sq] at hsq
          norm_num at hsq
          simpa [one_div] using hsq
        rw [htot_split, Nat.cast_mul, mul_pow]
        have heq : (g.totient : ℝ) / ((g.totient : ℝ) ^ 2 * (m.totient : ℝ) ^ 2) =
            (1 / (g.totient : ℝ)) * (1 / (m.totient : ℝ) ^ 2) := by
          field_simp [hgtot_pos.ne', hmtot_pos.ne']
        rw [heq]
        calc (1 / (g.totient : ℝ)) * (1 / (m.totient : ℝ) ^ 2)
            ≤ (4 * (g : ℝ) ^ (-(7 / 8 : ℝ))) * (16 * (m : ℝ) ^ (-(7 / 4 : ℝ))) :=
              mul_le_mul hg_inv hm_inv (by positivity) (by positivity)
          _ = 64 * (g : ℝ) ^ (-(7 / 8 : ℝ)) * (m : ℝ) ^ (-(7 / 4 : ℝ)) := by ring
      have hinj : Set.InjOn (fun q : ℕ => q / g) ((Tset.filter (fun q => Nat.gcd q d = g)) : Set ℕ) := by
        intro q1 hq1 q2 hq2 heq
        dsimp only at heq
        have hd1 : g ∣ q1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2 ▸ Nat.gcd_dvd_left q1 d
        have hd2 : g ∣ q2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2 ▸ Nat.gcd_dvd_left q2 d
        calc q1 = g * (q1 / g) := (Nat.mul_div_cancel' hd1).symm
          _ = g * (q2 / g) := by rw [heq]
          _ = q2 := Nat.mul_div_cancel' hd2
      have hsub_img : ((Tset.filter (fun q => Nat.gcd q d = g)).image (fun q => q / g)) ⊆
          Finset.Icc (Q0 / g + 1) (V M) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
        obtain ⟨hqT, hgcd⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqVM, hqQ0⟩ := Finset.mem_filter.mp hqT
        have hq_le : q ≤ V M := Nat.le_of_dvd (V_pos M) (Nat.mem_divisors.mp hqVM).1
        have hd_gq : g ∣ q := hgcd ▸ Nat.gcd_dvd_left q d
        have hgm_gt : Q0 < g * (q / g) := by rwa [Nat.mul_div_cancel' hd_gq]
        have hlo : Q0 / g + 1 ≤ q / g := by
          have : Q0 / g < q / g := (Nat.div_lt_iff_lt_mul hg_pos).mpr (by rw [mul_comm]; exact hgm_gt)
          omega
        exact Finset.mem_Icc.mpr ⟨hlo, (Nat.div_le_self q g).trans hq_le⟩
      have hmin_rpow : ((Q0 / g + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤ ((g : ℝ) / (Q0 : ℝ)) ^ (1 / 2 : ℝ) := by
        by_cases hle : g ≤ Q0
        · have hgQ_le1 : (g : ℝ) / (Q0 : ℝ) ≤ 1 := (div_le_one hQ0R).mpr (by exact_mod_cast hle)
          have hQg_le : (Q0 : ℝ) / (g : ℝ) ≤ ((Q0 / g + 1 : ℕ) : ℝ) := by
            have h1 : Q0 < g * (Q0 / g + 1) := by
              have hmod := Nat.div_add_mod Q0 g
              have hlt := Nat.mod_lt Q0 hg_pos
              rw [mul_add, mul_one]; omega
            have h1R : (Q0 : ℝ) < (g : ℝ) * ((Q0 / g + 1 : ℕ) : ℝ) := by exact_mod_cast h1
            exact (div_le_iff₀ hgR).mpr (by linarith)
          calc ((Q0 / g + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))
              ≤ ((Q0 : ℝ) / (g : ℝ)) ^ (-(3 / 4 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hQg_le (by norm_num)
            _ = ((g : ℝ) / (Q0 : ℝ)) ^ (3 / 4 : ℝ) := by
                rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
            _ ≤ ((g : ℝ) / (Q0 : ℝ)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) hgQ_le1 (by norm_num)
        · push Not at hle
          have h1 : ((Q0 / g + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) (by norm_num)
          have h2 : (1 : ℝ) ≤ ((g : ℝ) / (Q0 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.one_le_rpow ((one_le_div hQ0R).mpr (by exact_mod_cast hle.le)) (by norm_num)
          exact h1.trans h2
      calc ∑ q ∈ Tset.filter (fun q => Nat.gcd q d = g), ((g.totient : ℝ) / (q.totient : ℝ) ^ 2)
          ≤ ∑ q ∈ Tset.filter (fun q => Nat.gcd q d = g),
              64 * (g : ℝ) ^ (-(7 / 8 : ℝ)) * ((q / g : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = 64 * (g : ℝ) ^ (-(7 / 8 : ℝ)) *
              ∑ m ∈ (Tset.filter (fun q => Nat.gcd q d = g)).image (fun q => q / g), (m : ℝ) ^ (-(7 / 4 : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)]
        _ ≤ 64 * (g : ℝ) ^ (-(7 / 8 : ℝ)) *
              ∑ m ∈ Finset.Icc (Q0 / g + 1) (V M), (m : ℝ) ^ (-(7 / 4 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity))
              (by positivity)
        _ ≤ 64 * (g : ℝ) ^ (-(7 / 8 : ℝ)) * (4 * ((Q0 / g + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_74_le _ _ (Nat.succ_le_succ (Nat.zero_le _))) (by positivity)
        _ ≤ 64 * (g : ℝ) ^ (-(7 / 8 : ℝ)) * (4 * ((g : ℝ) / (Q0 : ℝ)) ^ (1 / 2 : ℝ)) := by gcongr
        _ = 256 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (g : ℝ) ^ (-(3 / 8 : ℝ)) := by
            rw [Real.div_rpow hgR.le hQ0R.le, Real.rpow_neg hQ0R.le]
            have hgp : (g : ℝ) ^ (-(7 / 8 : ℝ)) * (g : ℝ) ^ (1 / 2 : ℝ) = (g : ℝ) ^ (-(3 / 8 : ℝ)) := by
              rw [← Real.rpow_add hgR]; norm_num
            calc 64 * (g : ℝ) ^ (-(7 / 8 : ℝ)) * (4 * ((g : ℝ) ^ (1 / 2 : ℝ) / (Q0 : ℝ) ^ (1 / 2 : ℝ)))
                = 256 * ((Q0 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((g : ℝ) ^ (-(7 / 8 : ℝ)) * (g : ℝ) ^ (1 / 2 : ℝ)) := by
                  rw [div_eq_mul_inv]; ring
              _ = 256 * ((Q0 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (g : ℝ) ^ (-(3 / 8 : ℝ)) := by rw [hgp]
    calc ‖∑ q ∈ Tset, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d‖
        ≤ ∑ g ∈ Gset, 256 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (g : ℝ) ^ (-(3 / 8 : ℝ)) :=
          hnorm_sum.trans (Finset.sum_le_sum hfiber)
      _ = 256 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ g ∈ Gset, (g : ℝ) ^ (-(3 / 8 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 256 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ 65536 * (d : ℝ) ^ (1 / 64 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_sqfree_divisors_rpow_neg_38_le hd) (by positivity)
      _ = 256 * (2 : ℝ) ^ 65536 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) := by ring
  -- Combine Step 1 and Step 3
  have htri :
      (∑ q ∈ Finset.Icc 1 Q0, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) - (S d : ℂ) =
      ((∑ q ∈ Finset.Icc 1 Q0, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) - (Sq (V M) d : ℂ)) +
      ((Sq (V M) d : ℂ) - (S d : ℂ)) := by ring
  rw [htri]
  calc ‖((∑ q ∈ Finset.Icc 1 Q0, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) - (Sq (V M) d : ℂ)) +
        ((Sq (V M) d : ℂ) - (S d : ℂ))‖
      ≤ ‖(∑ q ∈ Finset.Icc 1 Q0, ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d) - (Sq (V M) d : ℂ)‖ +
        ‖(Sq (V M) d : ℂ) - (S d : ℂ)‖ := norm_add_le _ _
    _ = ‖∑ q ∈ (V M).divisors.filter (fun q => Q0 < q),
          ((((moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) : ℝ) : ℂ) * ramSum q d‖ +
        ‖(Sq (V M) d : ℂ) - (S d : ℂ)‖ := by rw [hdiff_eq, norm_neg]
    _ ≤ 256 * (2 : ℝ) ^ 65536 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) +
        8 * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) := add_le_add htail_bd hSq_S_err
    _ = (256 * (2 : ℝ) ^ 65536 + 8) * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) := by ring

end
end KcDeviationSpcV2
