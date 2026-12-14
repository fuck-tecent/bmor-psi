import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIEuler
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Assembly
import Conjectures.Goldbach.Ogp12DiagonalWeighted.ConicLifts

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset ArithmeticFunction
noncomputable section

lemma rootDeleted_totient {a b q : ℕ} (hq : 0 < q) :
    rootDeleted a b q 1 = deleted a b q * (q.totient / (q : ℝ)) := by
  have ht := congrArg (fun t : ℚ => (t : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at ht
  have h0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [ht, mul_div_cancel_left₀ _ h0.ne', rootDeleted, deleted, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_lt
  have hd : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p : ℝ))).mpr
    (by linarith))
  rw [rootEuler, Real.rpow_one, factor, ← one_div, div_mul_cancel₀ _ hd.ne']

lemma rootDeleted_extra {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 0 < q) :
    rootDeleted a b (2 * a * b * q) 1 = rootDeleted a b q 1 * extraDensity a b q := by
  have h2a : 2 * a ≠ 0 := by omega
  have hbq : b * q ≠ 0 := (Nat.mul_pos hb hq).ne'
  have h2abq : 2 * a * b * q = (2 * a) * (b * q) := by ring
  have hpf_all : (2 * a * b * q).primeFactors =
      extraPrimes a b q ∪ (b * q).primeFactors := by
    rw [h2abq, Nat.primeFactors_mul h2a hbq, extraPrimes, sdiff_union_self_eq_union]
  have hdisj1 : Disjoint (extraPrimes a b q) (b * q).primeFactors := disjoint_sdiff_self_left
  have hpf_bq : (b * q).primeFactors = (b.primeFactors \ q.primeFactors) ∪ q.primeFactors := by
    rw [Nat.primeFactors_mul hb.ne' hq.ne', sdiff_union_self_eq_union]
  have hdisj2 : Disjoint (b.primeFactors \ q.primeFactors) q.primeFactors := disjoint_sdiff_self_left
  rw [rootDeleted, hpf_all, prod_union hdisj1, hpf_bq, prod_union hdisj2]
  have hprod_b : ∏ p ∈ b.primeFactors \ q.primeFactors, rootEuler a b 1 p = 1 := by
    refine prod_eq_one fun p hp => ?_
    have hpb : p ∈ b.primeFactors := (mem_sdiff.mp hp).1
    have hp' := Nat.prime_of_mem_primeFactors hpb
    have hdvd : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
    have hr := roots_eq ha hb hab hp'
    rw [ite_eq_left hdvd] at hr
    have hr0 : (roots a b p : ℝ) = 0 := by exact_mod_cast hr
    simp [rootEuler, hr0]
  have hprod_extra : ∏ p ∈ extraPrimes a b q, rootEuler a b 1 p = extraDensity a b q := by
    rw [extraDensity_eq_prod]
    refine prod_congr rfl fun p hp => ?_
    have hp' := extraPrimes_prime hp
    have h2a_dvd : p ∣ 2 * a := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hp).1
    have hnbq : ¬ p ∣ b * q := fun h => (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr ⟨hp', h, hbq⟩)
    have hnb : ¬ p ∣ b := fun h => hnbq (dvd_mul_of_dvd_left h q)
    have h4ab : p ∣ 4 * a * b := by
      have : 4 * a * b = (2 * a) * (2 * b) := by ring
      rw [this]; exact dvd_mul_of_dvd_left h2a_dvd (2 * b)
    have hq0 : quadChar a b p = 0 := quadChar_eq_zero_of_not_coprime (fun hc =>
      hp'.ne_one (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd (dvd_refl p) h4ab)))
    have hr := roots_eq ha hb hab hp'
    rw [ite_eq_right hnb, hq0, zero_add] at hr
    have hr1 : (roots a b p : ℝ) = 1 := by exact_mod_cast hr
    rw [rootEuler, Real.rpow_one, hr1]
  rw [hprod_b, one_mul, hprod_extra, mul_comm]
  rfl

theorem rootValue_normalizer {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 0 < q) :
    -rootValue a b (2 * a * b * q) 1 = normalizer a b q := by
  have h2abq : 0 < 2 * a * b * q := by positivity
  rw [rootValue_one ha hb hab h2abq, rootDeleted_extra ha hb hab hq, rootDeleted_totient hq,
    normalizer, (psi_formula ha hb hab hq).1]
  simp only [div_eq_mul_inv, inv_inv, mul_inv_rev]
  ring

lemma roots_divisor_bound {a b d : ℕ} (hd : 0 < d) (hcop : d.Coprime (a * b)) :
    (roots a b d : ℝ) ≤ 2 * tau d := by
  have hda : d.Coprime a := hcop.coprime_mul_right_right
  have hdb : d.Coprime b := hcop.coprime_mul_left_right
  have he (i : ℕ) (hi : i ∈ rootSet a b d) : Nat.ModEq d (a + b * i ^ 2) 0 := by
    simpa [form, Nat.ModEq] using (mem_filter.mp hi).2
  have hu (i : ℕ) (hi : i ∈ rootSet a b d) : i.Coprime d := by
    have hv : d ∣ a + b * i ^ 2 := Nat.modEq_zero_iff_dvd.mp (he i hi)
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := i.gcd d
    have hgi : g ∣ i := Nat.gcd_dvd_left i d
    have hgd : g ∣ d := Nat.gcd_dvd_right i d
    have hga : g ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hgi (by decide : 2 ≠ 0)) b)).mp
      (hgd.trans hv)
    have hg1 : g ∣ 1 := by
      have := Nat.dvd_gcd hgd hga
      rwa [hda.gcd_eq_one] at this
    exact Nat.eq_one_of_dvd_one hg1
  have ht := unit_square_fiber (rootSet a b d) id hd (Set.injOn_id _)
    (fun i hi => (root_iff a b d i).mp hi |>.1) hu (fun i hi j hj => by
      have h1 : Nat.ModEq d (a + b * i ^ 2) (a + b * j ^ 2) := (he i hi).trans (he j hj).symm
      exact Nat.ModEq.cancel_left_of_coprime hdb (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) h1))
  unfold tau
  exact_mod_cast ht

def rootKernel (a b q d : ℕ) : ℝ := if d.Coprime q then roots a b d / (d : ℝ) else 0

lemma kernel_labels (a b U V q : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ labels a b U V q, f d * (roots a b d / (d : ℝ))) =
      ∑ d ∈ Icc 1 (U * V), f d * rootKernel a b (2 * a * b * q) d := by
  rw [labels, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  have hcop : d.Coprime (2 * a * b * q) ↔ Odd d ∧ d.Coprime (a * b * q) := by
    rw [show 2 * a * b * q = 2 * (a * b * q) by ring, Nat.coprime_mul_iff_right, Nat.coprime_two_right]
  simp only [rootKernel, hcop, mul_ite, mul_zero]

lemma leading_kernel {a b U : ℕ} (hu : 1 ≤ U) (V q k : ℕ) :
    (∑ d ∈ Icc 1 (U * V), leading V d * Real.log d ^ k * rootKernel a b q d) = rootSeries a b q k V := by
  have hsub : Icc 1 V ⊆ Icc 1 (U * V) := Icc_subset_Icc_right (Nat.le_mul_of_pos_left _ hu)
  rw [rootSeries, firstTerms]
  have h := sum_subset hsub (f := fun d => leading V d * Real.log d ^ k * rootKernel a b q d) (by
    intro d hd hn
    have hh : ¬ d ≤ V := fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, h⟩)
    simp [leading, hh])
  rw [← h]
  refine sum_congr rfl fun d hd => ?_
  rw [leading, ite_eq_left (mem_Icc.mp hd).2, logWeight, rootMu, rootKernel]
  split <;> ring

theorem logCoeff_eq {a b U : ℕ} (hu : 1 ≤ U) (V q : ℕ) :
    logCoeff a b U V q = rootSeries a b (2 * a * b * q) 0 V := by
  rw [logCoeff, kernel_labels]; simpa using leading_kernel (a := a) (b := b) hu V (2 * a * b * q) 0

def kernelShort (a b U V q : ℕ) : ℝ := ∑ d ∈ Icc 1 (U * V), shortCoeff U V d * rootKernel a b q d

theorem mainCoeff_eq {a b U : ℕ} (hu : 1 ≤ U) (V q : ℕ) :
    mainCoeff a b U V q = -(rootSeries a b (2 * a * b * q) 1 V + kernelShort a b U V (2 * a * b * q)) := by
  rw [mainCoeff, kernel_labels, ← leading_kernel (a := a) (b := b) hu, kernelShort, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun d _ => by rw [pow_one, constantPart]; ring

lemma small_convolution (U V : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 (U * V), shortCoeff U V d * f d) = ∑ m ∈ Icc 1 U, vonMangoldt m *
      ∑ n ∈ Icc 1 V, (moebius n : ℝ) * f (m * n) := by
  let S := Icc 1 U ×ˢ Icc 1 V
  have hm : ∀ z ∈ S, z.1 * z.2 ∈ Icc 1 (U * V) := by
    intro z hz
    obtain ⟨ha, hb⟩ := mem_product.mp hz
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1,
      Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hb).2⟩
  let F := fun z : ℕ × ℕ => vonMangoldt z.1 * (moebius z.2 : ℝ) * f (z.1 * z.2)
  refine Eq.trans (b := ∑ z ∈ S, F z) ?_ (by simp [F, S, sum_product, mul_sum, mul_assoc])
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun d hd => ?_
  have h0 : d ≠ 0 := (show 0 < d from (mem_Icc.mp hd).1).ne'
  have he : S.filter (fun z => z.1 * z.2 = d) =
      d.divisorsAntidiagonal.filter (fun z => z.1 ≤ U ∧ z.2 ≤ V) := by
    ext z
    simp only [S, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
    constructor
    · exact fun h => ⟨⟨h.2, h0⟩, h.1.1.2, h.1.2.2⟩
    · rintro ⟨⟨he, _⟩, h1, h2⟩
      have hz := mul_ne_zero_iff.mp (he ▸ h0 : z.1 * z.2 ≠ 0)
      exact ⟨⟨⟨Nat.pos_of_ne_zero hz.1, h1⟩, Nat.pos_of_ne_zero hz.2, h2⟩, he⟩
  rw [he, shortCoeff, ArithmeticFunction.mul_apply, sum_mul, sum_filter]
  refine sum_congr rfl fun z hz => ?_
  simp only [smallPart, F, Nat.mem_divisorsAntidiagonal.mp hz |>.1, intCoe_apply]
  by_cases ha : z.1 ≤ U <;> by_cases hb : z.2 ≤ V <;> simp [ha, hb]

lemma kernel_fiber {a b m g n : ℕ} (hm : 0 < m) (hg : g ∈ m.divisors) (hn : 0 < n) (q : ℕ) :
    (if Nat.gcd (g * n) m = g then (moebius (g * n) : ℝ) * rootKernel a b q (m * (g * n)) else 0) =
    (moebius g : ℝ) * rootKernel a b q (m * g) * (logWeight 0 n * rootMu a b (m * q) n) := by
  have hg' := Nat.pos_of_mem_divisors hg
  have hd := Nat.dvd_of_mem_divisors hg
  by_cases hc : n.Coprime m
  · have he : Nat.gcd (g * n) m = g := by rw [mul_comm]; exact Nat.gcd_mul_of_coprime_of_dvd hc hd
    have hgb := hc.of_dvd_right hd
    rw [ite_eq_left he, ← mul_assoc, rootKernel, rootKernel, logWeight, rootMu,
      isMultiplicative_moebius.map_mul_of_coprime hgb.symm,
      roots_mul (Nat.mul_pos hm hg') hn (hc.mul_right hgb).symm]
    have hx : n.Coprime (m * q) ↔ n.Coprime q := by
      rw [Nat.coprime_mul_iff_right]; exact ⟨And.right, fun h => ⟨hc, h⟩⟩
    simp only [Nat.coprime_mul_iff_left, hx, Int.cast_mul, Nat.cast_mul, pow_zero]
    split_ifs <;> first | tauto | ring
  · have hn' : ¬ n.Coprime (m * q) := fun h => hc (h.of_dvd_right (dvd_mul_right _ _))
    rw [rootMu, ite_eq_right hn', mul_zero, mul_zero]
    split
    next he =>
      have hs : ¬ Squarefree (g * n) := by
        intro hs
        have hh := Nat.coprime_div_gcd_of_squarefree (n := m) hs
        rw [he, Nat.mul_div_cancel_left n hg'] at hh
        exact hc hh
      simp [moebius_eq_zero_of_not_squarefree hs]
    next => rfl

lemma kernel_row {a b m : ℕ} (hm : 0 < m) (V q : ℕ) :
    (∑ n ∈ Icc 1 V, (moebius n : ℝ) * rootKernel a b q (m * n)) =
    ∑ g ∈ m.divisors, (moebius g : ℝ) * rootKernel a b q (m * g) * rootSeries a b (m * q) 0 (V / g) := by
  have hmaps : ∀ n ∈ Icc 1 V, Nat.gcd n m ∈ m.divisors := fun n _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun g hg => ?_
  have he : (Icc 1 V).filter (fun n => Nat.gcd n m = g) =
      ((Icc 1 V).filter (fun n => g ∣ n)).filter (fun n => Nat.gcd n m = g) := by
    ext n
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2 ▸ Nat.gcd_dvd_left n m⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [he, sum_filter, multiple_sum V (Nat.pos_of_mem_divisors hg), rootSeries, firstTerms, mul_sum]
  exact sum_congr rfl fun n hn => kernel_fiber hm hg (mem_Icc.mp hn).1 q

lemma rootKernel_bound {a b m g q : ℕ} (hm : 0 < m) (hg : g ∈ m.divisors) (hqab : a * b ∣ q) :
    |(moebius g : ℝ) * rootKernel a b q (m * g)| ≤ 2 * tau m ^ 2 / m := by
  have hg0 := Nat.pos_of_mem_divisors hg
  have ht : tau g ≤ tau m := Nat.cast_le.mpr (card_le_card
    (Nat.divisors_subset_of_dvd hm.ne' (Nat.dvd_of_mem_divisors hg)))
  have ht0 := zero_le_one.trans (one_le_tau hm)
  have hμ : |(moebius g : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := g)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hμ).trans ?_
  unfold rootKernel
  split
  next hcop =>
    rw [abs_of_nonneg (by positivity), sq]
    have h : tau (m * g) ≤ tau m * tau m := (tau_submul m g).trans
      (mul_le_mul_of_nonneg_left ht ht0)
    exact (div_le_div_of_nonneg_right ((roots_divisor_bound (Nat.mul_pos hm hg0)
      (hcop.coprime_dvd_right hqab)).trans (mul_le_mul_of_nonneg_left h (by norm_num)))
      (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hm)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hg0)))
  next => rw [abs_zero]; positivity

lemma kernelShort_bound {a b U V q : ℕ} {B : ℝ} (hu : 1 ≤ U) (hb : 0 ≤ B) (hqab : a * b ∣ q)
    (h : ∀ m ∈ Icc 1 U, ∀ g ∈ m.divisors, |rootSeries a b (m * q) 0 (V / g)| ≤ B) :
    |kernelShort a b U V q| ≤ 2 * Real.log U * B * (1 + Real.log U) ^ 8 := by
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hu)
  rw [kernelShort, small_convolution]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (harmonic_majorant hu 3) (by positivity : 0 ≤ 2 * Real.log U * B)))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm0, hmU⟩ := mem_Icc.mp hm
  have hv : vonMangoldt m ≤ Real.log U := vonMangoldt_le_log.trans
    (Real.log_le_log (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr hmU))
  rw [kernel_row hm0, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  refine (mul_le_mul hv (abs_sum_le_sum_abs _ _) (abs_nonneg _) hl).trans ?_
  have hh : ∀ g ∈ m.divisors, |(moebius g : ℝ) * rootKernel a b q (m * g) * rootSeries a b (m * q) 0 (V / g)| ≤
      2 * tau m ^ 2 / m * B := by
    intro g hg
    rw [abs_mul]
    exact mul_le_mul (rootKernel_bound hm0 hg hqab) (h m hm g hg) (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hh) hl).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]; unfold tau; ring

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
