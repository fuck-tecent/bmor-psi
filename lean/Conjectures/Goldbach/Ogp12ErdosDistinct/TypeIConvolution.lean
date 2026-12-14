import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeIEuler
import Conjectures.Goldbach.Ogp12ErdosDistinct.Assembly
import Conjectures.Goldbach.Ogp12ErdosDistinct.ConicLifts

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset ArithmeticFunction
noncomputable section

lemma rootDeleted_totient {q : ℕ} (hq : 0 < q) :
    rootDeleted q 1 = deleted q * (q.totient / (q : ℝ)) := by
  have ht := congrArg (fun t : ℚ => (t : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at ht
  have h0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [ht, mul_div_cancel_left₀ _ h0.ne', rootDeleted, deleted, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_lt
  have hd : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p : ℝ))).mpr
    (by linarith))
  rw [rootEuler, Real.rpow_one, factor, ← one_div, div_mul_cancel₀ _ hd.ne']

theorem rootValue_normalizer {q : ℕ} (hq : 0 < q) : -rootValue (2 * q) 1 = normalizer q := by
  have he : rootDeleted (2 * q) 1 = rootDeleted q 1 / (if Odd q then 2 else 1) := by
    rw [rootDeleted, rootDeleted, Nat.primeFactors_mul (by decide : 2 ≠ 0) hq.ne',
      Nat.prime_two.primeFactors, singleton_union]
    by_cases ho : Odd q
    · have hn : 2 ∉ q.primeFactors := fun h => Nat.prime_two.coprime_iff_not_dvd.mp
        (Nat.coprime_two_left.mpr ho) (Nat.dvd_of_mem_primeFactors h)
      rw [prod_insert hn, ite_eq_left ho]
      norm_num [rootEuler, show roots 2 = 1 by decide]; ring
    · have hm : 2 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        by rw [Nat.odd_iff] at ho; omega, hq.ne'⟩
      rw [insert_eq_of_mem hm, ite_eq_right ho, div_one]
  rw [rootValue_one (by positivity), he, rootDeleted_totient hq, normalizer, (psi_formula hq).1]
  simp only [div_eq_mul_inv, inv_inv, mul_inv_rev]
  ring

lemma roots_divisor_bound {d : ℕ} (hd : 0 < d) : (roots d : ℝ) ≤ 2 * tau d := by
  have he (i : ℕ) (hi : i ∈ rootSet d) : Nat.ModEq d (1 + i ^ 2) 0 := by
    simpa [form, Nat.ModEq] using (mem_filter.mp hi).2
  have hu (i : ℕ) (hi : i ∈ rootSet d) : i.Coprime d := by
    have hv : d ∣ 1 + i ^ 2 := Nat.modEq_zero_iff_dvd.mp (he i hi)
    exact Nat.Coprime.of_dvd_right hv (by simp [sq, Nat.coprime_add_mul_right_right])
  have ht := unit_square_fiber (rootSet d) id hd (Set.injOn_id _) (fun i hi => (root_iff _ _).mp hi |>.1)
    hu (fun i hi j hj => Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) ((he i hi).trans (he j hj).symm))
  unfold tau; exact_mod_cast ht

def rootKernel (q d : ℕ) : ℝ := if d.Coprime q then roots d / (d : ℝ) else 0

lemma kernel_labels (U V q : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ labels U V q, f d * (roots d / (d : ℝ))) =
      ∑ d ∈ Icc 1 (U * V), f d * rootKernel (2 * q) d := by
  rw [labels, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  simp only [rootKernel, Nat.coprime_mul_iff_right, Nat.coprime_two_right, mul_ite, mul_zero]

lemma leading_kernel {U : ℕ} (hu : 1 ≤ U) (V q k : ℕ) :
    (∑ d ∈ Icc 1 (U * V), leading V d * Real.log d ^ k * rootKernel q d) = rootSeries q k V := by
  have hsub : Icc 1 V ⊆ Icc 1 (U * V) := Icc_subset_Icc_right (Nat.le_mul_of_pos_left _ hu)
  rw [rootSeries, firstTerms]
  have h := sum_subset hsub (f := fun d => leading V d * Real.log d ^ k * rootKernel q d) (by
    intro d hd hn
    have hh : ¬d ≤ V := fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, h⟩)
    simp [leading, hh])
  rw [← h]
  refine sum_congr rfl fun d hd => ?_
  rw [leading, ite_eq_left (mem_Icc.mp hd).2, logWeight, rootMu, rootKernel]
  split <;> ring

theorem logCoeff_eq {U : ℕ} (hu : 1 ≤ U) (V q : ℕ) : logCoeff U V q = rootSeries (2 * q) 0 V := by
  rw [logCoeff, kernel_labels]; simpa using leading_kernel hu V (2 * q) 0

def kernelShort (U V q : ℕ) := ∑ d ∈ Icc 1 (U * V), shortCoeff U V d * rootKernel q d

theorem mainCoeff_eq {U : ℕ} (hu : 1 ≤ U) (V q : ℕ) :
    mainCoeff U V q = -(rootSeries (2 * q) 1 V + kernelShort U V (2 * q)) := by
  rw [mainCoeff, kernel_labels, ← leading_kernel hu, kernelShort, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun d _ => by rw [pow_one, constantPart]; ring

lemma small_convolution (U V : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 (U * V), shortCoeff U V d * f d) = ∑ a ∈ Icc 1 U, vonMangoldt a *
      ∑ b ∈ Icc 1 V, (moebius b : ℝ) * f (a * b) := by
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

lemma kernel_fiber {a g b : ℕ} (ha : 0 < a) (hg : g ∈ a.divisors) (hb : 0 < b) (q : ℕ) :
    (if Nat.gcd (g * b) a = g then (moebius (g * b) : ℝ) * rootKernel q (a * (g * b)) else 0) =
    (moebius g : ℝ) * rootKernel q (a * g) * (logWeight 0 b * rootMu (a * q) b) := by
  have hg' := Nat.pos_of_mem_divisors hg
  have hd := Nat.dvd_of_mem_divisors hg
  by_cases hc : b.Coprime a
  · have he : Nat.gcd (g * b) a = g := by rw [mul_comm]; exact Nat.gcd_mul_of_coprime_of_dvd hc hd
    have hgb := hc.of_dvd_right hd
    rw [ite_eq_left he, ← mul_assoc, rootKernel, rootKernel, logWeight, rootMu,
      isMultiplicative_moebius.map_mul_of_coprime hgb.symm,
      roots_mul (Nat.mul_pos ha hg') hb (hc.mul_right hgb).symm]
    have hx : b.Coprime (a * q) ↔ b.Coprime q := by
      rw [Nat.coprime_mul_iff_right]; exact ⟨And.right, fun h => ⟨hc, h⟩⟩
    simp only [Nat.coprime_mul_iff_left, hx, Int.cast_mul, Nat.cast_mul, pow_zero]
    split_ifs <;> first | tauto | ring
  · have hn : ¬b.Coprime (a * q) := fun h => hc (h.of_dvd_right (dvd_mul_right _ _))
    rw [rootMu, ite_eq_right hn, mul_zero, mul_zero]
    split
    next he =>
      have hs : ¬Squarefree (g * b) := by
        intro hs
        have hh := Nat.coprime_div_gcd_of_squarefree (n := a) hs
        rw [he, Nat.mul_div_cancel_left b hg'] at hh
        exact hc hh
      simp [moebius_eq_zero_of_not_squarefree hs]
    next => rfl

lemma kernel_row {a : ℕ} (ha : 0 < a) (V q : ℕ) :
    (∑ b ∈ Icc 1 V, (moebius b : ℝ) * rootKernel q (a * b)) =
    ∑ g ∈ a.divisors, (moebius g : ℝ) * rootKernel q (a * g) * rootSeries (a * q) 0 (V / g) := by
  have hm : ∀ b ∈ Icc 1 V, Nat.gcd b a ∈ a.divisors := fun b _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, ha.ne'⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun g hg => ?_
  have he : (Icc 1 V).filter (fun b => Nat.gcd b a = g) =
      ((Icc 1 V).filter (fun b => g ∣ b)).filter (fun b => Nat.gcd b a = g) := by
    ext b
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2 ▸ Nat.gcd_dvd_left b a⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [he, sum_filter, multiple_sum V (Nat.pos_of_mem_divisors hg), rootSeries, firstTerms, mul_sum]
  exact sum_congr rfl fun b hb => kernel_fiber ha hg (mem_Icc.mp hb).1 q

lemma rootKernel_bound {a g : ℕ} (ha : 0 < a) (hg : g ∈ a.divisors) (q : ℕ) :
    |(moebius g : ℝ) * rootKernel q (a * g)| ≤ 2 * tau a ^ 2 / a := by
  have hg0 := Nat.pos_of_mem_divisors hg
  have ht : tau g ≤ tau a := Nat.cast_le.mpr (card_le_card
    (Nat.divisors_subset_of_dvd ha.ne' (Nat.dvd_of_mem_divisors hg)))
  have ht0 := zero_le_one.trans (one_le_tau ha)
  have hμ : |(moebius g : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := g)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hμ).trans ?_
  unfold rootKernel
  split
  · rw [abs_of_nonneg (by positivity), sq]
    have h : tau (a * g) ≤ tau a * tau a := (tau_submul a g).trans
      (mul_le_mul_of_nonneg_left ht ht0)
    exact (div_le_div_of_nonneg_right ((roots_divisor_bound (Nat.mul_pos ha hg0)).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr ha)
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hg0)))
  · rw [abs_zero]; positivity

lemma kernelShort_bound {U V q : ℕ} {B : ℝ} (hu : 1 ≤ U) (hb : 0 ≤ B)
    (h : ∀ a ∈ Icc 1 U, ∀ g ∈ a.divisors, |rootSeries (a * q) 0 (V / g)| ≤ B) :
    |kernelShort U V q| ≤ 2 * Real.log U * B * (1 + Real.log U) ^ 8 := by
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hu)
  rw [kernelShort, small_convolution]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (harmonic_majorant hu 3) (by positivity : 0 ≤ 2 * Real.log U * B)))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ha0, haU⟩ := mem_Icc.mp ha
  have hv : vonMangoldt a ≤ Real.log U := vonMangoldt_le_log.trans
    (Real.log_le_log (Nat.cast_pos.mpr ha0) (Nat.cast_le.mpr haU))
  rw [kernel_row ha0, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  refine (mul_le_mul hv (abs_sum_le_sum_abs _ _) (abs_nonneg _) hl).trans ?_
  have hh : ∀ g ∈ a.divisors, |(moebius g : ℝ) * rootKernel q (a * g) * rootSeries (a * q) 0 (V / g)| ≤
      2 * tau a ^ 2 / a * B := by
    intro g hg
    rw [abs_mul]
    exact mul_le_mul (rootKernel_bound ha0 hg q) (h a ha g hg) (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hh) hl).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]; unfold tau; ring

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
