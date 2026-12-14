import Conjectures.Goldbach.Ogp12SmallPrimes.DiagonalFirst

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter ArithmeticFunction
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau tau_submul harmonic_majorant one_le_tau leading constantPart shortCoeff firstTerms logWeight multiple_sum largeCut smallCut mem_moduli log_large)
noncomputable section

lemma roots_zmod (δ n : ℕ) [NeZero n] :
    (roots δ n).card = (univ.filter fun r : ZMod n => 1 + δ * r ^ 2 = 0).card := by
  refine card_bij' (fun r _ => (r : ZMod n)) (fun r _ => r.val) ?_ ?_ ?_ ?_
  · exact fun r hr => mem_filter.mpr ⟨mem_univ _, ((root_iff _ _).mp hr).2⟩
  · intro r hr
    exact (root_iff _ _).mpr ⟨ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; exact (mem_filter.mp hr).2⟩
  · exact fun r hr => ZMod.val_natCast_of_lt ((root_iff _ _).mp hr).1
  · exact fun r _ => ZMod.natCast_zmod_val r

lemma roots_mul (δ : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (roots δ (a * b)).card = (roots δ a).card * (roots δ b).card := by
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  let _ : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  rw [roots_zmod, roots_zmod, roots_zmod, ← card_product]
  let eCR := ZMod.chineseRemainder hab
  refine card_bij (fun x _ => eCR x) ?_ (fun _ _ _ _ h => eCR.injective h) ?_
  · intro x hx
    have hmap := congrArg eCR (show 1 + δ * x ^ 2 = 0 from (mem_filter.mp hx).2)
    rw [map_add, map_one, map_mul, map_natCast, map_pow, eCR.map_zero] at hmap
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst hmap⟩,
      mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd hmap⟩⟩
  · intro p hp
    rw [mem_product, mem_filter, mem_filter] at hp
    refine ⟨eCR.symm p, mem_filter.mpr ⟨mem_univ _, ?_⟩, eCR.apply_symm_apply p⟩
    apply eCR.injective
    rw [map_add, map_one, map_mul, map_natCast, map_pow, eCR.map_zero, eCR.apply_symm_apply]
    exact Prod.ext hp.1.2 hp.2.2

def rootMu (δ q n : ℕ) : ℝ := if n.Coprime q then (moebius n : ℝ) * (roots δ n).card else 0

def rootSeries (δ q k : ℕ) := firstTerms fun n => logWeight k n * rootMu δ q n

def SeriesSaving (E : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop,
  ∀ δ : ℕ, 0 < δ → (δ : ℝ) ≤ Real.log X ^ E → ∀ N : ℕ, X ^ (3 / 8 : ℝ) ≤ (N : ℝ) →
  ∀ q : ℕ, 0 < q → (q : ℝ) ≤ 2 * X ^ (1 / 8 : ℝ) →
    |rootSeries δ q 0 N| ≤ 1 / Real.log X ^ j ∧
    (∀ r : ℕ, q = 2 * r → |rootSeries δ q 1 N + normalizer δ r| ≤ 1 / Real.log X ^ j)

def rootKernel (δ q d : ℕ) : ℝ := if d.Coprime q then (roots δ d).card / (d : ℝ) else 0

lemma kernel_labels (δ U V q : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ labels U V q, f d * ((roots δ d).card / (d : ℝ))) =
      ∑ d ∈ Icc 1 (U * V), f d * rootKernel δ (2 * q) d := by
  rw [labels, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  simp only [rootKernel, Nat.coprime_mul_iff_right, Nat.coprime_two_right, mul_ite, mul_zero]

lemma leading_kernel (δ : ℕ) {U : ℕ} (hu : 1 ≤ U) (V q k : ℕ) :
    (∑ d ∈ Icc 1 (U * V), leading V d * Real.log d ^ k * rootKernel δ q d) = rootSeries δ q k V := by
  have hsub : Icc 1 V ⊆ Icc 1 (U * V) := Icc_subset_Icc_right (Nat.le_mul_of_pos_left _ hu)
  rw [rootSeries, firstTerms]
  have h := sum_subset hsub (f := fun d => leading V d * Real.log d ^ k * rootKernel δ q d) (by
    intro d hd hn
    have hh : ¬d ≤ V := fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, h⟩)
    simp [leading, hh])
  rw [← h]
  refine sum_congr rfl fun d hd => ?_
  rw [leading, ite_eq_left (mem_Icc.mp hd).2, logWeight, rootMu, rootKernel]
  split <;> ring

theorem logCoeff_eq (δ : ℕ) {U : ℕ} (hu : 1 ≤ U) (V q : ℕ) : logCoeff δ U V q = rootSeries δ (2 * q) 0 V := by
  rw [logCoeff, kernel_labels]; simpa using leading_kernel δ hu V (2 * q) 0

def kernelShort δ (U V q : ℕ) := ∑ d ∈ Icc 1 (U * V), shortCoeff U V d * rootKernel δ q d

theorem mainCoeff_eq (δ : ℕ) {U : ℕ} (hu : 1 ≤ U) (V q : ℕ) :
    mainCoeff δ U V q = -(rootSeries δ (2 * q) 1 V + kernelShort δ U V (2 * q)) := by
  rw [mainCoeff, kernel_labels, ← leading_kernel δ hu, kernelShort, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun d _ => by rw [pow_one, constantPart]; ring

lemma kernel_fiber (δ : ℕ) {a g b : ℕ} (ha : 0 < a) (hg : g ∈ a.divisors) (hb : 0 < b) (q : ℕ) :
    (if Nat.gcd (g * b) a = g then (moebius (g * b) : ℝ) * rootKernel δ q (a * (g * b)) else 0) =
    (moebius g : ℝ) * rootKernel δ q (a * g) * (logWeight 0 b * rootMu δ (a * q) b) := by
  have hg' := Nat.pos_of_mem_divisors hg
  have hd := Nat.dvd_of_mem_divisors hg
  by_cases hc : b.Coprime a
  · have he : Nat.gcd (g * b) a = g := by rw [mul_comm]; exact Nat.gcd_mul_of_coprime_of_dvd hc hd
    have hgb := hc.of_dvd_right hd
    rw [ite_eq_left he, ← mul_assoc, rootKernel, rootKernel, logWeight, rootMu,
      isMultiplicative_moebius.map_mul_of_coprime hgb.symm,
      roots_mul δ (Nat.mul_pos ha hg') hb (hc.mul_right hgb).symm]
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

lemma kernel_row (δ : ℕ) {a : ℕ} (ha : 0 < a) (V q : ℕ) :
    (∑ b ∈ Icc 1 V, (moebius b : ℝ) * rootKernel δ q (a * b)) =
    ∑ g ∈ a.divisors, (moebius g : ℝ) * rootKernel δ q (a * g) * rootSeries δ (a * q) 0 (V / g) := by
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
  exact sum_congr rfl fun b hb => kernel_fiber δ ha hg (mem_Icc.mp hb).1 q

lemma rootKernel_bound (δ : ℕ) {a g : ℕ} (ha : 0 < a) (hg : g ∈ a.divisors) (q : ℕ) :
    |(moebius g : ℝ) * rootKernel δ q (a * g)| ≤ 2 * tau a ^ 2 / a := by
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
    exact (div_le_div_of_nonneg_right ((roots_divisor_bound δ (Nat.mul_pos ha hg0)).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr ha)
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hg0)))
  · rw [abs_zero]; positivity

lemma kernelShort_bound (δ : ℕ) {U V q : ℕ} {B : ℝ} (hu : 1 ≤ U) (hb : 0 ≤ B)
    (h : ∀ a ∈ Icc 1 U, ∀ g ∈ a.divisors, |rootSeries δ (a * q) 0 (V / g)| ≤ B) :
    |kernelShort δ U V q| ≤ 2 * Real.log U * B * (1 + Real.log U) ^ 8 := by
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hu)
  rw [kernelShort, small_convolution]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (harmonic_majorant hu 3) (by positivity : 0 ≤ 2 * Real.log U * B)))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ha0, haU⟩ := mem_Icc.mp ha
  have hv : vonMangoldt a ≤ Real.log U := vonMangoldt_le_log.trans
    (Real.log_le_log (Nat.cast_pos.mpr ha0) (Nat.cast_le.mpr haU))
  rw [kernel_row δ ha0, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  refine (mul_le_mul hv (abs_sum_le_sum_abs _ _) (abs_nonneg _) hl).trans ?_
  have hh : ∀ g ∈ a.divisors, |(moebius g : ℝ) * rootKernel δ q (a * g) * rootSeries δ (a * q) 0 (V / g)| ≤
      2 * tau a ^ 2 / a * B := by
    intro g hg
    rw [abs_mul]
    exact mul_le_mul (rootKernel_bound δ ha0 hg q) (h a ha g hg) (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hh) hl).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]; unfold tau; ring

set_option maxHeartbeats 600000 in
theorem typeI_coefficient_saving {θ E : ℝ} (h : SeriesSaving E) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) : CoefficientSaving θ E := by
  intro J
  filter_upwards [eventually_gt_atTop 1, h (J + 10), log_large 514,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually (eventually_ge_atTop 2)]
    with X hx hs hl ht
  intro δ hd hdx q hq
  specialize hs δ (by omega) hdx
  obtain ⟨hq, hq'⟩ := (mem_moduli hx.le).mp hq
  have hx0 : 0 < X := by linarith
  have hL := Real.log_pos hx
  have hu : 1 ≤ smallCut X θ := Nat.le_floor (by simpa using Real.one_le_rpow hx.le (sub_nonneg.mpr hθ'.le))
  have hu' : (smallCut X θ : ℝ) ≤ X ^ (1 / 8 - θ) := Nat.floor_le (by positivity)
  have huX := hu'.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : 1 / 8 - θ ≤ 1 / 8))
  have hlog : 0 ≤ Real.log (smallCut X θ) := Real.log_nonneg (Nat.one_le_cast.mpr hu)
  have hlog' : Real.log (smallCut X θ) ≤ Real.log X := Real.log_le_log (Nat.cast_pos.mpr hu)
    (huX.trans ((Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)))
  have hq0 : 0 < 2 * q := by omega
  have hbound : ((2 * q : ℕ) : ℝ) ≤ 2 * X ^ (1 / 8 : ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left (hq'.trans (Real.rpow_le_rpow_of_exponent_le hx.le hθ'.le))
      (by norm_num)
  have hv : X ^ (3 / 8 : ℝ) ≤ (largeCut X : ℝ) := by
    simpa using typeI_large_floor hx.le ht one_pos (by push_cast; linarith)
  have h0 := (hs _ hv _ hq0 hbound).1
  have h1 := (hs _ hv _ hq0 hbound).2 q rfl
  have h2 : |kernelShort δ (smallCut X θ) (largeCut X) (2 * q)| ≤
      2 * Real.log (smallCut X θ) * (1 / Real.log X ^ (J + 10)) * (1 + Real.log (smallCut X θ)) ^ 8 := by
    refine kernelShort_bound δ hu (by positivity) ?_
    intro a ha g hg
    obtain ⟨ha, ha'⟩ := mem_Icc.mp ha
    have hgX : (g : ℝ) ≤ X ^ (1 / 8 : ℝ) :=
      (Nat.cast_le.mpr ((Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors hg)).trans ha')).trans huX
    have ha0 := Nat.mul_pos ha hq0
    have haX : ((a * (2 * q) : ℕ) : ℝ) ≤ 2 * X ^ (1 / 8 : ℝ) := by
      push_cast
      rw [mul_left_comm]
      have he := mul_le_mul ((Nat.cast_le.mpr ha').trans hu') hq' (by positivity) (by positivity)
      rw [← Real.rpow_add hx0, sub_add_cancel] at he
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    exact (hs _ (typeI_large_floor hx.le ht (Nat.pos_of_mem_divisors hg) hgX) _ ha0 haX).1
  rw [logCoeff_eq δ hu, mainCoeff_eq δ hu]
  refine le_trans ?_ (typeI_coeff_budget hlog hlog' hl J)
  apply add_le_add h0
  rw [neg_sub_left, abs_neg, ← add_assoc, add_comm (normalizer δ q)]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
