import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorFSum
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorCorrelation
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorSmooth
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorSieve
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorCompletion
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorK3























namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor

open Finset Filter
open scoped BigOperators Classical

noncomputable section





lemma trapBump_scale {d : ℝ} (hd : 0 < d) {Δ : ℝ} (hΔ : 0 < Δ) (A B t : ℝ) :
    trapBump A B Δ (d * t) = trapBump (A / d) (B / d) (Δ / d) t := by
  unfold trapBump
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun s => SwitchSqrt.bumpFun ((d * t - (s - 3 * Δ / 2)) / Δ))
    (a := A / d - 2 * (Δ / d)) (b := B / d + 2 * (Δ / d)) (c := d) (d := 0) hd.ne'
  simp only [add_zero, smul_eq_mul] at hsub
  have ha : d * (A / d - 2 * (Δ / d)) = A - 2 * Δ := by field_simp [hd.ne']
  have hb : d * (B / d + 2 * (Δ / d)) = B + 2 * Δ := by field_simp [hd.ne']
  have hfn : (fun u : ℝ => SwitchSqrt.bumpFun ((d * t - (d * u - 3 * Δ / 2)) / Δ)) =
      (fun u : ℝ => SwitchSqrt.bumpFun ((t - (u - 3 * (Δ / d) / 2)) / (Δ / d))) := by
    ext u; congr 1; field_simp [hd.ne', hΔ.ne']
  rw [ha, hb, hfn] at hsub
  have h1 : (∫ s in (A - 2 * Δ)..(B + 2 * Δ), SwitchSqrt.bumpFun ((d * t - (s - 3 * Δ / 2)) / Δ)) =
      d * ∫ u in (A / d - 2 * (Δ / d))..(B / d + 2 * (Δ / d)),
        SwitchSqrt.bumpFun ((t - (u - 3 * (Δ / d) / 2)) / (Δ / d)) := by
    have := congrArg (d * ·) hsub.symm
    simpa only [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] using this
  rw [h1, ← mul_assoc]
  congr 1
  have hbm : bumpMass ≠ 0 := bumpMass_pos.ne'
  field_simp [hd.ne', hΔ.ne', hbm]

lemma trapBumpC_scale {d : ℝ} (hd : 0 < d) {Δ : ℝ} (hΔ : 0 < Δ) (A B t : ℝ) :
    trapBumpC A B Δ (d * t) = trapBumpC (A / d) (B / d) (Δ / d) t := by
  unfold trapBumpC; rw [trapBump_scale hd hΔ]

lemma h5TripleDivisorMain_norm_trapBumpC_le_one {A B Δ : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (t : ℝ) :
    ‖trapBumpC A B Δ t‖ ≤ 1 := by
  unfold trapBumpC
  rw [Complex.norm_real, Real.norm_of_nonneg (trapBump_nonneg hAB hΔ t)]
  exact trapBump_le_one hAB hΔ t


lemma eventually_log_add_one_rpow_le (K : ℝ) (_hK : 0 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → (Real.log x + 1) ^ K ≤ x ^ η := by
  let m : ℕ := Nat.ceil K + 1
  have hm_ge : K ≤ (m : ℝ) := by
    have : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    dsimp only [m]; push_cast; linarith
  have hm_pos : 0 < m := by dsimp only [m]; omega
  let α : ℝ := η / (m : ℝ)
  have hα : 0 < α := div_pos hη (by exact_mod_cast hm_pos)
  have htend : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    have h2 : Tendsto (fun y : ℝ => Real.log y / y) atTop (nhds 0) := by
      simpa using h1
    have hpow : Tendsto (fun x : ℝ => x ^ α) atTop atTop := tendsto_rpow_atTop hα
    have hcomp := h2.comp hpow
    have hscale : Tendsto (fun x : ℝ => (1 / α) * (Real.log (x ^ α) / x ^ α)) atTop (nhds 0) := by
      simpa using hcomp.const_mul (1 / α)
    refine hscale.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_rpow hx]; field_simp [hα.ne']
  have hev1 : ∀ᶠ x : ℝ in atTop, Real.log x / x ^ α < 1 / 2 :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ α :=
    (tendsto_rpow_atTop hα).eventually_ge_atTop (2 : ℝ)
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp ((hev1.and hev2).and (eventually_ge_atTop (16 : ℝ)))
  refine ⟨max 16 x₁, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨⟨hdiv, h2le⟩, hx16⟩ := hx₁ x ((le_max_right 16 x₁).trans hx)
  have hx_pos : 0 < x := by linarith
  have hxa_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  have hlog_le : Real.log x ≤ (1 / 2) * x ^ α := by
    have := (div_lt_iff₀ hxa_pos).mp hdiv; linarith
  have hlog1 : Real.log x + 1 ≤ x ^ α := by linarith
  have hlog1_ge1 : 1 ≤ Real.log x + 1 := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
  calc
    (Real.log x + 1) ^ K ≤ (Real.log x + 1) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1_ge1 hm_ge
    _ ≤ (x ^ α) ^ (m : ℝ) := Real.rpow_le_rpow (by linarith) hlog1 (by exact_mod_cast hm_pos.le)
    _ = x ^ η := by
        rw [← Real.rpow_mul hx_pos.le]; congr 1; dsimp only [α]; field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm_pos.ne']


lemma eventually_y0Param_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → y0Param x ≤ x ^ η := by
  have hLL : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp ((hLL.eventually_ge_atTop (1 / η)).and (eventually_ge_atTop (16 : ℝ)))
  refine ⟨max 16 x₁, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨hge, hx16⟩ := hx₁ x ((le_max_right 16 x₁).trans hx)
  have hLLpos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by positivity) hge
  have hexp : 1 / Real.log (Real.log x) ≤ η := by
    rw [div_le_iff₀ hLLpos]
    have := (div_le_iff₀ hη).mp hge; linarith
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp



lemma card_four_factorizations_le {n : ℕ} (hn : 1 ≤ n) (M_fin I₁ I₂ I₃ : Finset ℕ) :
    (∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
      if m * n₁ * n₂ * n₃ = n then (1 : ℝ) else 0) ≤ (n.divisors.card : ℝ) ^ 3 := by
  let S := (M_fin ×ˢ (I₁ ×ˢ (I₂ ×ˢ I₃))).filter (fun x => x.1 * x.2.1 * x.2.2.1 * x.2.2.2 = n)
  have hsum_eq :
      (∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
        if m * n₁ * n₂ * n₃ = n then (1 : ℝ) else 0) = (S.card : ℝ) := by
    dsimp only [S]
    conv_rhs => rw [← mul_one (((M_fin ×ˢ (I₁ ×ˢ (I₂ ×ˢ I₃))).filter
      (fun x => x.1 * x.2.1 * x.2.2.1 * x.2.2.2 = n)).card : ℝ), ← nsmul_eq_mul, ← sum_const]
    simp only [sum_filter, sum_product]
  rw [hsum_eq]
  let f : ℕ × (ℕ × (ℕ × ℕ)) → ℕ × (ℕ × ℕ) := fun x => (x.1, (x.2.1, x.2.2.1))
  have hinj : Set.InjOn f (S : Set (ℕ × (ℕ × (ℕ × ℕ)))) := by
    rintro ⟨m₁, ⟨a₁, ⟨b₁, c₁⟩⟩⟩ h₁ ⟨m₂, ⟨a₂, ⟨b₂, c₂⟩⟩⟩ h₂ heq
    have hm : m₁ = m₂ := congrArg Prod.fst heq
    have ha : a₁ = a₂ := congrArg (fun t => t.2.1) heq
    have hb : b₁ = b₂ := congrArg (fun t => t.2.2) heq
    subst hm; subst ha; subst hb
    have e1 := (mem_filter.mp h₁).2
    have e2 := (mem_filter.mp h₂).2
    have hpos : 0 < m₁ * a₁ * b₁ := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at e1; omega
    have hc : c₁ = c₂ := Nat.eq_of_mul_eq_mul_left hpos (e1.trans e2.symm)
    subst hc; rfl
  have hsub : S.image f ⊆ n.divisors ×ˢ (n.divisors ×ˢ n.divisors) := by
    intro y hy
    obtain ⟨⟨m, ⟨a, ⟨b, c⟩⟩⟩, hx, rfl⟩ := mem_image.mp hy
    have hmul : m * a * b * c = n := (mem_filter.mp hx).2
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨a * b * c, by rw [← hmul]; ring⟩, by omega⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨m * b * c, by rw [← hmul]; ring⟩, by omega⟩,
        Nat.mem_divisors.mpr ⟨⟨m * a * c, by rw [← hmul]; ring⟩, by omega⟩⟩⟩
  have hcard : S.card ≤ n.divisors.card ^ 3 := by
    calc S.card = (S.image f).card := (card_image_of_injOn hinj).symm
      _ ≤ (n.divisors ×ˢ (n.divisors ×ˢ n.divisors)).card := card_le_card hsub
      _ = n.divisors.card ^ 3 := by simp only [card_product]; ring
  exact_mod_cast hcard


def conv4 (M_fin I₁ I₂ I₃ : Finset ℕ) (α w₁ w₂ w₃ : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
    if m * n₁ * n₂ * n₃ = n then α m * w₁ n₁ * w₂ n₂ * w₃ n₃ else 0

lemma sum_conv4_apWeightC (a : ℤ) (q X : ℕ) (M_fin I₁ I₂ I₃ : Finset ℕ) (α w₁ w₂ w₃ : ℕ → ℂ)
    (hpos : ∀ m ∈ M_fin, ∀ n₁ ∈ I₁, ∀ n₂ ∈ I₂, ∀ n₃ ∈ I₃, 1 ≤ m * n₁ * n₂ * n₃ ∧ m * n₁ * n₂ * n₃ ≤ X) :
    (∑ m ∈ M_fin, α m * ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
        w₁ n₁ * w₂ n₂ * w₃ n₃ * apWeightC a q (m * n₁ * n₂ * n₃)) =
    ∑ n ∈ Finset.Icc 1 X, conv4 M_fin I₁ I₂ I₃ α w₁ w₂ w₃ n * apWeightC a q n := by
  unfold conv4
  have h1 :
      (∑ n ∈ Finset.Icc 1 X,
        (∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
          if m * n₁ * n₂ * n₃ = n then α m * w₁ n₁ * w₂ n₂ * w₃ n₃ else 0) * apWeightC a q n) =
      ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
        if m * n₁ * n₂ * n₃ = n then α m * w₁ n₁ * w₂ n₂ * w₃ n₃ * apWeightC a q n else 0 := by
    refine sum_congr rfl fun n _ => ?_
    simp_rw [sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring
  rw [h1]
  have hswap :
      (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
        if m * n₁ * n₂ * n₃ = n then α m * w₁ n₁ * w₂ n₂ * w₃ n₃ * apWeightC a q n else 0) =
      ∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, ∑ n ∈ Finset.Icc 1 X,
        if m * n₁ * n₂ * n₃ = n then α m * w₁ n₁ * w₂ n₂ * w₃ n₃ * apWeightC a q n else 0 := by
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
  rw [hswap]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum]; refine sum_congr rfl fun n₁ hn₁ => ?_
  rw [mul_sum]; refine sum_congr rfl fun n₂ hn₂ => ?_
  rw [mul_sum]; refine sum_congr rfl fun n₃ hn₃ => ?_
  have hmem : m * n₁ * n₂ * n₃ ∈ Finset.Icc 1 X := mem_Icc.mpr (hpos m hm n₁ hn₁ n₂ hn₂ n₃ hn₃)
  rw [Finset.sum_ite_eq (Finset.Icc 1 X) (m * n₁ * n₂ * n₃)]
  simp only [hmem, ↓reduceIte]; ring

lemma norm_conv4_le {n : ℕ} (hn : 1 ≤ n) (M_fin I₁ I₂ I₃ : Finset ℕ) (α w₁ w₂ w₃ : ℕ → ℂ)
    {B_α B₁ B₂ B₃ : ℝ} {k_α k₁ k₂ k₃ : ℕ}
    (hBα : 0 ≤ B_α) (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂) (hB3 : 0 ≤ B₃)
    (hα : ∀ m ∈ M_fin, ‖α m‖ ≤ B_α * (m.divisors.card : ℝ) ^ k_α)
    (hw1 : ∀ n₁ ∈ I₁, ‖w₁ n₁‖ ≤ B₁ * (n₁.divisors.card : ℝ) ^ k₁)
    (hw2 : ∀ n₂ ∈ I₂, ‖w₂ n₂‖ ≤ B₂ * (n₂.divisors.card : ℝ) ^ k₂)
    (hw3 : ∀ n₃ ∈ I₃, ‖w₃ n₃‖ ≤ B₃ * (n₃.divisors.card : ℝ) ^ k₃) :
    ‖conv4 M_fin I₁ I₂ I₃ α w₁ w₂ w₃ n‖ ≤
      (B_α * B₁ * B₂ * B₃) * (n.divisors.card : ℝ) ^ (k_α + k₁ + k₂ + k₃ + 3) := by
  unfold conv4
  have hdiv_le {d : ℕ} (hd : d ∣ n) : (d.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega) hd)
  calc
    ‖∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
        if m * n₁ * n₂ * n₃ = n then α m * w₁ n₁ * w₂ n₂ * w₃ n₃ else 0‖
      ≤ ∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
          ((B_α * B₁ * B₂ * B₃) * (n.divisors.card : ℝ) ^ (k_α + k₁ + k₂ + k₃)) *
            (if m * n₁ * n₂ * n₃ = n then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m hm =>
          (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ =>
          (norm_sum_le _ _).trans (sum_le_sum fun n₂ hn₂ =>
          (norm_sum_le _ _).trans (sum_le_sum fun n₃ hn₃ => ?_))))
        by_cases hmul : m * n₁ * n₂ * n₃ = n
        · simp only [eq_true hmul, ↓reduceIte, mul_one, norm_mul]
          have hm_d : m ∣ n := ⟨n₁ * n₂ * n₃, by rw [← hmul]; ring⟩
          have h1_d : n₁ ∣ n := ⟨m * n₂ * n₃, by rw [← hmul]; ring⟩
          have h2_d : n₂ ∣ n := ⟨m * n₁ * n₃, by rw [← hmul]; ring⟩
          have h3_d : n₃ ∣ n := ⟨m * n₁ * n₂, by rw [← hmul]; ring⟩
          have eα := (hα m hm).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le hm_d) k_α) hBα)
          have e1 := (hw1 n₁ hn₁).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le h1_d) k₁) hB1)
          have e2 := (hw2 n₂ hn₂).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le h2_d) k₂) hB2)
          have e3 := (hw3 n₃ hn₃).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le h3_d) k₃) hB3)
          calc
            ‖α m‖ * ‖w₁ n₁‖ * ‖w₂ n₂‖ * ‖w₃ n₃‖
              ≤ (B_α * (n.divisors.card : ℝ) ^ k_α) * (B₁ * (n.divisors.card : ℝ) ^ k₁) *
                  (B₂ * (n.divisors.card : ℝ) ^ k₂) * (B₃ * (n.divisors.card : ℝ) ^ k₃) :=
                mul_le_mul (mul_le_mul (mul_le_mul eα e1 (norm_nonneg _) (by positivity)) e2
                  (norm_nonneg _) (by positivity)) e3 (norm_nonneg _) (by positivity)
            _ = (B_α * B₁ * B₂ * B₃) * (n.divisors.card : ℝ) ^ (k_α + k₁ + k₂ + k₃) := by
                simp only [pow_add]; ring
        · simp only [hmul, ↓reduceIte, norm_zero, mul_zero, le_refl]
    _ = ((B_α * B₁ * B₂ * B₃) * (n.divisors.card : ℝ) ^ (k_α + k₁ + k₂ + k₃)) *
          (∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
            if m * n₁ * n₂ * n₃ = n then (1 : ℝ) else 0) := by
        simp only [← mul_sum]
    _ ≤ ((B_α * B₁ * B₂ * B₃) * (n.divisors.card : ℝ) ^ (k_α + k₁ + k₂ + k₃)) *
          ((n.divisors.card : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (card_four_factorizations_le hn M_fin I₁ I₂ I₃) (by positivity)
    _ = (B_α * B₁ * B₂ * B₃) * (n.divisors.card : ℝ) ^ (k_α + k₁ + k₂ + k₃ + 3) := by
        rw [mul_assoc, ← pow_add]

lemma sum_norm_conv4_le (X : ℕ) (M_fin I₁ I₂ I₃ : Finset ℕ) (α w₁ w₂ w₃ : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 X, ‖conv4 M_fin I₁ I₂ I₃ α w₁ w₂ w₃ n‖) ≤
      (∑ m ∈ M_fin, ‖α m‖) * (∑ n₁ ∈ I₁, ‖w₁ n₁‖) * (∑ n₂ ∈ I₂, ‖w₂ n₂‖) * (∑ n₃ ∈ I₃, ‖w₃ n₃‖) := by
  unfold conv4
  calc
    (∑ n ∈ Finset.Icc 1 X, ‖∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
        if m * n₁ * n₂ * n₃ = n then α m * w₁ n₁ * w₂ n₂ * w₃ n₃ else 0‖)
      ≤ ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
          if m * n₁ * n₂ * n₃ = n then ‖α m‖ * ‖w₁ n₁‖ * ‖w₂ n₂‖ * ‖w₃ n₃‖ else 0 := by
        refine sum_le_sum fun n _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => ?_))))
        split_ifs <;> simp
    _ = ∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, ∑ n ∈ Finset.Icc 1 X,
          if m * n₁ * n₂ * n₃ = n then ‖α m‖ * ‖w₁ n₁‖ * ‖w₂ n₂‖ * ‖w₃ n₃‖ else 0 := by
        rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃, ‖α m‖ * ‖w₁ n₁‖ * ‖w₂ n₂‖ * ‖w₃ n₃‖ := by
        refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs <;> [exact le_rfl; positivity]
    _ = (∑ m ∈ M_fin, ‖α m‖) * (∑ n₁ ∈ I₁, ‖w₁ n₁‖) * (∑ n₂ ∈ I₂, ‖w₂ n₂‖) * (∑ n₃ ∈ I₃, ‖w₃ n₃‖) := by
        have h12 : (∑ m ∈ M_fin, ‖α m‖) * (∑ n₁ ∈ I₁, ‖w₁ n₁‖) =
            ∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ‖α m‖ * ‖w₁ n₁‖ := by
          rw [sum_mul]; exact sum_congr rfl fun _ _ => mul_sum _ _ _
        rw [h12, sum_mul]
        have h123 : (∑ m ∈ M_fin, (∑ n₁ ∈ I₁, ‖α m‖ * ‖w₁ n₁‖) * (∑ n₂ ∈ I₂, ‖w₂ n₂‖)) =
            ∑ m ∈ M_fin, ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ‖α m‖ * ‖w₁ n₁‖ * ‖w₂ n₂‖ := by
          refine sum_congr rfl fun _ _ => ?_
          rw [sum_mul]; exact sum_congr rfl fun _ _ => mul_sum _ _ _
        rw [h123, sum_mul]
        refine sum_congr rfl fun _ _ => ?_
        rw [sum_mul]; refine sum_congr rfl fun _ _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm



private lemma sqrt_sum_divisors_sq_le' (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X) :
    let M : ℕ := X + a.natAbs
    let L : ℝ := Real.log (M : ℝ) + 1
    let I_ne := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
    Real.sqrt (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) ≤
      2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) := by
  intro M L I_ne
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hXM : (X : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show X ≤ M by dsimp only [M]; omega)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
  have hlogX_le : Real.log (X : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith [Real.log_le_log (by exact_mod_cast hX) hXM]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_ne
    (fun n => (n.divisors.card : ℝ) ^ (2 * k))
    (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)
  have hA : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ (2 * k)) ^ 2) ≤ (M : ℝ) * L ^ (2 ^ (4 * k)) := by
    have heq : ∀ n : ℕ, ((n.divisors.card : ℝ) ^ (2 * k)) ^ 2 = (n.divisors.card : ℝ) ^ (4 * k) := fun n => by
      rw [← pow_mul]; congr 1; ring
    simp_rw [heq]
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ))]
    calc
      (∑ n ∈ I_ne, (n.divisors.card : ℝ) ^ (4 * k))
        ≤ ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (4 * k) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ (4 * k)) := sum_divisors_pow_le_log (4 * k) hX
      _ ≤ (M : ℝ) * L ^ (2 ^ (4 * k)) :=
          mul_le_mul hXM (pow_le_pow_left₀ hlogX_nn hlogX_le _) (by positivity) (Nat.cast_nonneg _)
  have hB : (∑ n ∈ I_ne, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ^ 2) ≤ 2 * (M : ℝ) * L ^ (2 ^ 8) := by
    have heq : ∀ n : ℕ, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ^ 2 =
        (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8 := fun n => by rw [← pow_mul]
    simp_rw [heq]
    exact sum_shifted_divisors_pow_le 8 a hX
  let Le : ℝ := L ^ (2 ^ (4 * k) + 2 ^ 8)
  have hLe_nn : 0 ≤ Le := pow_nonneg (by linarith) _
  have hLe_ge1 : 1 ≤ Le := one_le_pow₀ hL1
  have hLpow : Le ≤ Le ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLe_nn hLe_ge1
  have hrew : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) =
      ∑ n ∈ I_ne, (n.divisors.card : ℝ) ^ (2 * k) * (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4 := by
    refine sum_congr rfl fun n _ => by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  have hprod_le : (∑ n ∈ I_ne, (n.divisors.card : ℝ) ^ (2 * k) *
      (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ^ 2 ≤ (2 * (M : ℝ) * Le) ^ 2 := by
    have h1 : ((M : ℝ) * L ^ (2 ^ (4 * k))) * (2 * (M : ℝ) * L ^ (2 ^ 8)) = 2 * (M : ℝ) ^ 2 * Le := by
      have hr : ∀ a b c : ℝ, (a * b) * (2 * a * c) = 2 * a ^ 2 * (b * c) := fun _ _ _ => by ring
      dsimp only [Le]; rw [hr, ← pow_add]
    have h2 : (2 * (M : ℝ) * Le) ^ 2 = 4 * (M : ℝ) ^ 2 * Le ^ 2 :=
      (fun a b : ℝ => (by ring : (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2)) (M : ℝ) Le
    have hnn1 : 0 ≤ (M : ℝ) ^ 2 * Le := mul_nonneg (sq_nonneg _) hLe_nn
    have h4m : 0 ≤ 4 * (M : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hM_L4k_nn : 0 ≤ (M : ℝ) * L ^ (2 ^ (4 * k)) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    calc
      _ ≤ ((M : ℝ) * L ^ (2 ^ (4 * k))) * (2 * (M : ℝ) * L ^ (2 ^ 8)) :=
          hcs.trans (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) hM_L4k_nn)
      _ = 2 * (M : ℝ) ^ 2 * Le := h1
      _ ≤ 4 * (M : ℝ) ^ 2 * Le := by linarith only [hnn1]
      _ ≤ 4 * (M : ℝ) ^ 2 * Le ^ 2 := mul_le_mul_of_nonneg_left hLpow h4m
      _ = (2 * (M : ℝ) * Le) ^ 2 := h2.symm
  have h2MLe_nn : 0 ≤ 2 * (M : ℝ) * Le := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M)) hLe_nn
  have h4M_nn : (0 : ℝ) ≤ 4 * (M : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg M)
  have h2sMLe_nn : 0 ≤ 2 * Real.sqrt (M : ℝ) * Le := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hLe_nn
  have hsum_le : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) ≤
      (2 * Real.sqrt (M : ℝ) * Le) ^ 2 := by
    rw [hrew]
    have h1 := (Real.le_sqrt_of_sq_le hprod_le).trans_eq (Real.sqrt_sq h2MLe_nn)
    have h2 : (2 * Real.sqrt (M : ℝ) * Le) ^ 2 = 4 * (M : ℝ) * Le ^ 2 := by
      have hr : ∀ a b : ℝ, (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := fun _ _ => by ring
      rw [hr, Real.sq_sqrt (Nat.cast_nonneg M)]
    have hnn2 : 0 ≤ (M : ℝ) * Le := mul_nonneg (Nat.cast_nonneg M) hLe_nn
    rw [h2]
    exact h1.trans ((by linarith only [hnn2] : 2 * (M : ℝ) * Le ≤ 4 * (M : ℝ) * Le).trans
      (mul_le_mul_of_nonneg_left hLpow h4M_nn))
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq h2sMLe_nn)





theorem sum_apWeightC_l1_err_le (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X)
    {Q₁ Q₂ : ℝ} (hQ₁ : 1 / 2 ≤ Q₁) (hQ₂ : 1 / 2 ≤ Q₂)
    (f : ℕ → ℂ) {C_f E_1 : ℝ} (hCf : 0 ≤ C_f) (hE1 : 0 ≤ E_1)
    (hf : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ C_f * ((n.divisors.card : ℝ) ^ k))
    (hl1 : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤ E_1) :
    let M : ℕ := X + a.natAbs
    let L : ℝ := Real.log (M : ℝ) + 1
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q₁ * q₂) n‖) ≤
      C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂) +
      2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) +
      4 * (Real.log (2 * Q₁) + 1) ^ 2 * (Real.log (2 * Q₂) + 1) ^ 2 * E_1 := by
  intro M L
  let Q1F := (dyadicIoc Q₁).filter (fun q => Nat.Coprime q a.natAbs)
  let Q2F := (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs)

  have hsplit :
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q₁ * q₂) n‖) ≤
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, ∑ n ∈ Finset.Icc 1 X,
        if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
    have heach (q₁ q₂ : ℕ) :
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q₁ * q₂) n‖ ≤
        (∑ n ∈ Finset.Icc 1 X, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
        ((1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 X, ‖f n * apWeightC a (q₁ * q₂) n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 X, ((if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
              ((1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * ‖f n‖) := by
            refine sum_le_sum fun n _ => ?_
            rw [norm_mul]
            have hle := mul_le_mul_of_nonneg_left (norm_apWeightC_le_elem a (q₁ * q₂) n) (norm_nonneg (f n))
            split_ifs at hle ⊢ <;> linarith
        _ = _ := by rw [sum_add_distrib, mul_sum]
    calc
      _ ≤ ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F,
            ((∑ n ∈ Finset.Icc 1 X, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
              ((1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖)) :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => heach _ _
      _ = _ := by simp only [sum_add_distrib, ← sum_mul]

  have hphi_bd :
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
      4 * (Real.log (2 * Q₁) + 1) ^ 2 * (Real.log (2 * Q₂) + 1) ^ 2 * E_1 := by
    have hq : (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) ≤
        4 * (Real.log (2 * Q₁) + 1) ^ 2 * (Real.log (2 * Q₂) + 1) ^ 2 := by
      have hsub : (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) ≤
          ∑ q₁ ∈ dyadicIoc Q₁, ∑ q₂ ∈ dyadicIoc Q₂, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ) :=
        (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => by positivity).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sum_nonneg fun _ _ => by positivity)
      exact hsub.trans ((sum_dyadic_pair_inv_totient_le hQ₁ hQ₂).trans_eq (by ring))
    exact mul_le_mul hq hl1 (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

  have hcong_bd :
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, ∑ n ∈ Finset.Icc 1 X,
        if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
      C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂) +
      2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) := by
    have hswap :
        (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, ∑ n ∈ Finset.Icc 1 X,
          if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) =
        ∑ n ∈ Finset.Icc 1 X, ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F,
          if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0 := by
      calc _ = ∑ q₁ ∈ Q1F, ∑ n ∈ Finset.Icc 1 X, ∑ q₂ ∈ Q2F,
              if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0 := sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    rw [hswap, ← sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n : ℕ => (n : ℤ) = a)]

    have hna :
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
          ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
        C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂) := by
      have hcard_q (Q : ℝ) (hQ : 1 / 2 ≤ Q) : ((dyadicIoc Q).card : ℝ) ≤ 2 * Q := by
        have hle : (dyadicIoc Q).card ≤ ⌊2 * Q⌋₊ := by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega
        exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
      have hsub_sing : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) ⊆ {a.natAbs} := by
        intro n hn; rw [mem_singleton]; have := (mem_filter.mp hn).2; omega
      by_cases hmem : a.natAbs ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a)
      · rw [Subset.antisymm hsub_sing (singleton_subset_iff.mpr hmem), sum_singleton]
        have hfn := hf a.natAbs (mem_filter.mp hmem).1
        calc
          _ ≤ ∑ _q₁ ∈ Q1F, ∑ _q₂ ∈ Q2F, ‖f a.natAbs‖ :=
              sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact norm_nonneg _]
          _ = (Q1F.card : ℝ) * (Q2F.card : ℝ) * ‖f a.natAbs‖ := by simp only [sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * Q₁) * (2 * Q₂) * (C_f * ((a.natAbs.divisors.card : ℝ) ^ k)) :=
              mul_le_mul (mul_le_mul ((Nat.cast_le.mpr (card_filter_le _ _)).trans (hcard_q Q₁ hQ₁))
                ((Nat.cast_le.mpr (card_filter_le _ _)).trans (hcard_q Q₂ hQ₂))
                (Nat.cast_nonneg _) (by positivity)) hfn (norm_nonneg _) (by positivity)
          _ = C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂) := by ring
      · have hemp : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro n hn; exact hmem (mem_singleton.mp (hsub_sing hn) ▸ hn)
        rw [hemp, sum_empty]; positivity

    let I_ne := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
    have hne :
        (∑ n ∈ I_ne, ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F,
            if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
        2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) := by
      have hterm (n : ℕ) (hn : n ∈ I_ne) :
          (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
          ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) := by
        have hnea := (mem_filter.mp hn).2
        let m : ℕ := ((n : ℤ) - a).natAbs
        have hm1 : 1 ≤ m := by dsimp only [m]; omega
        have hdvd_iff (q₁ q₂ : ℕ) : (((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a)) ↔ q₁ * q₂ ∣ m := Int.natCast_dvd
        calc
          _ ≤ ∑ q₁ ∈ dyadicIoc Q₁, ∑ q₂ ∈ dyadicIoc Q₂, if q₁ * q₂ ∣ m then ‖f n‖ else 0 := by
              have h1 : (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) =
                  ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if q₁ * q₂ ∣ m then ‖f n‖ else 0 :=
                sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [hdvd_iff]
              rw [h1]
              exact (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                fun _ _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]).trans
                (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
                  sum_nonneg fun _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
          _ = (((dyadicIoc Q₁ ×ˢ dyadicIoc Q₂).filter (fun qr => qr.1 * qr.2 ∣ m)).card : ℝ) * ‖f n‖ := by
              rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul]
          _ ≤ ((m.divisors.card : ℝ) ^ 2) * ‖f n‖ :=
              mul_le_mul_of_nonneg_right (card_pairs_mul_dvd_le hm1) (norm_nonneg _)
          _ = ‖f n‖ * ((m.divisors.card : ℝ) ^ 2) := mul_comm _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_ne
        (fun n => Real.sqrt ‖f n‖)
        (fun n => Real.sqrt ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))
      have hsum_eq :
          (∑ n ∈ I_ne, Real.sqrt ‖f n‖ * (Real.sqrt ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))) =
          ∑ n ∈ I_ne, ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) := by
        refine sum_congr rfl fun n _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have h1_le : (∑ n ∈ I_ne, (Real.sqrt ‖f n‖) ^ 2) ≤ E_1 := by
        have hsq : ∀ n ∈ I_ne, (Real.sqrt ‖f n‖) ^ 2 = ‖f n‖ := fun n _ => Real.sq_sqrt (norm_nonneg _)
        rw [sum_congr rfl hsq]
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans hl1
      have h2_le :
          (∑ n ∈ I_ne, (Real.sqrt ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) ≤
          C_f * ∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun n hn => ?_
        have hnI := (mem_filter.mp hn).1
        have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) ^ k := by
          have h1 : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by have := (mem_Icc.mp hnI).1; omega⟩⟩
          exact one_le_pow₀ (by exact_mod_cast h1)
        have hfk : ‖f n‖ ≤ C_f * ((n.divisors.card : ℝ) ^ k) ^ 2 :=
          (hf n hnI).trans (mul_le_mul_of_nonneg_left (by rw [sq]; exact le_mul_of_one_le_right (by positivity) htau1) hCf)
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _), mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hfk (by positivity)
      have hsqrt2 :
          Real.sqrt (∑ n ∈ I_ne, (Real.sqrt ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) ≤
          Real.sqrt C_f * (2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8)) := by
        calc
          _ ≤ Real.sqrt (C_f * ∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) :=
              Real.sqrt_le_sqrt h2_le
          _ = Real.sqrt C_f * Real.sqrt (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) :=
              Real.sqrt_mul hCf _
          _ ≤ Real.sqrt C_f * (2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8)) :=
              mul_le_mul_of_nonneg_left (sqrt_sum_divisors_sq_le' k a hX) (Real.sqrt_nonneg _)
      have hlin_cs :
          (∑ n ∈ I_ne, ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ≤
          Real.sqrt E_1 * (Real.sqrt C_f * (2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8))) := by
        rw [← hsum_eq]
        have hsq_le :
            (∑ n ∈ I_ne, Real.sqrt ‖f n‖ * (Real.sqrt ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))) ^ 2 ≤
            (Real.sqrt E_1 * Real.sqrt (∑ n ∈ I_ne, (Real.sqrt ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hE1, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
          exact hcs.trans (mul_le_mul_of_nonneg_right h1_le (sum_nonneg fun _ _ => sq_nonneg _))
        exact ((Real.le_sqrt_of_sq_le hsq_le).trans_eq
          (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).trans
          (mul_le_mul_of_nonneg_left hsqrt2 (Real.sqrt_nonneg _))
      have hrew_cs : ∀ a b c d : ℝ, a * (b * (2 * c * d)) = 2 * a * b * c * d := fun _ _ _ _ => by ring
      exact (sum_le_sum hterm).trans (hlin_cs.trans_eq (hrew_cs _ _ _ _))
    exact add_le_add hna hne
  exact hsplit.trans (add_le_add hcong_bd hphi_bd)






end
end Conjectures.Goldbach.Maynard11over21.TripleDivisor
