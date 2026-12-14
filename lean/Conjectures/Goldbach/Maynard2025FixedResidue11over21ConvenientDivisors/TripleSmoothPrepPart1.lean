import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Range1
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorSmooth
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorSieve





















namespace Conjectures.Goldbach.Maynard11over21.TripleSmooth

open Finset Filter
open scoped BigOperators Classical

noncomputable section




lemma trapBump_scale {d : ℝ} (hd : 0 < d) {Δ : ℝ} (hΔ : 0 < Δ) (A B t : ℝ) :
    TripleDivisor.trapBump A B Δ (d * t) = TripleDivisor.trapBump (A / d) (B / d) (Δ / d) t := by
  unfold TripleDivisor.trapBump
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
  have hbm : TripleDivisor.bumpMass ≠ 0 := TripleDivisor.bumpMass_pos.ne'
  field_simp [hd.ne', hΔ.ne', hbm]

lemma trapBumpC_scale {d : ℝ} (hd : 0 < d) {Δ : ℝ} (hΔ : 0 < Δ) (A B t : ℝ) :
    TripleDivisor.trapBumpC A B Δ (d * t) = TripleDivisor.trapBumpC (A / d) (B / d) (Δ / d) t := by
  unfold TripleDivisor.trapBumpC; rw [trapBump_scale hd hΔ]

lemma norm_trapBumpC_le_one {A B Δ : ℝ} (hAB : A ≤ B) (hΔ : 0 < Δ) (t : ℝ) :
    ‖TripleDivisor.trapBumpC A B Δ t‖ ≤ 1 := by
  unfold TripleDivisor.trapBumpC
  rw [Complex.norm_real, Real.norm_of_nonneg (TripleDivisor.trapBump_nonneg hAB hΔ t)]
  exact TripleDivisor.trapBump_le_one hAB hΔ t


lemma eventually_log_add_one_rpow_le (K : ℝ) (_hK : 0 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → (Real.log x + 1) ^ K ≤ x ^ η := by
  let m : ℕ := Nat.ceil K + 1
  have hm_ge : K ≤ (m : ℝ) := by
    have : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    dsimp only [m]; push_cast; linarith only [this]
  have hm_pos : 0 < m := by dsimp only [m]; omega
  let α : ℝ := η / (m : ℝ)
  have hα : 0 < α := div_pos hη (by exact_mod_cast hm_pos)
  have htend : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    have h2 : Tendsto (fun y : ℝ => Real.log y / y) atTop (nhds 0) := by simpa using h1
    have hcomp := h2.comp (tendsto_rpow_atTop hα)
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
  have hx_pos : 0 < x := by linarith only [hx16]
  have hxa_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  have hlog_le : Real.log x ≤ (1 / 2) * x ^ α := by
    have := (div_lt_iff₀ hxa_pos).mp hdiv; linarith only [this]
  have hlog1 : Real.log x + 1 ≤ x ^ α := by linarith only [hlog_le, h2le]
  have hlog1_ge1 : 1 ≤ Real.log x + 1 := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ x by linarith only [hx16])]
  calc
    (Real.log x + 1) ^ K ≤ (Real.log x + 1) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1_ge1 hm_ge
    _ ≤ (x ^ α) ^ (m : ℝ) := Real.rpow_le_rpow (by linarith only [hlog1_ge1]) hlog1 (by exact_mod_cast hm_pos.le)
    _ = x ^ η := by
        rw [← Real.rpow_mul hx_pos.le]; congr 1; dsimp only [α]
        field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm_pos.ne']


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
    have := (div_le_iff₀ hη).mp hge; linarith only [this]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) hexp


lemma eventually_const_le_rpow (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → C ≤ x ^ η := by
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).eventually_ge_atTop C).and (eventually_ge_atTop (16 : ℝ)))
  exact ⟨max 16 x₁, le_max_left _ _, fun x hx => (hx₁ x ((le_max_right 16 x₁).trans hx)).1⟩


def conv3 (I_K I_M I_L : Finset ℕ) (η β w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
    if k * m * ℓ = n then η k * β m * w ℓ else 0

lemma card_three_factorizations_le {n : ℕ} (hn : 1 ≤ n) (I_K I_M I_L : Finset ℕ) :
    (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, if k * m * ℓ = n then (1 : ℝ) else 0) ≤
      (n.divisors.card : ℝ) ^ 2 := by
  let S := (I_K ×ˢ (I_M ×ˢ I_L)).filter (fun x => x.1 * x.2.1 * x.2.2 = n)
  have hsum_eq :
      (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, if k * m * ℓ = n then (1 : ℝ) else 0) = (S.card : ℝ) := by
    change _ = (((I_K ×ˢ (I_M ×ˢ I_L)).filter (fun x => x.1 * x.2.1 * x.2.2 = n)).card : ℝ)
    rw [← mul_one (((I_K ×ˢ (I_M ×ˢ I_L)).filter (fun x => x.1 * x.2.1 * x.2.2 = n)).card : ℝ),
      ← nsmul_eq_mul, ← sum_const, sum_filter, sum_product]
    refine sum_congr rfl fun _ _ => by rw [sum_product]
  rw [hsum_eq]
  let f : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun x => (x.1, x.2.1)
  have hinj : Set.InjOn f (S : Set (ℕ × (ℕ × ℕ))) := by
    rintro ⟨k₁, ⟨m₁, ℓ₁⟩⟩ h₁ ⟨k₂, ⟨m₂, ℓ₂⟩⟩ h₂ heq
    have hk : k₁ = k₂ := congrArg Prod.fst heq
    have hm : m₁ = m₂ := congrArg Prod.snd heq
    subst hk; subst hm
    have e1 := (mem_filter.mp h₁).2
    have e2 := (mem_filter.mp h₂).2
    have hpos : 0 < k₁ * m₁ := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at e1; omega
    have hℓ : ℓ₁ = ℓ₂ := Nat.eq_of_mul_eq_mul_left hpos (e1.trans e2.symm)
    subst hℓ; rfl
  have hsub : S.image f ⊆ n.divisors ×ˢ n.divisors := by
    intro y hy
    obtain ⟨⟨k, ⟨m, ℓ⟩⟩, hx, rfl⟩ := mem_image.mp hy
    have hmul : k * m * ℓ = n := (mem_filter.mp hx).2
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨m * ℓ, by rw [← hmul]; ring⟩, by omega⟩,
      Nat.mem_divisors.mpr ⟨⟨k * ℓ, by rw [← hmul]; ring⟩, by omega⟩⟩
  have hcard : S.card ≤ n.divisors.card ^ 2 := by
    calc S.card = (S.image f).card := (card_image_of_injOn hinj).symm
      _ ≤ (n.divisors ×ˢ n.divisors).card := card_le_card hsub
      _ = n.divisors.card ^ 2 := by simp only [card_product, sq]
  exact_mod_cast hcard

lemma sum_conv3_apWeightC (a : ℤ) (q X : ℕ) (I_K I_M I_L : Finset ℕ) (η β w : ℕ → ℂ)
    (hpos : ∀ k ∈ I_K, ∀ m ∈ I_M, ∀ ℓ ∈ I_L, 1 ≤ k * m * ℓ ∧ k * m * ℓ ≤ X) :
    (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, η k * β m * w ℓ * apWeightC a q (k * m * ℓ)) =
      ∑ n ∈ Finset.Icc 1 X, conv3 I_K I_M I_L η β w n * apWeightC a q n := by
  unfold conv3
  have h1 :
      (∑ n ∈ Finset.Icc 1 X,
        (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, if k * m * ℓ = n then η k * β m * w ℓ else 0) * apWeightC a q n) =
      ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
        if k * m * ℓ = n then η k * β m * w ℓ * apWeightC a q n else 0 := by
    refine sum_congr rfl fun n _ => ?_
    simp_rw [sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring
  rw [h1]
  have hswap :
      (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
        if k * m * ℓ = n then η k * β m * w ℓ * apWeightC a q n else 0) =
      ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, ∑ n ∈ Finset.Icc 1 X,
        if k * m * ℓ = n then η k * β m * w ℓ * apWeightC a q n else 0 := by
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
  rw [hswap]
  refine sum_congr rfl fun k hk => sum_congr rfl fun m hm => sum_congr rfl fun ℓ hℓ => ?_
  have hmem : k * m * ℓ ∈ Finset.Icc 1 X := mem_Icc.mpr (hpos k hk m hm ℓ hℓ)
  rw [Finset.sum_ite_eq (Finset.Icc 1 X) (k * m * ℓ)]
  simp only [hmem, ↓reduceIte]

lemma norm_conv3_le {n : ℕ} (hn : 1 ≤ n) (I_K I_M I_L : Finset ℕ) (η β w : ℕ → ℂ)
    {B_K B_M B_L : ℝ} {k_K k_M k_L : ℕ}
    (hBK : 0 ≤ B_K) (hBM : 0 ≤ B_M) (hBL : 0 ≤ B_L)
    (hη : ∀ k ∈ I_K, ‖η k‖ ≤ B_K * (k.divisors.card : ℝ) ^ k_K)
    (hβ : ∀ m ∈ I_M, ‖β m‖ ≤ B_M * (m.divisors.card : ℝ) ^ k_M)
    (hw : ∀ ℓ ∈ I_L, ‖w ℓ‖ ≤ B_L * (ℓ.divisors.card : ℝ) ^ k_L) :
    ‖conv3 I_K I_M I_L η β w n‖ ≤
      (B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L + 2) := by
  unfold conv3
  have hdiv_le {d : ℕ} (hd : d ∣ n) : (d.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega) hd)
  calc
    ‖∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, if k * m * ℓ = n then η k * β m * w ℓ else 0‖
      ≤ ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
          ((B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L)) *
            (if k * m * ℓ = n then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk =>
          (norm_sum_le _ _).trans (sum_le_sum fun m hm =>
          (norm_sum_le _ _).trans (sum_le_sum fun ℓ hℓ => ?_)))
        by_cases hmul : k * m * ℓ = n
        · simp only [eq_true hmul, ↓reduceIte, mul_one, norm_mul]
          have eK := (hη k hk).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le ⟨m * ℓ, by rw [← hmul]; ring⟩) k_K) hBK)
          have eM := (hβ m hm).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le ⟨k * ℓ, by rw [← hmul]; ring⟩) k_M) hBM)
          have eL := (hw ℓ hℓ).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_le ⟨k * m, by rw [← hmul]; ring⟩) k_L) hBL)
          calc
            ‖η k‖ * ‖β m‖ * ‖w ℓ‖
              ≤ (B_K * (n.divisors.card : ℝ) ^ k_K) * (B_M * (n.divisors.card : ℝ) ^ k_M) *
                  (B_L * (n.divisors.card : ℝ) ^ k_L) :=
                mul_le_mul (mul_le_mul eK eM (norm_nonneg _) (by positivity)) eL
                  (norm_nonneg _) (by positivity)
            _ = (B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L) := by
                simp only [pow_add]; ring
        · simp only [hmul, ↓reduceIte, norm_zero, mul_zero, le_refl]
    _ = ((B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L)) *
          (∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, if k * m * ℓ = n then (1 : ℝ) else 0) := by
        simp only [← mul_sum]
    _ ≤ ((B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L)) * ((n.divisors.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (card_three_factorizations_le hn I_K I_M I_L) (by positivity)
    _ = (B_K * B_M * B_L) * (n.divisors.card : ℝ) ^ (k_K + k_M + k_L + 2) := by
        rw [mul_assoc, ← pow_add]

lemma sum_norm_conv3_le (X : ℕ) (I_K I_M I_L : Finset ℕ) (η β w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 X, ‖conv3 I_K I_M I_L η β w n‖) ≤
      (∑ k ∈ I_K, ‖η k‖) * (∑ m ∈ I_M, ‖β m‖) * (∑ ℓ ∈ I_L, ‖w ℓ‖) := by
  unfold conv3
  calc
    (∑ n ∈ Finset.Icc 1 X, ‖∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
        if k * m * ℓ = n then η k * β m * w ℓ else 0‖)
      ≤ ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L,
          if k * m * ℓ = n then ‖η k‖ * ‖β m‖ * ‖w ℓ‖ else 0 := by
        refine sum_le_sum fun _ _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => ?_)))
        split_ifs <;> simp
    _ = ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, ∑ n ∈ Finset.Icc 1 X,
          if k * m * ℓ = n then ‖η k‖ * ‖β m‖ * ‖w ℓ‖ else 0 := by
        rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ k ∈ I_K, ∑ m ∈ I_M, ∑ ℓ ∈ I_L, ‖η k‖ * ‖β m‖ * ‖w ℓ‖ := by
        refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
        rw [Finset.sum_ite_eq]; split_ifs <;> [exact le_rfl; positivity]
    _ = (∑ k ∈ I_K, ‖η k‖) * (∑ m ∈ I_M, ‖β m‖) * (∑ ℓ ∈ I_L, ‖w ℓ‖) := by
        have h1 : (∑ k ∈ I_K, ‖η k‖) * (∑ m ∈ I_M, ‖β m‖) =
            ∑ k ∈ I_K, ∑ m ∈ I_M, ‖η k‖ * ‖β m‖ := by
          rw [sum_mul]; exact sum_congr rfl fun _ _ => mul_sum _ _ _
        rw [h1, sum_mul]
        refine sum_congr rfl fun _ _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm



private lemma sqrt_sum_divisors_sq_1d (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X) :
    let M : ℕ := X + a.natAbs
    let L : ℝ := Real.log (M : ℝ) + 1
    let I_ne := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
    Real.sqrt (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) ≤
      2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) := by
  intro M L I_ne
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hXM : (X : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show X ≤ M by dsimp only [M]; omega)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
  have hlogX_le : Real.log (X : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith only [Real.log_le_log (by exact_mod_cast hX) hXM]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_ne
    (fun n => (n.divisors.card : ℝ) ^ (2 * k))
    (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)
  have hA : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ (2 * k)) ^ 2) ≤ (M : ℝ) * L ^ (2 ^ (4 * k)) := by
    have heq : ∀ n : ℕ, ((n.divisors.card : ℝ) ^ (2 * k)) ^ 2 = (n.divisors.card : ℝ) ^ (4 * k) := fun n => by
      rw [← pow_mul]; congr 1; ring
    simp_rw [heq]
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) + 1 := by
      linarith only [Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ))]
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
    exact TripleDivisor.sum_shifted_divisors_pow_le 8 a hX
  let Le : ℝ := L ^ (2 ^ (4 * k) + 2 ^ 8)
  have hLe_nn : 0 ≤ Le := pow_nonneg (by linarith only [hL1]) _
  have hLe_ge1 : 1 ≤ Le := one_le_pow₀ hL1
  have hLpow : Le ≤ Le ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLe_nn hLe_ge1
  have hrew : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) =
      ∑ n ∈ I_ne, (n.divisors.card : ℝ) ^ (2 * k) * (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4 :=
    sum_congr rfl fun _ _ => by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  have hprod_le : (∑ n ∈ I_ne, (n.divisors.card : ℝ) ^ (2 * k) *
      (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ^ 2 ≤ (2 * (M : ℝ) * Le) ^ 2 := by
    have h1 : ((M : ℝ) * L ^ (2 ^ (4 * k))) * (2 * (M : ℝ) * L ^ (2 ^ 8)) = 2 * (M : ℝ) ^ 2 * Le := by
      have hr : ∀ u v w : ℝ, (u * v) * (2 * u * w) = 2 * u ^ 2 * (v * w) := fun _ _ _ => by ring
      dsimp only [Le]; rw [hr, ← pow_add]
    have h2 : (2 * (M : ℝ) * Le) ^ 2 = 4 * (M : ℝ) ^ 2 * Le ^ 2 :=
      (fun u v : ℝ => (by ring : (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2)) (M : ℝ) Le
    have hnn1 : 0 ≤ (M : ℝ) ^ 2 * Le := mul_nonneg (sq_nonneg (M : ℝ)) hLe_nn
    have h4m : 0 ≤ 4 * (M : ℝ) ^ 2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (M : ℝ))
    have hM_L4k_nn : 0 ≤ (M : ℝ) * L ^ (2 ^ (4 * k)) := mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (by linarith only [hL1]) _)
    calc
      _ ≤ ((M : ℝ) * L ^ (2 ^ (4 * k))) * (2 * (M : ℝ) * L ^ (2 ^ 8)) :=
          hcs.trans (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) hM_L4k_nn)
      _ = 2 * (M : ℝ) ^ 2 * Le := h1
      _ ≤ 4 * (M : ℝ) ^ 2 * Le := by linarith only [hnn1]
      _ ≤ 4 * (M : ℝ) ^ 2 * Le ^ 2 := mul_le_mul_of_nonneg_left hLpow h4m
      _ = (2 * (M : ℝ) * Le) ^ 2 := h2.symm
  have h2MLe_nn : 0 ≤ 2 * (M : ℝ) * Le := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M)) hLe_nn
  have h4M_nn : (0 : ℝ) ≤ 4 * (M : ℝ) := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg M)
  have h2sMLe_nn : 0 ≤ 2 * Real.sqrt (M : ℝ) * Le := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hLe_nn
  have hsum_le : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) ≤
      (2 * Real.sqrt (M : ℝ) * Le) ^ 2 := by
    rw [hrew]
    have h1 := (Real.le_sqrt_of_sq_le hprod_le).trans_eq (Real.sqrt_sq h2MLe_nn)
    have h2 : (2 * Real.sqrt (M : ℝ) * Le) ^ 2 = 4 * (M : ℝ) * Le ^ 2 := by
      have hr : ∀ u v : ℝ, (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := fun _ _ => by ring
      rw [hr, Real.sq_sqrt (Nat.cast_nonneg M)]
    have hnn2 : 0 ≤ (M : ℝ) * Le := mul_nonneg (Nat.cast_nonneg M) hLe_nn
    rw [h2]
    exact h1.trans ((by linarith only [hnn2] : 2 * (M : ℝ) * Le ≤ 4 * (M : ℝ) * Le).trans
      (mul_le_mul_of_nonneg_left hLpow h4M_nn))
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq h2sMLe_nn)





theorem sum_apWeightC_l1_err_1d_le (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X)
    {Q : ℝ} (hQ : 1 ≤ Q) (f : ℕ → ℂ) {C_f E_1 : ℝ} (hCf : 0 ≤ C_f) (_hE1 : 0 ≤ E_1)
    (hf : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ C_f * ((n.divisors.card : ℝ) ^ k))
    (hl1 : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤ E_1) :
    let M : ℕ := X + a.natAbs
    let L : ℝ := Real.log (M : ℝ) + 1
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (2 * Q) +
      2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) +
      2 * (Real.log (2 * Q) + 1) ^ 2 * E_1 := by
  intro M L
  let QF := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  have hsplit :
      (∑ q ∈ QF, ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      (∑ q ∈ QF, ∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
      (∑ q ∈ QF, (1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
    have heach (q : ℕ) :
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖ ≤
        (∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
        ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
      calc ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖
          ≤ ∑ n ∈ Finset.Icc 1 X, ‖f n * apWeightC a q n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 X, ((if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
              ((1 : ℝ) / (Nat.totient q : ℝ)) * ‖f n‖) := by
            refine sum_le_sum fun n _ => ?_
            rw [norm_mul]
            have hle := mul_le_mul_of_nonneg_left (TripleDivisor.norm_apWeightC_le_elem a q n) (norm_nonneg (f n))
            split_ifs at hle ⊢ <;> linarith only [hle]
        _ = _ := by rw [sum_add_distrib, mul_sum]
    calc (∑ q ∈ QF, ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖)
        ≤ ∑ q ∈ QF, ((∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
            ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖)) :=
          sum_le_sum fun q _ => heach q
      _ = _ := by simp only [sum_add_distrib, ← sum_mul]
  have hcong :
      (∑ q ∈ QF, ∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) ≤
      C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (2 * Q) +
      2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) := by
    rw [sum_comm, ← sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n : ℕ => (n : ℤ) = a)]
    have hna :
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
          ∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) ≤
        C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (2 * Q) := by
      have hcard_q : (QF.card : ℝ) ≤ 2 * Q := by
        have h1 : QF.card ≤ (dyadicIoc Q).card := card_filter_le _ _
        have h2 : (dyadicIoc Q).card ≤ ⌊2 * Q⌋₊ := by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega
        exact (Nat.cast_le.mpr (h1.trans h2)).trans (Nat.floor_le (by positivity))
      have hsub_sing : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) ⊆ {a.natAbs} := fun n hn => by
        rw [mem_singleton]; have := (mem_filter.mp hn).2; omega
      by_cases hmem : a.natAbs ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a)
      · have heq : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = {a.natAbs} :=
          Subset.antisymm hsub_sing (singleton_subset_iff.mpr hmem)
        rw [heq, sum_singleton]
        have hfn := hf a.natAbs (mem_filter.mp hmem).1
        calc (∑ q ∈ QF, if ((q : ℤ) ∣ ((a.natAbs : ℤ) - a)) then ‖f a.natAbs‖ else 0)
            ≤ ∑ _q ∈ QF, ‖f a.natAbs‖ := sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact norm_nonneg _]
          _ = (QF.card : ℝ) * ‖f a.natAbs‖ := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (2 * Q) * (C_f * ((a.natAbs.divisors.card : ℝ) ^ k)) :=
              mul_le_mul hcard_q hfn (norm_nonneg _) (by positivity)
          _ = C_f * ((a.natAbs.divisors.card : ℝ) ^ k) * (2 * Q) := by ring
      · have hemp : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro n hn; exact hmem (mem_singleton.mp (hsub_sing hn) ▸ hn)
        rw [hemp, sum_empty]; positivity
    have hne :
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) ≤
        2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) := by
      let I_ne := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
      have hterm (n : ℕ) (hn : n ∈ I_ne) :
          (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) ≤
          Real.sqrt ‖f n‖ * (Real.sqrt C_f * ((n.divisors.card : ℝ) ^ k *
            ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))) := by
        obtain ⟨hnI, hneq⟩ := mem_filter.mp hn
        let m : ℕ := ((n : ℤ) - a).natAbs
        have hm1 : 1 ≤ m := by dsimp only [m]; omega
        have hqcnt : (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) ≤ (m.divisors.card : ℝ) ^ 2 := by
          have hsub : QF.filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) ⊆ m.divisors := fun q hq => by
            have hdvd : q ∣ m := Int.natCast_dvd.mp (mem_filter.mp hq).2
            exact Nat.mem_divisors.mpr ⟨hdvd, by omega⟩
          have h1 : (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) =
              ((QF.filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          rw [h1]
          have hcard : (QF.filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card ≤ m.divisors.card := card_le_card hsub
          have hge1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
            exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩)
          calc ((QF.filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ)
              ≤ (m.divisors.card : ℝ) := by exact_mod_cast hcard
            _ ≤ (m.divisors.card : ℝ) ^ 2 := by nlinarith only [hge1]
        have hsqrt_fn : Real.sqrt ‖f n‖ ≤ Real.sqrt C_f * ((n.divisors.card : ℝ) ^ k) := by
          have h1 := Real.sqrt_le_sqrt (hf n hnI)
          have h2 : Real.sqrt (C_f * ((n.divisors.card : ℝ) ^ k)) =
              Real.sqrt C_f * Real.sqrt ((n.divisors.card : ℝ) ^ k) := Real.sqrt_mul hCf _
          have h3 : Real.sqrt ((n.divisors.card : ℝ) ^ k) ≤ (n.divisors.card : ℝ) ^ k := by
            have hge1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) ^ k :=
              one_le_pow₀ (by exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by have := (mem_Icc.mp hnI).1; omega⟩⟩))
            have hsq : (n.divisors.card : ℝ) ^ k ≤ ((n.divisors.card : ℝ) ^ k) ^ 2 := by nlinarith only [hge1]
            exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
          exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)))
        have hsum_eq : (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) =
            (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) * ‖f n‖ := by
          rw [sum_mul]; refine sum_congr rfl fun _ _ => by split_ifs <;> ring
        conv_lhs => rw [hsum_eq, ← Real.mul_self_sqrt (norm_nonneg (f n))]
        calc (∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) * (Real.sqrt ‖f n‖ * Real.sqrt ‖f n‖)
            = Real.sqrt ‖f n‖ * (Real.sqrt ‖f n‖ * ∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) := by ring
          _ ≤ Real.sqrt ‖f n‖ * ((Real.sqrt C_f * ((n.divisors.card : ℝ) ^ k)) * ((m.divisors.card : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hsqrt_fn hqcnt (sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity))
                (Real.sqrt_nonneg _)
          _ = Real.sqrt ‖f n‖ * (Real.sqrt C_f * ((n.divisors.card : ℝ) ^ k * ((m.divisors.card : ℝ) ^ 2))) := by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_ne (fun n => Real.sqrt ‖f n‖)
        (fun n => (n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))
      have hsum1 : (∑ n ∈ I_ne, (Real.sqrt ‖f n‖) ^ 2) ≤ E_1 := by
        have heq : (∑ n ∈ I_ne, (Real.sqrt ‖f n‖) ^ 2) = ∑ n ∈ I_ne, ‖f n‖ :=
          sum_congr rfl fun n _ => Real.sq_sqrt (norm_nonneg _)
        rw [heq]
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans hl1
      have hprod_sqrt :
          (∑ n ∈ I_ne, Real.sqrt ‖f n‖ *
              ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))) ≤
            Real.sqrt E_1 * (2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8)) := by
        have hsq2 := sqrt_sum_divisors_sq_1d k a hX
        have h1 : (∑ n ∈ I_ne, Real.sqrt ‖f n‖ *
            ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))) ≤
            Real.sqrt (∑ n ∈ I_ne, (Real.sqrt ‖f n‖) ^ 2) *
            Real.sqrt (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) := by
          rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le hcs
        exact h1.trans (mul_le_mul (Real.sqrt_le_sqrt hsum1) hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      calc
        (∑ n ∈ I_ne, ∑ q ∈ QF, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0)
          ≤ ∑ n ∈ I_ne, Real.sqrt C_f * (Real.sqrt ‖f n‖ *
              ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))) :=
            sum_le_sum fun n hn => (hterm n hn).trans_eq (by ring)
        _ = Real.sqrt C_f * ∑ n ∈ I_ne, Real.sqrt ‖f n‖ *
              ((n.divisors.card : ℝ) ^ k * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) := (mul_sum _ _ _).symm
        _ ≤ Real.sqrt C_f * (Real.sqrt E_1 * (2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8))) :=
            mul_le_mul_of_nonneg_left hprod_sqrt (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) :=
            (fun a b c d : ℝ => (by ring : a * (b * (2 * c * d)) = 2 * b * a * c * d))
              (Real.sqrt C_f) (Real.sqrt E_1) (Real.sqrt (M : ℝ)) (L ^ (2 ^ (4 * k) + 2 ^ 8))
    exact add_le_add hna hne
  have hphi :
      (∑ q ∈ QF, (1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
      2 * (Real.log (2 * Q) + 1) ^ 2 * E_1 := by
    have hq_le : (∑ q ∈ QF, (1 : ℝ) / (Nat.totient q : ℝ)) ≤ 2 * (Real.log (2 * Q) + 1) ^ 2 := by
      have h2Q1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hQ])
      have hsub : QF ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
        obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
        exact mem_Icc.mpr ⟨by omega, hhi⟩
      have hlog_le : Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * Q) :=
        Real.log_le_log (by exact_mod_cast h2Q1) (Nat.floor_le (by positivity))
      have hlog_nn : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith only [hQ])
      calc (∑ q ∈ QF, (1 : ℝ) / (Nat.totient q : ℝ))
          ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (Nat.totient q : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (2 * Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) + 1) * (Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) + 1) :=
            SwitchSqrt.sum_inv_totient_Icc_le ⌊2 * Q⌋₊ h2Q1
        _ ≤ (2 * Real.log (2 * Q) + 1) * (Real.log (2 * Q) + 1) :=
            mul_le_mul (by linarith only [hlog_le]) (by linarith only [hlog_le])
              (by linarith only [Real.log_nonneg (by exact_mod_cast h2Q1 : (1 : ℝ) ≤ ((⌊2 * Q⌋₊ : ℕ) : ℝ))])
              (by linarith only [hlog_nn])
        _ ≤ 2 * (Real.log (2 * Q) + 1) ^ 2 := by nlinarith only [hlog_nn]
    exact mul_le_mul hq_le hl1 (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hcomb := hsplit.trans (add_le_add hcong hphi)
  linarith only [hcomb]




end
end Conjectures.Goldbach.Maynard11over21.TripleSmooth
