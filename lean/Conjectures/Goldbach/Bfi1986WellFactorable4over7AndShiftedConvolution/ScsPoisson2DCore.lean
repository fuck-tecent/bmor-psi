import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSelbergKl
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsHyperbolaShell

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Core 2D Poisson Summation & Ramanujan Error Bound (`ScsPoisson2DCore`).

Exports:
1. `scsFhat2D`, `scsFhat2D_eq_iter_fourier`, `scsFhat2D_decay_of_1d` (using `min u v ≤ √(u * v)`
   so ONLY pure 1D `y`- and `z`-derivatives are ever needed, ZERO mixed derivatives!).
2. `contDiff_two_fourier_param` and `scs_poisson2d_exact`: exact 2D Poisson summation in `(b, c)`
   mod `q'` with exact cancellation of ALL THREE degenerate axes `(0, 0)`, `(k, 0)`, and `(0, l)`!
3. `scs_poisson2d_ramanujan_single_le`: bounds the surviving `k ≠ 0 ∧ l ≠ 0` Ramanujan main-term sum.
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform ComplexConjugate BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Bfi47Spec.Watt

/-- Unit modulus of the standard additive character on `ZMod q`. -/
theorem norm_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  have h1 : 2 * (Real.pi : ℂ) * I * ((x.val : ℤ) : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (x.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, Complex.norm_exp_ofReal_mul_I]

/-- Summability and `tsum` bound on `ℤ` from the `ℕ` and `-ℕ` halves (for nonneg `f`). -/
theorem scs_summable_and_tsum_int_of_nat {f : ℤ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (h1 : Summable (fun n : ℕ => f (n : ℤ))) (h2 : Summable (fun n : ℕ => f (-(n : ℤ)))) :
    Summable f ∧ (∑' k : ℤ, f k) ≤ (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-(n : ℤ))) := by
  have hfin : ∀ s : Finset ℤ, (∑ k ∈ s, f k) ≤ (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-(n : ℤ))) := fun s => by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ => 0 ≤ k)]
    refine add_le_add ?_ ?_
    · have hpos : (∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), f k) =
          ∑ n ∈ (s.filter (fun k : ℤ => 0 ≤ k)).image Int.toNat, f (n : ℤ) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have h0 : 0 ≤ k := (Finset.mem_filter.mp hk).2
          rw [Int.toNat_of_nonneg h0]
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1' := (Finset.mem_filter.mp hk₁).2
          have h2' := (Finset.mem_filter.mp hk₂).2
          omega
      rw [hpos]; exact h1.sum_le_tsum _ fun n _ => hf_nn _
    · have hneg : (∑ k ∈ s.filter (fun k : ℤ => ¬ 0 ≤ k), f k) =
          ∑ n ∈ (s.filter (fun k : ℤ => ¬ 0 ≤ k)).image Int.natAbs, f (-(n : ℤ)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hlt : k < 0 := lt_of_not_ge (Finset.mem_filter.mp hk).2
          have : -(k.natAbs : ℤ) = k := by omega
          rw [this]
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1' : k₁ < 0 := lt_of_not_ge (Finset.mem_filter.mp hk₁).2
          have h2' : k₂ < 0 := lt_of_not_ge (Finset.mem_filter.mp hk₂).2
          omega
      rw [hneg]; exact h2.sum_le_tsum _ fun n _ => hf_nn _
  have hs := summable_of_sum_le hf_nn hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- Product summability on `ℤ × ℤ` for nonneg summable factors. -/
theorem scs_summable_prod_mul {f g : ℤ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hg_nn : ∀ l, 0 ≤ g l)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun kl : ℤ × ℤ => f kl.1 * g kl.2) := by
  refine summable_of_sum_le (fun kl => mul_nonneg (hf_nn _) (hg_nn _)) (c := (∑' k, f k) * (∑' l, g l)) fun s => ?_
  have hsub : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc (∑ p ∈ s, f p.1 * g p.2)
      ≤ ∑ p ∈ (s.image Prod.fst) ×ˢ (s.image Prod.snd), f p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (hf_nn _) (hg_nn _)
    _ = (∑ k ∈ s.image Prod.fst, f k) * (∑ l ∈ s.image Prod.snd, g l) := by
          rw [Finset.sum_product, ← Finset.sum_mul_sum]
    _ ≤ (∑' k, f k) * (∑' l, g l) :=
        mul_le_mul (hf.sum_le_tsum _ fun _ _ => hf_nn _) (hg.sum_le_tsum _ fun _ _ => hg_nn _)
          (Finset.sum_nonneg fun _ _ => hg_nn _) (tsum_nonneg hf_nn)

/-! ### 2. 2D Fourier Transform & Pure-1D Decay Bound -/

/-- 2D Fourier transform `∫ y, ∫ z, F y z * exp(-2π i (ξ y + η z))`. -/
def scsFhat2D (F : ℝ → ℝ → ℂ) (ξ η : ℝ) : ℂ :=
  ∫ y : ℝ, ∫ z : ℝ, F y z * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))

/-- Exact equivalence with iterated 1D `Real.fourierIntegral`. -/
theorem scsFhat2D_eq_iter_fourier (F : ℝ → ℝ → ℂ) (ξ η : ℝ) :
    scsFhat2D F ξ η = 𝓕 (fun y : ℝ => 𝓕 (fun z : ℝ => F y z) η) ξ := by
  unfold scsFhat2D
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Real.fourier_eq', smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ← mul_assoc, ← Complex.exp_add, mul_comm (F y z)]
  congr 2; push_cast; ring

/-- Pure-1D `C^(2*m)` decay bound for `scsFhat2D` using `min u v ≤ √(u * v)` (NO mixed derivatives!). -/
theorem scsFhat2D_decay_of_1d {F : ℝ → ℝ → ℂ} {B C Λy Λz M₀ : ℝ} {m : ℕ}
    (hB : 0 < B) (hC : 0 < C) (hΛy : 0 < Λy) (hΛz : 0 < Λz) (hM₀ : 0 ≤ M₀)
    (hcont : Continuous (Function.uncurry F))
    (hsupp : ∀ y z, (y ∉ Set.Icc (B / 2) (2 * B) ∨ z ∉ Set.Icc (C / 2) (2 * C)) → F y z = 0)
    (hsm_y : ∀ z, ContDiff ℝ (2 * m) (fun y => F y z))
    (hsm_z : ∀ y, ContDiff ℝ (2 * m) (fun z => F y z))
    (hb0 : ∀ y z, ‖F y z‖ ≤ M₀)
    (hby : ∀ y z, ‖iteratedDeriv (2 * m) (fun u => F u z) y‖ ≤ M₀ * Λy ^ (2 * m))
    (hbz : ∀ y z, ‖iteratedDeriv (2 * m) (fun v => F y v) z‖ ≤ M₀ * Λz ^ (2 * m))
    (ξ η : ℝ) :
    ‖scsFhat2D F ξ η‖ ≤
      2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * B) * (3 / 2 * C) * M₀) *
        (1 + |ξ| / Λy)⁻¹ ^ m * (1 + |η| / Λz)⁻¹ ^ m := by
  have hBy : B / 2 ≤ 2 * B := by linarith
  have hCz : C / 2 ≤ 2 * C := by linarith
  have hBy_len : 2 * B - B / 2 = 3 / 2 * B := by ring
  have hCz_len : 2 * C - C / 2 = 3 / 2 * C := by ring
  let D : ℝ := 2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * B) * (3 / 2 * C) * M₀)
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have hpow_le : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * (1 + t ^ (2 * m)) := fun t ht => by
    rcases le_or_gt t 1 with hle | hgt
    · calc (1 + t) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (2 : ℝ) ^ (2 * m) * (1 + t ^ (2 * m)) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht (2 * m)])
    · calc (1 + t) ^ (2 * m) ≤ (2 * t) ^ (2 * m) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (2 : ℝ) ^ (2 * m) * t ^ (2 * m) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (2 * m) * (1 + t ^ (2 * m)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  -- Helper: bound `∫ x, ‖g x‖` when `supp g ⊆ [a, b]` and `‖g x‖ ≤ K`!
  have hint_norm_box : ∀ (g : ℝ → ℂ) (a b K : ℝ), a ≤ b → 0 ≤ K →
      AEStronglyMeasurable g volume → (∀ x ∉ Set.Icc a b, g x = 0) → (∀ x, ‖g x‖ ≤ K) →
      ‖∫ x : ℝ, g x‖ ≤ (b - a) * K := fun g a b K hab hK hmeas hsp hgb => by
    refine (norm_integral_le_integral_norm g).trans ?_
    have heq : (∫ x : ℝ, ‖g x‖) = ∫ x in Set.Icc a b, ‖g x‖ := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx]
      · dsimp only; rw [Set.indicator_of_notMem hx, hsp x hx, norm_zero]
    rw [heq]
    have hint_g : IntegrableOn (fun x => ‖g x‖) (Set.Icc a b) :=
      IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hmeas.norm.restrict K
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hgb x)
    refine (integral_mono_ae hint_g continuousOn_const.integrableOn_Icc (Eventually.of_forall hgb)).trans_eq ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  -- Integrability of `Function.uncurry` integrand on `ℝ × ℝ` (continuous + compactly supported in `[B/2,2B]×[C/2,2C]`)!
  let G : ℝ × ℝ → ℂ := fun p => F p.1 p.2 * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * p.1 + η * p.2 : ℝ) : ℂ))
  have hG_cont : Continuous G :=
    hcont.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))))
  have hG_supp : ∀ p : ℝ × ℝ, p ∉ (Set.Icc (B / 2) (2 * B) ×ˢ Set.Icc (C / 2) (2 * C)) → G p = 0 := fun p hp => by
    have hor : p.1 ∉ Set.Icc (B / 2) (2 * B) ∨ p.2 ∉ Set.Icc (C / 2) (2 * C) := by
      rw [Set.mem_prod, not_and_or] at hp; exact hp
    dsimp only [G]; rw [hsupp p.1 p.2 hor, zero_mul]
  have hG_int : Integrable G (volume.prod volume) := by
    have hcomp : HasCompactSupport G :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun p hp => by
        by_contra hnot; exact hp (hG_supp p hnot)
    exact hG_cont.integrable_of_hasCompactSupport hcomp
  -- 1. Pure `η`-decay:
  have hη_bd : (1 + |η| / Λz) ^ (2 * m) * ‖scsFhat2D F ξ η‖ ≤ D := by
    rw [scsFhat2D_eq_iter_fourier]
    have hpt_z (y : ℝ) : (1 + |η| / Λz) ^ (2 * m) * ‖𝓕 (fun z => F y z) η‖ ≤
        2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * C) * M₀) := by
      obtain ⟨h0, hk⟩ := fourier_ck_decay (k := 2 * m) hCz hM₀ (by positivity) (hsm_z y)
        (fun z hz => hsupp y z (Or.inr hz)) (fun z => hb0 y z) (fun z => hbz y z) η
      rw [hCz_len] at h0 hk
      have hsec : (|η| / Λz) ^ (2 * m) * ‖𝓕 (fun z => F y z) η‖ ≤ (3 / 2 * C) * M₀ := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hΛz _)]
        have h1 : |η| ^ (2 * m) * ‖𝓕 (fun z => F y z) η‖ ≤ (2 * Real.pi * |η|) ^ (2 * m) * ‖𝓕 (fun z => F y z) η‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (by nlinarith [abs_nonneg η]) _) (norm_nonneg _)
        exact h1.trans (hk.trans_eq (by ring))
      have hcomb : (1 + (|η| / Λz) ^ (2 * m)) * ‖𝓕 (fun z => F y z) η‖ ≤ 2 * ((3 / 2 * C) * M₀) := by
        rw [add_mul, one_mul]; linarith
      calc (1 + |η| / Λz) ^ (2 * m) * ‖𝓕 (fun z => F y z) η‖
          ≤ ((2 : ℝ) ^ (2 * m) * (1 + (|η| / Λz) ^ (2 * m))) * ‖𝓕 (fun z => F y z) η‖ :=
            mul_le_mul_of_nonneg_right (hpow_le _ (by positivity)) (norm_nonneg _)
        _ = (2 : ℝ) ^ (2 * m) * ((1 + (|η| / Λz) ^ (2 * m)) * ‖𝓕 (fun z => F y z) η‖) := by ring
        _ ≤ (2 : ℝ) ^ (2 * m) * (2 * ((3 / 2 * C) * M₀)) := mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = 2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * C) * M₀) := by ring
    have hmeas_y : AEStronglyMeasurable (fun y => 𝓕 (fun z => F y z) η) volume := by
      have heq : (fun y => 𝓕 (fun z => F y z) η) = fun y => ∫ z : ℝ, F y z * Complex.exp (-2 * (Real.pi : ℂ) * I * ((η * z : ℝ) : ℂ)) :=
        funext fun y => by
          rw [Real.fourier_eq']; refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]; congr 2; push_cast; ring
      rw [heq]
      have hcont2 : Continuous (fun p : ℝ × ℝ => F p.1 p.2 * Complex.exp (-2 * (Real.pi : ℂ) * I * ((η * p.2 : ℝ) : ℂ))) :=
        hcont.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd))))
      exact (hcont2.aestronglyMeasurable.integral_prod_right')
    have hF_bd : ‖𝓕 (fun y => 𝓕 (fun z => F y z) η) ξ‖ ≤
        (3 / 2 * B) * ((2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * C) * M₀)) / (1 + |η| / Λz) ^ (2 * m)) := by
      rw [Real.fourier_eq']
      have hcont_e : Continuous (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
      refine (hint_norm_box _ (B / 2) (2 * B)
        ((2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * C) * M₀)) / (1 + |η| / Λz) ^ (2 * m)) hBy (by positivity)
        (hcont_e.aestronglyMeasurable.smul hmeas_y)
        (fun y hy => ?_) (fun y => ?_)).trans_eq (by rw [hBy_len])
      · have h0 : 𝓕 (fun z => F y z) η = 0 := by
          rw [Real.fourier_eq']
          exact integral_eq_zero_of_ae (Eventually.of_forall fun z => by dsimp only; rw [hsupp y z (Or.inl hy), smul_zero]; rfl)
        dsimp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
        rw [h0, mul_zero]
      · dsimp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_div_iff₀ (by positivity), mul_comm]
        exact hpt_z y
    have hpos_η : 0 < (1 + |η| / Λz) ^ (2 * m) := by positivity
    calc (1 + |η| / Λz) ^ (2 * m) * ‖𝓕 (fun y => 𝓕 (fun z => F y z) η) ξ‖
        ≤ (1 + |η| / Λz) ^ (2 * m) * ((3 / 2 * B) * ((2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * C) * M₀)) / (1 + |η| / Λz) ^ (2 * m))) :=
          mul_le_mul_of_nonneg_left hF_bd hpos_η.le
      _ = D := by dsimp only [D]; field_simp [hpos_η.ne']
  -- 2. Pure `ξ`-decay (via Fubini `integral_integral_swap`):
  have hξ_bd : (1 + |ξ| / Λy) ^ (2 * m) * ‖scsFhat2D F ξ η‖ ≤ D := by
    have hswap : scsFhat2D F ξ η = 𝓕 (fun z : ℝ => 𝓕 (fun y : ℝ => F y z) ξ) η := by
      unfold scsFhat2D
      rw [MeasureTheory.integral_integral_swap hG_int, Real.fourier_eq']
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.fourier_eq', smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ← mul_assoc, ← Complex.exp_add, mul_comm (F y z)]
      congr 2; push_cast; ring
    rw [hswap]
    have hpt_y (z : ℝ) : (1 + |ξ| / Λy) ^ (2 * m) * ‖𝓕 (fun y => F y z) ξ‖ ≤
        2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * B) * M₀) := by
      obtain ⟨h0, hk⟩ := fourier_ck_decay (k := 2 * m) hBy hM₀ (by positivity) (hsm_y z)
        (fun y hy => hsupp y z (Or.inl hy)) (fun y => hb0 y z) (fun y => hby y z) ξ
      rw [hBy_len] at h0 hk
      have hsec : (|ξ| / Λy) ^ (2 * m) * ‖𝓕 (fun y => F y z) ξ‖ ≤ (3 / 2 * B) * M₀ := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hΛy _)]
        have h1 : |ξ| ^ (2 * m) * ‖𝓕 (fun y => F y z) ξ‖ ≤ (2 * Real.pi * |ξ|) ^ (2 * m) * ‖𝓕 (fun y => F y z) ξ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (by nlinarith [abs_nonneg ξ]) _) (norm_nonneg _)
        exact h1.trans (hk.trans_eq (by ring))
      have hcomb : (1 + (|ξ| / Λy) ^ (2 * m)) * ‖𝓕 (fun y => F y z) ξ‖ ≤ 2 * ((3 / 2 * B) * M₀) := by
        rw [add_mul, one_mul]; linarith
      calc (1 + |ξ| / Λy) ^ (2 * m) * ‖𝓕 (fun y => F y z) ξ‖
          ≤ ((2 : ℝ) ^ (2 * m) * (1 + (|ξ| / Λy) ^ (2 * m))) * ‖𝓕 (fun y => F y z) ξ‖ :=
            mul_le_mul_of_nonneg_right (hpow_le _ (by positivity)) (norm_nonneg _)
        _ = (2 : ℝ) ^ (2 * m) * ((1 + (|ξ| / Λy) ^ (2 * m)) * ‖𝓕 (fun y => F y z) ξ‖) := by ring
        _ ≤ (2 : ℝ) ^ (2 * m) * (2 * ((3 / 2 * B) * M₀)) := mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = 2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * B) * M₀) := by ring
    have hmeas_z : AEStronglyMeasurable (fun z => 𝓕 (fun y => F y z) ξ) volume := by
      have heq : (fun z => 𝓕 (fun y => F y z) ξ) = fun z => ∫ y : ℝ, F y z * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y : ℝ) : ℂ)) :=
        funext fun z => by
          rw [Real.fourier_eq']; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]; congr 2; push_cast; ring
      rw [heq]
      have hcont2 : Continuous (fun p : ℝ × ℝ => F p.2 p.1 * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * p.2 : ℝ) : ℂ))) :=
        (hcont.comp (continuous_snd.prodMk continuous_fst)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd))))
      exact (hcont2.aestronglyMeasurable.integral_prod_right')
    have hF_bd : ‖𝓕 (fun z => 𝓕 (fun y => F y z) ξ) η‖ ≤
        (3 / 2 * C) * ((2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * B) * M₀)) / (1 + |ξ| / Λy) ^ (2 * m)) := by
      rw [Real.fourier_eq']
      have hcont_e : Continuous (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ v η) * I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
      refine (hint_norm_box _ (C / 2) (2 * C)
        ((2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * B) * M₀)) / (1 + |ξ| / Λy) ^ (2 * m)) hCz (by positivity)
        (hcont_e.aestronglyMeasurable.smul hmeas_z)
        (fun z hz => ?_) (fun z => ?_)).trans_eq (by rw [hCz_len])
      · have h0 : 𝓕 (fun y => F y z) ξ = 0 := by
          rw [Real.fourier_eq']
          exact integral_eq_zero_of_ae (Eventually.of_forall fun y => by dsimp only; rw [hsupp y z (Or.inr hz), smul_zero]; rfl)
        dsimp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
        rw [h0, mul_zero]
      · dsimp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_div_iff₀ (by positivity), mul_comm]
        exact hpt_y z
    have hpos_ξ : 0 < (1 + |ξ| / Λy) ^ (2 * m) := by positivity
    calc (1 + |ξ| / Λy) ^ (2 * m) * ‖𝓕 (fun z => 𝓕 (fun y => F y z) ξ) η‖
        ≤ (1 + |ξ| / Λy) ^ (2 * m) * ((3 / 2 * C) * ((2 * (2 : ℝ) ^ (2 * m) * ((3 / 2 * B) * M₀)) / (1 + |ξ| / Λy) ^ (2 * m))) :=
          mul_le_mul_of_nonneg_left hF_bd hpos_ξ.le
      _ = D := by dsimp only [D]; field_simp [hpos_ξ.ne']
  -- 3. Geometric mean of `hξ_bd` and `hη_bd`:
  have hprod : ((1 + |ξ| / Λy) ^ m * (1 + |η| / Λz) ^ m * ‖scsFhat2D F ξ η‖) ^ 2 ≤ D ^ 2 := by
    have hmul := mul_le_mul hξ_bd hη_bd (by positivity) hD_nn
    have hrew : ((1 + |ξ| / Λy) ^ m * (1 + |η| / Λz) ^ m * ‖scsFhat2D F ξ η‖) ^ 2 =
        ((1 + |ξ| / Λy) ^ (2 * m) * ‖scsFhat2D F ξ η‖) * ((1 + |η| / Λz) ^ (2 * m) * ‖scsFhat2D F ξ η‖) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2]; ring
    rw [hrew, sq]; exact hmul
  have hlin : (1 + |ξ| / Λy) ^ m * (1 + |η| / Λz) ^ m * ‖scsFhat2D F ξ η‖ ≤ D := by
    nlinarith [sq_nonneg ((1 + |ξ| / Λy) ^ m * (1 + |η| / Λz) ^ m * ‖scsFhat2D F ξ η‖ - D),
      show 0 ≤ (1 + |ξ| / Λy) ^ m * (1 + |η| / Λz) ^ m * ‖scsFhat2D F ξ η‖ by positivity]
  have hpos_p : 0 < (1 + |ξ| / Λy) ^ m * (1 + |η| / Λz) ^ m := by positivity
  rw [inv_pow, inv_pow, mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hpos_p, mul_comm]
  exact hlin

/-! ### 3. Exact 2D Poisson Summation & `(0, 0), (k, 0), (0, l)` Cancellation -/

/-- Differentiating a compactly supported `C^2` parametric integral on `[a, b]` twice! -/
theorem contDiff_two_fourier_param {F : ℝ → ℝ → ℂ} {a b : ℝ} (_hab : a ≤ b)
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hsupp : ∀ y z, z ∉ Set.Icc a b → F y z = 0) (η : ℝ) :
    ContDiff ℝ 2 (fun y : ℝ => 𝓕 (fun z : ℝ => F y z) η) := by
  let E : ℝ → ℂ := fun z => Complex.exp (-2 * (Real.pi : ℂ) * I * ((η * z : ℝ) : ℂ))
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have hE_norm : ∀ z, ‖E z‖ = 1 := fun z => by
    dsimp only [E]
    have : -2 * (Real.pi : ℂ) * I * ((η * z : ℝ) : ℂ) = (((-2 * Real.pi * (η * z)) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  -- Express `𝓕 (F y ·) η` as `∫ z in Icc a b, F y z * E z`!
  have hrew : (fun y : ℝ => 𝓕 (fun z : ℝ => F y z) η) = fun y => ∫ z in Set.Icc a b, F y z * E z := by
    funext y
    rw [Real.fourier_eq', ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Set.Icc a b
    · dsimp only [E]; rw [Set.indicator_of_mem hz, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
      congr 2; push_cast; ring
    · dsimp only; rw [Set.indicator_of_notMem hz, hsupp y z hz, smul_zero]
  rw [hrew]
  -- Helper: differentiate `∫ z in Icc a b, G y z * E z` once whenever `G` is `C^1`!
  have hderiv_step : ∀ (G : ℝ → ℝ → ℂ), ContDiff ℝ 1 (Function.uncurry G) →
      ∀ y : ℝ, HasDerivAt (fun t => ∫ z in Set.Icc a b, G t z * E z)
        (∫ z in Set.Icc a b, deriv (fun t => G t z) y * E z) y := fun G hG y => by
    let G' : ℝ → ℝ → ℂ := fun t z => fderiv ℝ (Function.uncurry G) (t, z) (1, 0)
    have hG'_cont : Continuous (Function.uncurry G') :=
      ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hG'_eq : ∀ t z, HasDerivAt (fun u => G u z) (G' t z) t := fun t z => by
      have h1 : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) (t, z)) (t, z) :=
        (hG.differentiable one_ne_zero (t, z)).hasFDerivAt
      have h2 : HasDerivAt (fun u : ℝ => (u, z)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      exact h1.comp_hasDerivAt t h2
    have hG'_deriv : ∀ z, deriv (fun t => G t z) y = G' y z := fun z => (hG'_eq y z).deriv
    simp_rw [hG'_deriv]
    -- Bound `G'` uniformly on `[y - 1, y + 1] × [a, b]`!
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (y - 1) (y + 1) ×ˢ Set.Icc a b)).exists_bound_of_continuousOn
      hG'_cont.continuousOn
    have hball : Metric.ball y 1 ⊆ Set.Icc (y - 1) (y + 1) := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; exact ⟨by linarith, by linarith⟩
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Icc a b))
      (F := fun t z => G t z * E z) (F' := fun t z => G' t z * E z) (x₀ := y) (s := Metric.ball y 1)
      (bound := fun _ => max 0 M) (Metric.ball_mem_nhds y zero_lt_one)
      (Eventually.of_forall fun t => ((hG.continuous.comp (continuous_const.prodMk continuous_id)).mul hE_cont).aestronglyMeasurable)
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).mul hE_cont).continuousOn.integrableOn_Icc
      ((hG'_cont.comp (continuous_const.prodMk continuous_id)).mul hE_cont).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz t ht
        rw [norm_mul, hE_norm z, mul_one]
        exact (hM (t, z) ⟨hball ht, hz⟩).trans (le_max_right 0 M))
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (Eventually.of_forall fun z t _ => (hG'_eq t z).mul_const (E z))
    exact hres.2
  let F1 : ℝ → ℝ → ℂ := fun t z => fderiv ℝ (Function.uncurry F) (t, z) (1, 0)
  have hF1_c1 : ContDiff ℝ 1 (Function.uncurry F1) :=
    (contDiff_succ_iff_fderiv.mp hF).2.2.clm_apply contDiff_const
  have hF1_eq : ∀ y z, deriv (fun t => F t z) y = F1 y z := fun y z => by
    have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (y, z)) (y, z) :=
      (hF.differentiable (by norm_num) (y, z)).hasFDerivAt
    exact (h1.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))).deriv
  have hd1 : ∀ y, HasDerivAt (fun t => ∫ z in Set.Icc a b, F t z * E z)
      (∫ z in Set.Icc a b, F1 y z * E z) y := fun y => by
    have h := hderiv_step F (hF.of_le (by norm_num)) y
    simpa only [hF1_eq y] using h
  let F2 : ℝ → ℝ → ℂ := fun t z => fderiv ℝ (Function.uncurry F1) (t, z) (1, 0)
  have hF2_cont : Continuous (Function.uncurry F2) :=
    (hF1_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF2_eq : ∀ y z, deriv (fun t => F1 t z) y = F2 y z := fun y z => by
    have h1 : HasFDerivAt (Function.uncurry F1) (fderiv ℝ (Function.uncurry F1) (y, z)) (y, z) :=
      (hF1_c1.differentiable one_ne_zero (y, z)).hasFDerivAt
    exact (h1.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))).deriv
  have hd2 : ∀ y, HasDerivAt (fun t => ∫ z in Set.Icc a b, F1 t z * E z)
      (∫ z in Set.Icc a b, F2 y z * E z) y := fun y => by
    have h := hderiv_step F1 hF1_c1 y
    simpa only [hF2_eq y] using h
  have hcont_F2_int : Continuous (fun y => ∫ z in Set.Icc a b, F2 y z * E z) := by
    rw [continuous_iff_continuousAt]
    intro y₀
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (y₀ - 1) (y₀ + 1) ×ˢ Set.Icc a b)).exists_bound_of_continuousOn
      hF2_cont.continuousOn
    refine continuousAt_of_dominated (μ := volume.restrict (Set.Icc a b))
      (F := fun t z => F2 t z * E z) (bound := fun _ => max 0 M)
      (Eventually.of_forall fun t => ((hF2_cont.comp (continuous_const.prodMk continuous_id)).mul hE_cont).aestronglyMeasurable)
      (by
        filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        rw [norm_mul, hE_norm z, mul_one]
        have hball : t ∈ Set.Icc (y₀ - 1) (y₀ + 1) := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; exact ⟨by linarith, by linarith⟩
        exact (hM (t, z) ⟨hball, hz⟩).trans (le_max_right 0 M))
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (Eventually.of_forall fun z => ((hF2_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt)
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun y => (hd1 y).differentiableAt, ?_, ?_⟩
  · simp
  · have hdeq1 : deriv (fun t => ∫ z in Set.Icc a b, F t z * E z) = fun y => ∫ z in Set.Icc a b, F1 y z * E z :=
      funext fun y => (hd1 y).deriv
    rw [hdeq1, contDiff_one_iff_deriv]
    refine ⟨fun y => (hd2 y).differentiableAt, ?_⟩
    have hdeq2 : deriv (fun t => ∫ z in Set.Icc a b, F1 t z * E z) = fun y => ∫ z in Set.Icc a b, F2 y z * E z :=
      funext fun y => (hd2 y).deriv
    rwa [hdeq2]

set_option maxHeartbeats 800000 in
/-- Exact 2D Poisson summation in `(b, c)` mod `q'` with EXACT cancellation of
ALL THREE degenerate axes `(0, 0)`, `(k, 0)`, and `(0, l)`! -/
theorem scs_poisson2d_exact {q' a j h₁ : ℕ} [NeZero q']
    (hcop_h : q'.Coprime h₁) (hcop_j : q'.Coprime j) (hcop_a : a.Coprime q')
    {F : ℝ → ℝ → ℂ} {B C Λy Λz M₀ : ℝ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hΛy : 0 < Λy) (hΛz : 0 < Λz) (hM₀ : 0 ≤ M₀)
    (hF_c2 : ContDiff ℝ 2 (Function.uncurry F))
    (hsupp : ∀ y z, (y ∉ Set.Icc (B / 2) (2 * B) ∨ z ∉ Set.Icc (C / 2) (2 * C)) → F y z = 0)
    (hsm_y : ∀ z, ContDiff ℝ 4 (fun y => F y z))
    (hsm_z : ∀ y, ContDiff ℝ 4 (fun z => F y z))
    (hb0 : ∀ y z, ‖F y z‖ ≤ M₀)
    (hby : ∀ y z, ‖iteratedDeriv 4 (fun u => F u z) y‖ ≤ M₀ * Λy ^ 4)
    (hbz : ∀ y z, ‖iteratedDeriv 4 (fun v => F y v) z‖ ≤ M₀ * Λz ^ 4) :
    (∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
      F (b : ℝ) (c : ℝ) *
        ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℂ) else 0) -
         (if (b * c).Coprime q' then ((Nat.totient q' : ℂ)⁻¹) else 0))) =
    ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
      if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
        scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
          (kloostermanSum q' (kl.1 : ZMod q')
             (-((kl.2 : ZMod q') * (h₁ : ZMod q') * ((j * a : ZMod q')⁻¹))) -
           kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 /
             (Nat.totient q' : ℂ))
      else 0 := by
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr (NeZero.pos q')
  have hB_pos : 0 < B := by linarith
  have hC_pos : 0 < C := by linarith
  -- Global `Summable` for `‖scsFhat2D F (k/q') (l/q')‖` on `ℤ × ℤ` (via `m = 2` decay)!
  have hdecay_kl (kl : ℤ × ℤ) :
      ‖scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))‖ ≤
        (2 * (2 : ℝ) ^ 4 * ((3 / 2 * B) * (3 / 2 * C) * M₀)) *
          (1 + |(kl.1 : ℝ) / (q' : ℝ)| / Λy)⁻¹ ^ 2 * (1 + |(kl.2 : ℝ) / (q' : ℝ)| / Λz)⁻¹ ^ 2 :=
    scsFhat2D_decay_of_1d (m := 2) hB_pos hC_pos hΛy hΛz hM₀ hF_c2.continuous hsupp
      hsm_y hsm_z hb0 hby hbz _ _
  have hsum_1d (Λ : ℝ) (hΛ : 0 < Λ) : Summable (fun k : ℤ => (1 + |(k : ℝ) / (q' : ℝ)| / Λ)⁻¹ ^ 2) := by
    have hdom : Summable (fun k : ℤ => (max 1 ((q' : ℝ) * Λ)) ^ 2 *
        (if k = 0 then (1 : ℝ) else (|(k : ℝ)| ^ (2 : ℝ))⁻¹)) := by
      refine Summable.mul_left _ ?_
      have hnz : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else (|(k : ℝ)| ^ (2 : ℝ))⁻¹) := by
        have h1 := Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num)
        refine h1.congr fun k => ?_
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk, Real.rpow_neg (abs_nonneg _)]
      have h0 : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) else (0 : ℝ)) :=
        summable_of_ne_finset_zero (s := {0}) fun k hk => ite_eq_right (Finset.notMem_singleton.mp hk)
      refine (h0.add hnz).congr fun k => ?_
      split_ifs <;> ring
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom
    have hM1 : 1 ≤ max 1 ((q' : ℝ) * Λ) := le_max_left _ _
    have hM2 : (q' : ℝ) * Λ ≤ max 1 ((q' : ℝ) * Λ) := le_max_right _ _
    by_cases hk : k = 0
    · subst hk; simp only [Int.cast_zero, zero_div, abs_zero, zero_div, add_zero, inv_one, one_pow,
        ↓reduceIte, mul_one]
      exact one_le_pow₀ hM1
    · rw [ite_eq_right hk]
      have hka_pos : 0 < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
      have hbase : |(k : ℝ)| ≤ max 1 ((q' : ℝ) * Λ) * (1 + |(k : ℝ) / (q' : ℝ)| / Λ) := by
        rw [abs_div, abs_of_pos hq'_pos, div_div]
        have h1 : ((q' : ℝ) * Λ) * (|(k : ℝ)| / ((q' : ℝ) * Λ)) = |(k : ℝ)| :=
          mul_div_cancel₀ _ (by positivity)
        have h2 : ((q' : ℝ) * Λ) * (|(k : ℝ)| / ((q' : ℝ) * Λ)) ≤
            max 1 ((q' : ℝ) * Λ) * (|(k : ℝ)| / ((q' : ℝ) * Λ)) :=
          mul_le_mul_of_nonneg_right hM2 (by positivity)
        nlinarith [show 0 ≤ max 1 ((q' : ℝ) * Λ) by positivity]
      have hsq : |(k : ℝ)| ^ (2 : ℝ) ≤ (max 1 ((q' : ℝ) * Λ)) ^ 2 * (1 + |(k : ℝ) / (q' : ℝ)| / Λ) ^ 2 := by
        rw [Real.rpow_two, ← mul_pow]
        exact pow_le_pow_left₀ hka_pos.le hbase 2
      rw [inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      linarith
  have hsumm_prod : Summable (fun kl : ℤ × ℤ => ‖scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))‖) := by
    have hdom := (scs_summable_prod_mul (fun _ => by positivity) (fun _ => by positivity)
      (hsum_1d Λy hΛy) (hsum_1d Λz hΛz)).mul_left
      (2 * (2 : ℝ) ^ 4 * ((3 / 2 * B) * (3 / 2 * C) * M₀))
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun kl => by
      simpa only [mul_assoc] using hdecay_kl kl) hdom
  -- Core 2D AP Poisson identity for ANY residue pair `(u, v) : ZMod q' × ZMod q'`!
  have h2d_uv : ∀ (u v : ZMod q'),
      (∑ b ∈ (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun b : ℕ => (b : ZMod q') = u),
        ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c : ℕ => (c : ZMod q') = v), F (b : ℝ) (c : ℝ)) =
      ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
        ZMod.stdAddChar ((kl.1 : ZMod q') * u + (kl.2 : ZMod q') * v) *
          scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) := fun u v => by
    -- Step 1: Apply `poisson_ap_c2` to the inner `c`-sum for each `b`!
    have hinner (b : ℕ) :
        (∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c : ℕ => (c : ZMod q') = v), F (b : ℝ) (c : ℝ)) =
        ∑' l : ℤ, ((q' : ℝ)⁻¹ : ℂ) * ZMod.stdAddChar ((l : ZMod q') * v) *
          𝓕 (fun z : ℝ => F (b : ℝ) z) ((l : ℝ) / (q' : ℝ)) :=
      poisson_ap_c2 (A := C / 2) (B := 2 * C) (by linarith) (by linarith)
        ((hsm_z (b : ℝ)).of_le (by norm_num)) (fun z hz => hsupp (b : ℝ) z (Or.inr hz)) v
    simp_rw [hinner]
    -- Step 2: Swap finite `b`-sum with `∑' l : ℤ`!
    have hsumm_l (b : ℕ) : Summable (fun l : ℤ => ((q' : ℝ)⁻¹ : ℂ) * ZMod.stdAddChar ((l : ZMod q') * v) *
        𝓕 (fun z : ℝ => F (b : ℝ) z) ((l : ℝ) / (q' : ℝ))) := by
      refine Summable.of_norm_bounded ((hsum_1d Λz hΛz).mul_left ((q' : ℝ)⁻¹ * (2 * (2 : ℝ) ^ 4 * ((3 / 2 * C) * M₀)))) fun l => ?_
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) q'),
        norm_stdAddChar, mul_one, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg q'))
      obtain ⟨h0, hk⟩ := fourier_ck_decay (k := 4) (by linarith : C / 2 ≤ 2 * C) hM₀ (by positivity) (hsm_z (b : ℝ))
        (fun z hz => hsupp (b : ℝ) z (Or.inr hz)) (fun z => hb0 (b : ℝ) z) (fun z => hbz (b : ℝ) z) ((l : ℝ) / (q' : ℝ))
      have hCz_len : 2 * C - C / 2 = 3 / 2 * C := by ring
      rw [hCz_len] at h0 hk
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      set t : ℝ := |(l : ℝ) / (q' : ℝ)| / Λz
      have ht_nn : 0 ≤ t := by positivity
      have hpow4 : (1 + t) ^ 4 ≤ 16 * (1 + t ^ 4) := by nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg (t - 1)]
      have hsec : t ^ 4 * ‖𝓕 (fun z => F (b : ℝ) z) ((l : ℝ) / (q' : ℝ))‖ ≤ (3 / 2 * C) * M₀ := by
        dsimp only [t]; rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hΛz 4)]
        have h1 : |(l : ℝ) / (q' : ℝ)| ^ 4 * ‖𝓕 (fun z => F (b : ℝ) z) ((l : ℝ) / (q' : ℝ))‖ ≤
            (2 * Real.pi * |(l : ℝ) / (q' : ℝ)|) ^ 4 * ‖𝓕 (fun z => F (b : ℝ) z) ((l : ℝ) / (q' : ℝ))‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (by nlinarith [abs_nonneg ((l : ℝ) / (q' : ℝ))]) 4) (norm_nonneg _)
        exact h1.trans (hk.trans_eq (by ring))
      have hcomb : (1 + t) ^ 4 * ‖𝓕 (fun z => F (b : ℝ) z) ((l : ℝ) / (q' : ℝ))‖ ≤ 2 * (2 : ℝ) ^ 4 * ((3 / 2 * C) * M₀) := by
        have h1 : (1 + t ^ 4) * ‖𝓕 (fun z => F (b : ℝ) z) ((l : ℝ) / (q' : ℝ))‖ ≤ 2 * ((3 / 2 * C) * M₀) := by
          rw [add_mul, one_mul]; linarith
        calc (1 + t) ^ 4 * ‖𝓕 (fun z => F (b : ℝ) z) ((l : ℝ) / (q' : ℝ))‖
            ≤ (16 * (1 + t ^ 4)) * ‖𝓕 (fun z => F (b : ℝ) z) ((l : ℝ) / (q' : ℝ))‖ :=
              mul_le_mul_of_nonneg_right hpow4 (norm_nonneg _)
          _ ≤ 16 * (2 * ((3 / 2 * C) * M₀)) := by nlinarith
          _ = _ := by norm_num; ring
      have h12 : (1 + t) ^ 2 ≤ (1 + t) ^ 4 := by
        have h1 : 1 ≤ 1 + t := by linarith
        calc (1 + t) ^ 2 ≤ (1 + t) ^ 2 * (1 + t) ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
          _ = (1 + t) ^ 4 := by ring
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right h12 (norm_nonneg _)).trans hcomb
    rw [(Summable.tsum_finsetSum (fun b _ => hsumm_l b)).symm]
    -- Step 3: For each `l : ℤ`, pull `((q')⁻¹ * stdAddChar (l * v))` out and apply `poisson_ap_c2` in `b`!
    have houter (l : ℤ) :
        (∑ b ∈ (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun b : ℕ => (b : ZMod q') = u),
          ((q' : ℝ)⁻¹ : ℂ) * ZMod.stdAddChar ((l : ZMod q') * v) *
            𝓕 (fun z : ℝ => F (b : ℝ) z) ((l : ℝ) / (q' : ℝ))) =
        ∑' k : ℤ, ((q' : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar ((k : ZMod q') * u + (l : ZMod q') * v) *
          scsFhat2D F ((k : ℝ) / (q' : ℝ)) ((l : ℝ) / (q' : ℝ)) := by
      rw [← Finset.mul_sum]
      have hsm_g : ContDiff ℝ 2 (fun y : ℝ => 𝓕 (fun z : ℝ => F y z) ((l : ℝ) / (q' : ℝ))) :=
        contDiff_two_fourier_param (by linarith : C / 2 ≤ 2 * C) hF_c2 (fun y z hz => hsupp y z (Or.inr hz)) _
      have hsupp_g : ∀ y ∉ Set.Icc (B / 2) (2 * B), 𝓕 (fun z : ℝ => F y z) ((l : ℝ) / (q' : ℝ)) = 0 := fun y hy => by
        rw [Real.fourier_eq']
        exact integral_eq_zero_of_ae (Eventually.of_forall fun z => by dsimp only; rw [hsupp y z (Or.inl hy), smul_zero]; rfl)
      rw [poisson_ap_c2 (A := B / 2) (B := 2 * B) (by linarith) (by linarith) hsm_g hsupp_g u, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [scsFhat2D_eq_iter_fourier, AddChar.map_add_eq_mul]
      push_cast; ring
    simp_rw [houter]
    -- Step 4: Combine iterated `∑' l, ∑' k` into `∑' kl : ℤ × ℤ` via `tsum_prod'` + `Equiv.prodComm`!
    have hsumm_term : Summable (fun kl : ℤ × ℤ =>
        ZMod.stdAddChar ((kl.1 : ZMod q') * u + (kl.2 : ZMod q') * v) *
          scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))) :=
      Summable.of_norm_bounded hsumm_prod fun kl => by
        rw [norm_mul, norm_stdAddChar, one_mul]
    have hsumm_lk : Summable (fun lk : ℤ × ℤ =>
        ((q' : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar ((lk.2 : ZMod q') * u + (lk.1 : ZMod q') * v) *
          scsFhat2D F ((lk.2 : ℝ) / (q' : ℝ)) ((lk.1 : ℝ) / (q' : ℝ))) :=
      ((Equiv.prodComm ℤ ℤ).summable_iff.mpr (hsumm_term.mul_left (((q' : ℂ) ^ 2)⁻¹))).congr fun lk => by
        dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap]; ring
    rw [← hsumm_lk.tsum_prod' (fun l => hsumm_lk.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    rw [← (Equiv.prodComm ℤ ℤ).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun kl => by dsimp only [Equiv.prodComm_apply, Prod.swap]; ring
  -- Now express BOTH AP side and Main-Term side as finite sums over units `(ZMod q')ˣ`, then apply `h2d_uv`!
  have hcop_aj : (j * a).Coprime q' := hcop_j.symm.mul_left hcop_a
  let u_ja : (ZMod q')ˣ := ZMod.unitOfCoprime (j * a) hcop_aj
  let u_h : (ZMod q')ˣ := ZMod.unitOfCoprime h₁ hcop_h.symm
  let v_of (u : (ZMod q')ˣ) : (ZMod q')ˣ := (-1 : (ZMod q')ˣ) * u_h * u_ja⁻¹ * u⁻¹
  have hv_val (u : (ZMod q')ˣ) : (v_of u : ZMod q') = -((h₁ : ZMod q') * ((j * a : ZMod q')⁻¹) * (↑u⁻¹ : ZMod q')) := by
    dsimp only [v_of, u_h, u_ja]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, ZMod.coe_unitOfCoprime, coe_unitOfCoprime_inv, Nat.cast_mul]
    ring
  -- AP side: `q' ∣ j * (a * b * c) + h₁ ↔ ∃ u : (ZMod q')ˣ, (b : ZMod q') = u ∧ (c : ZMod q') = v_of u`!
  have hAP_eq : (∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
        F (b : ℝ) (c : ℝ) * (if q' ∣ j * (a * b * c) + h₁ then (1 : ℂ) else 0)) =
      ∑ u : (ZMod q')ˣ, ∑ b ∈ (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun b : ℕ => (b : ZMod q') = (u : ZMod q')),
        ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c : ℕ => (c : ZMod q') = (v_of u : ZMod q')), F (b : ℝ) (c : ℝ) := by
    have hstep (b c : ℕ) :
        (if q' ∣ j * (a * b * c) + h₁ then (1 : ℂ) else 0) =
        ∑ u : (ZMod q')ˣ, if (b : ZMod q') = (u : ZMod q') ∧ (c : ZMod q') = (v_of u : ZMod q') then (1 : ℂ) else 0 := by
      by_cases hd : q' ∣ j * (a * b * c) + h₁
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
        have hz : ((j * (a * b * c) + h₁ : ℕ) : ZMod q') = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
        have hmul_eq : ((j * a : ℕ) : ZMod q') * (b : ZMod q') * (c : ZMod q') = -(h₁ : ZMod q') := by
          push_cast at hz ⊢; linear_combination hz
        have hbu : IsUnit (b : ZMod q') := by
          refine isUnit_iff_exists_inv.mpr ⟨((u_ja : ZMod q') * (c : ZMod q')) * (-((↑u_h⁻¹ : ZMod q'))), ?_⟩
          have h1 : (b : ZMod q') * ((u_ja : ZMod q') * (c : ZMod q')) = -(u_h : ZMod q') := by
            simp only [u_ja, u_h, ZMod.coe_unitOfCoprime]; linear_combination hmul_eq
          calc (b : ZMod q') * ((u_ja : ZMod q') * (c : ZMod q') * -(↑u_h⁻¹ : ZMod q'))
              = ((b : ZMod q') * ((u_ja : ZMod q') * (c : ZMod q'))) * -(↑u_h⁻¹ : ZMod q') := by ring
            _ = (-(u_h : ZMod q')) * -(↑u_h⁻¹ : ZMod q') := by rw [h1]
            _ = (u_h : ZMod q') * (↑u_h⁻¹ : ZMod q') := by ring
            _ = 1 := Units.mul_inv u_h
        obtain ⟨u₀, hu₀⟩ := hbu
        have hc₀ : (c : ZMod q') = (v_of u₀ : ZMod q') := by
          have h1 : (u_ja : ZMod q') * (u₀ : ZMod q') * (c : ZMod q') = -(u_h : ZMod q') := by
            rw [hu₀]; simp only [u_ja, u_h, ZMod.coe_unitOfCoprime]; exact hmul_eq
          calc (c : ZMod q') = ((↑u₀⁻¹ : ZMod q') * (↑u_ja⁻¹ : ZMod q')) * ((u_ja : ZMod q') * (u₀ : ZMod q') * (c : ZMod q')) := by
                have ha1 := Units.inv_mul u_ja; have hu1 := Units.inv_mul u₀
                calc (c : ZMod q') = 1 * (1 * (c : ZMod q')) := by ring
                  _ = ((↑u₀⁻¹ : ZMod q') * (u₀ : ZMod q')) * (((↑u_ja⁻¹ : ZMod q') * (u_ja : ZMod q')) * (c : ZMod q')) := by rw [ha1, hu1]
                  _ = _ := by ring
            _ = ((↑u₀⁻¹ : ZMod q') * (↑u_ja⁻¹ : ZMod q')) * (-(u_h : ZMod q')) := by rw [h1]
            _ = (v_of u₀ : ZMod q') := by rw [hv_val u₀]; simp only [u_h, u_ja, ZMod.coe_unitOfCoprime, coe_unitOfCoprime_inv, Nat.cast_mul]; ring
        symm
        rw [Finset.sum_eq_single u₀]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hu₀.symm, hc₀⟩)]
        · intro u _ hne; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hne (Units.ext (h.1.symm.trans hu₀.symm)))
        · intro hnot; exact False.elim (hnot (Finset.mem_univ u₀))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]; symm
        refine Finset.sum_eq_zero fun u _ => ite_eq_right_of_eq_false _ _ (eq_false fun h => hd ?_)
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast; rw [h.1, h.2, hv_val u]
        have h1 : (j : ZMod q') * (a : ZMod q') * ((j * a : ZMod q')⁻¹) = 1 := by
          have : ((j * a : ℕ) : ZMod q') * ((j * a : ZMod q')⁻¹) = 1 := by
            have := Units.mul_inv u_ja; simpa only [u_ja, ZMod.coe_unitOfCoprime, coe_unitOfCoprime_inv, Nat.cast_mul] using this
          simpa only [Nat.cast_mul] using this
        have h2 : (u : ZMod q') * (↑u⁻¹ : ZMod q') = 1 := Units.mul_inv u
        calc (j : ZMod q') * ((a : ZMod q') * (u : ZMod q') * -((h₁ : ZMod q') * (j * a : ZMod q')⁻¹ * (↑u⁻¹ : ZMod q'))) + (h₁ : ZMod q')
            = -(((j : ZMod q') * (a : ZMod q') * (j * a : ZMod q')⁻¹) * ((u : ZMod q') * (↑u⁻¹ : ZMod q')) * (h₁ : ZMod q')) + (h₁ : ZMod q') := by ring
          _ = 0 := by rw [h1, h2]; ring
    simp_rw [hstep, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := Finset.Icc 1 ⌊2 * C⌋₊)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (b : ZMod q') = (u : ZMod q')
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : (c : ZMod q') = (v_of u : ZMod q')
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hb, hc⟩), ite_eq_left_of_eq_true _ _ (eq_true hc), mul_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hc h.2), ite_eq_right_of_eq_false _ _ (eq_false hc), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      refine Finset.sum_eq_zero fun c _ => by rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hb h.1), mul_zero]
  -- Main-Term side: `(b * c).Coprime q' ↔ ∃ u v : (ZMod q')ˣ, (b : ZMod q') = u ∧ (c : ZMod q') = v`!
  have hMT_eq : (∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
        F (b : ℝ) (c : ℝ) * (if (b * c).Coprime q' then ((Nat.totient q' : ℂ)⁻¹) else 0)) =
      ((Nat.totient q' : ℂ)⁻¹) * ∑ u : (ZMod q')ˣ, ∑ v : (ZMod q')ˣ,
        ∑ b ∈ (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun b : ℕ => (b : ZMod q') = (u : ZMod q')),
        ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c : ℕ => (c : ZMod q') = (v : ZMod q')), F (b : ℝ) (c : ℝ) := by
    have hstep (b c : ℕ) :
        (if (b * c).Coprime q' then (1 : ℂ) else 0) =
        ∑ u : (ZMod q')ˣ, ∑ v : (ZMod q')ˣ,
          if (b : ZMod q') = (u : ZMod q') ∧ (c : ZMod q') = (v : ZMod q') then (1 : ℂ) else 0 := by
      by_cases hc : (b * c).Coprime q'
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        have hbc := Nat.coprime_mul_iff_left.mp hc
        let u₀ := ZMod.unitOfCoprime b hbc.1
        let v₀ := ZMod.unitOfCoprime c hbc.2
        symm
        rw [Finset.sum_eq_single u₀]
        · rw [Finset.sum_eq_single v₀]
          · exact ite_eq_left_of_eq_true _ _ (eq_true ⟨(ZMod.coe_unitOfCoprime b hbc.1).symm, (ZMod.coe_unitOfCoprime c hbc.2).symm⟩)
          · intro v _ hne; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hne (Units.ext (h.2.symm.trans (ZMod.coe_unitOfCoprime c hbc.2).symm)))
          · intro hnot; exact False.elim (hnot (Finset.mem_univ v₀))
        · intro u _ hne; refine Finset.sum_eq_zero fun v _ =>
            ite_eq_right_of_eq_false _ _ (eq_false fun h => hne (Units.ext (h.1.symm.trans (ZMod.coe_unitOfCoprime b hbc.1).symm)))
        · intro hnot; exact False.elim (hnot (Finset.mem_univ u₀))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; symm
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hc ?_)
        have hb : b.Coprime q' := (ZMod.isUnit_iff_coprime b q').mp (h.1 ▸ u.isUnit)
        have hc' : c.Coprime q' := (ZMod.isUnit_iff_coprime c q').mp (h.2 ▸ v.isUnit)
        exact hb.mul_left hc'
    have hpull : (∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
          F (b : ℝ) (c : ℝ) * (if (b * c).Coprime q' then ((Nat.totient q' : ℂ)⁻¹) else 0)) =
        ((Nat.totient q' : ℂ)⁻¹) * ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
          F (b : ℝ) (c : ℝ) * (if (b * c).Coprime q' then (1 : ℂ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    rw [hpull]; congr 1
    simp_rw [hstep, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := Finset.Icc 1 ⌊2 * C⌋₊)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (b : ZMod q') = (u : ZMod q')
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : (c : ZMod q') = (v : ZMod q')
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hb, hc⟩), ite_eq_left_of_eq_true _ _ (eq_true hc), mul_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hc h.2), ite_eq_right_of_eq_false _ _ (eq_false hc), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      refine Finset.sum_eq_zero fun c _ => by rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hb h.1), mul_zero]
  -- Substitute `h2d_uv` into BOTH `hAP_eq` and `hMT_eq` and combine inside `∑' kl : ℤ × ℤ`!
  have hsplit_sub : (∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
        F (b : ℝ) (c : ℝ) *
          ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℂ) else 0) -
           (if (b * c).Coprime q' then ((Nat.totient q' : ℂ)⁻¹) else 0))) =
      (∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
        F (b : ℝ) (c : ℝ) * (if q' ∣ j * (a * b * c) + h₁ then (1 : ℂ) else 0)) -
      (∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
        F (b : ℝ) (c : ℝ) * (if (b * c).Coprime q' then ((Nat.totient q' : ℂ)⁻¹) else 0)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit_sub, hAP_eq, hMT_eq]
  simp_rw [h2d_uv, ← Finset.mul_sum]
  have hsumm_uv (u v : ZMod q') : Summable (fun kl : ℤ × ℤ =>
      ZMod.stdAddChar ((kl.1 : ZMod q') * u + (kl.2 : ZMod q') * v) *
        scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))) :=
    Summable.of_norm_bounded hsumm_prod fun kl => by rw [norm_mul, norm_stdAddChar, one_mul]
  rw [(Summable.tsum_finsetSum (fun (u : (ZMod q')ˣ) _ => hsumm_uv (u : ZMod q') (v_of u : ZMod q'))).symm]
  have hMT_sum : (∑ u : (ZMod q')ˣ, ∑ v : (ZMod q')ˣ, ∑' kl : ℤ × ℤ,
        ZMod.stdAddChar ((kl.1 : ZMod q') * (u : ZMod q') + (kl.2 : ZMod q') * (v : ZMod q')) *
          scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))) =
      ∑' kl : ℤ × ℤ, scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
        (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0) := by
    have h1 : ∀ u : (ZMod q')ˣ, (∑ v : (ZMod q')ˣ, ∑' kl : ℤ × ℤ,
          ZMod.stdAddChar ((kl.1 : ZMod q') * (u : ZMod q') + (kl.2 : ZMod q') * (v : ZMod q')) *
            scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))) =
        ∑' kl : ℤ × ℤ, ∑ v : (ZMod q')ˣ,
          ZMod.stdAddChar ((kl.1 : ZMod q') * (u : ZMod q') + (kl.2 : ZMod q') * (v : ZMod q')) *
            scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) := fun u =>
      (Summable.tsum_finsetSum (fun (v : (ZMod q')ˣ) _ => hsumm_uv (u : ZMod q') (v : ZMod q'))).symm
    simp_rw [h1]
    rw [(Summable.tsum_finsetSum (fun (u : (ZMod q')ˣ) _ => summable_sum fun (v : (ZMod q')ˣ) _ => hsumm_uv (u : ZMod q') (v : ZMod q'))).symm]
    refine tsum_congr fun kl => ?_
    have h1 : ∀ u : (ZMod q')ˣ, (∑ v : (ZMod q')ˣ,
        ZMod.stdAddChar ((kl.1 : ZMod q') * (u : ZMod q') + (kl.2 : ZMod q') * (v : ZMod q')) *
          scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))) =
        ZMod.stdAddChar ((kl.1 : ZMod q') * (u : ZMod q')) *
          kloostermanSum q' (kl.2 : ZMod q') 0 * scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) := fun u => by
      rw [← Finset.sum_mul]
      refine congrArg (· * _) ?_
      simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]
      refine congrArg (_ * ·) ?_
      unfold kloostermanSum; simp only [zero_mul, add_zero]
    simp_rw [h1, ← Finset.sum_mul]
    rw [mul_comm]
    refine congrArg (_ * ·) ?_
    refine congrArg (· * _) ?_
    unfold kloostermanSum; simp only [zero_mul, add_zero]
  rw [hMT_sum]
  have hAP_kl : (∑' kl : ℤ × ℤ, ∑ u : (ZMod q')ˣ,
        ZMod.stdAddChar ((kl.1 : ZMod q') * (u : ZMod q') + (kl.2 : ZMod q') * (v_of u : ZMod q')) *
          scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))) =
      ∑' kl : ℤ × ℤ, scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
        kloostermanSum q' (kl.1 : ZMod q') (-((kl.2 : ZMod q') * (h₁ : ZMod q') * ((j * a : ZMod q')⁻¹))) := by
    refine tsum_congr fun kl => ?_
    rw [← Finset.sum_mul, mul_comm]; congr 1
    unfold kloostermanSum
    refine Finset.sum_congr rfl fun u _ => by rw [hv_val u]; congr 1; ring
  rw [hAP_kl]
  have hsumm_ap : Summable (fun kl : ℤ × ℤ => scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
      kloostermanSum q' (kl.1 : ZMod q') (-((kl.2 : ZMod q') * (h₁ : ZMod q') * ((j * a : ZMod q')⁻¹)))) := by
    refine Summable.of_norm_bounded (hsumm_prod.mul_right (q' : ℝ)) fun kl => ?_
    rw [norm_mul]
    have hkl_triv : ‖kloostermanSum q' (kl.1 : ZMod q') (-((kl.2 : ZMod q') * (h₁ : ZMod q') * ((j * a : ZMod q')⁻¹)))‖ ≤ (q' : ℝ) := by
      unfold kloostermanSum
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_stdAddChar, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ZMod.card_units_eq_totient]
      exact_mod_cast Nat.totient_le q'
    exact mul_le_mul_of_nonneg_left hkl_triv (norm_nonneg _)
  have hsumm_mt : Summable (fun kl : ℤ × ℤ => scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
      (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 / (Nat.totient q' : ℂ))) := by
    refine Summable.of_norm_bounded (hsumm_prod.mul_right ((q' : ℝ) ^ 2)) fun kl => ?_
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
    have hram : ∀ m : ZMod q', ‖kloostermanSum q' m 0‖ ≤ (q' : ℝ) := fun m => by
      unfold kloostermanSum
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_stdAddChar, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
      exact_mod_cast Nat.totient_le q'
    have hphi1 : (1 : ℝ) ≤ (Nat.totient q' : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q')
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖kloostermanSum q' (kl.1 : ZMod q') 0‖ * ‖kloostermanSum q' (kl.2 : ZMod q') 0‖ / (Nat.totient q' : ℝ)
        ≤ ((q' : ℝ) * (q' : ℝ)) / 1 := div_le_div₀ (by positivity) (mul_le_mul (hram _) (hram _) (norm_nonneg _) (by positivity)) zero_lt_one hphi1
      _ = (q' : ℝ) ^ 2 := by rw [div_one, sq]
  have hmt_pull : ((Nat.totient q' : ℂ)⁻¹) * (((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
        scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
          (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0)) =
      ((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
        scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
          (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 / (Nat.totient q' : ℂ)) := by
    rw [mul_left_comm]; congr 1; rw [← tsum_mul_left]
    refine tsum_congr fun kl => by ring
  rw [hmt_pull, ← mul_sub, ← hsumm_ap.tsum_sub hsumm_mt]
  congr 1
  refine tsum_congr fun kl => ?_
  rw [← mul_sub]
  -- EXACT CANCELLATION whenever `kl.1 = 0 ∨ kl.2 = 0`!
  by_cases hnz : kl.1 ≠ 0 ∧ kl.2 ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hnz)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)]
    have hphi_ne : (Nat.totient q' : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q')).ne'
    have hkl00 : kloostermanSum q' (0 : ZMod q') 0 = (Nat.totient q' : ℂ) := by
      unfold kloostermanSum
      simp only [zero_mul, add_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ZMod.card_units_eq_totient]
    rw [not_and_or, not_ne_iff, not_ne_iff] at hnz
    rcases hnz with hk0 | hl0
    · -- `kl.1 = 0`: `S(0, -l h₁ (ja)⁻¹) = S(l, 0)` (since `-h₁ (ja)⁻¹` is a unit!) and `S(0, 0) / φ(q') = 1`!
      simp only [hk0, Int.cast_zero]
      rw [hkl00, mul_div_cancel_left₀ _ hphi_ne]
      have heq : kloostermanSum q' 0 (-((kl.2 : ZMod q') * (h₁ : ZMod q') * ((j * a : ZMod q')⁻¹))) =
          kloostermanSum q' (kl.2 : ZMod q') 0 := by
        let uw : (ZMod q')ˣ := (-1 : (ZMod q')ˣ) * u_h * u_ja⁻¹
        have huw : -((kl.2 : ZMod q') * (h₁ : ZMod q') * ((j * a : ZMod q')⁻¹)) =
            (uw : ZMod q') * (kl.2 : ZMod q') := by
          dsimp only [uw, u_h, u_ja]
          simp only [Units.val_mul, Units.val_neg, Units.val_one, ZMod.coe_unitOfCoprime,
            coe_unitOfCoprime_inv, Nat.cast_mul]; ring
        rw [huw, kloostermanSum_transfer_unit, mul_zero, kloostermanSum_swap]
      rw [heq, sub_self, mul_zero]
    · -- `kl.2 = 0`: `S(k, 0) - S(k, 0) * φ(q') / φ(q') = 0`!
      simp only [hl0, Int.cast_zero]
      rw [zero_mul, zero_mul, neg_zero, hkl00, mul_div_cancel_right₀ _ hphi_ne, sub_self, mul_zero]

/-! ### 4. Bound on the `k ≠ 0 ∧ l ≠ 0` Ramanujan Main-Term Sum -/

set_option maxHeartbeats 800000 in
/-- Bounds the surviving `k ≠ 0 ∧ l ≠ 0` Ramanujan sum `∑'_{k,l ≠ 0} ‖Fhat2D‖ * |r_{q'}(k)| * |r_{q'}(l)| / (φ(q') * q'^2)`
purely by `C * (q'.divisors.card)^2 * B * C * Λy * Λz / φ(q')`! -/
theorem scs_poisson2d_ramanujan_single_le {q' : ℕ} [NeZero q']
    {F : ℝ → ℝ → ℂ} {B C Λy Λz M₀ : ℝ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hΛy : 0 < Λy) (hΛz : 0 < Λz) (hM₀ : 0 ≤ M₀)
    (hcont : Continuous (Function.uncurry F))
    (hsupp : ∀ y z, (y ∉ Set.Icc (B / 2) (2 * B) ∨ z ∉ Set.Icc (C / 2) (2 * C)) → F y z = 0)
    (hsm_y : ∀ z, ContDiff ℝ 6 (fun y => F y z))
    (hsm_z : ∀ y, ContDiff ℝ 6 (fun z => F y z))
    (hb0 : ∀ y z, ‖F y z‖ ≤ M₀)
    (hby : ∀ y z, ‖iteratedDeriv 6 (fun u => F u z) y‖ ≤ M₀ * Λy ^ 6)
    (hbz : ∀ y z, ‖iteratedDeriv 6 (fun v => F y v) z‖ ≤ M₀ * Λz ^ 6) :
    ‖((q' : ℂ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ,
        if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
          scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
            (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 /
              (Nat.totient q' : ℂ))
        else 0‖ ≤
      (18432 * (q'.divisors.card : ℝ) ^ 2 * B * C * M₀ * (Λy + 1 / (q' : ℝ)) * (Λz + 1 / (q' : ℝ))) /
        (Nat.totient q' : ℝ) := by
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr (NeZero.pos q')
  have hphi_pos : (0 : ℝ) < (Nat.totient q' : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q'))
  have hB_pos : 0 < B := by linarith
  have hC_pos : 0 < C := by linarith
  -- 1D weighted gcd sum: `∑'_{k ≠ 0} (gcd(|k|, q') : ℝ) * (1 + |k| / (q' * Λ))⁻¹ ^ 3 ≤ 8 * τ(q') * (q' * Λ + 1)`!
  have h1d_gcd (Λ : ℝ) (hΛ : 0 < Λ) :
      Summable (fun k : ℤ => if k ≠ 0 then (Nat.gcd k.natAbs q' : ℝ) * (1 + |(k : ℝ) / (q' : ℝ)| / Λ)⁻¹ ^ 3 else 0) ∧
      (∑' k : ℤ, if k ≠ 0 then (Nat.gcd k.natAbs q' : ℝ) * (1 + |(k : ℝ) / (q' : ℝ)| / Λ)⁻¹ ^ 3 else 0) ≤
        8 * (q'.divisors.card : ℝ) * ((q' : ℝ) * Λ + 1) := by
    have hdom_d (d : ℕ) (hd : d ∈ q'.divisors) :
        Summable (fun m : ℕ => if 1 ≤ m then (d : ℝ) * (1 + ((d * m : ℕ) : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0) ∧
        (∑' m : ℕ, if 1 ≤ m then (d : ℝ) * (1 + ((d * m : ℕ) : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0) ≤
          4 * ((q' : ℝ) * Λ + 1) := by
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_R : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hd_le : (d : ℝ) ≤ (q' : ℝ) := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q') (Nat.dvd_of_mem_divisors hd)
      set α : ℝ := (d : ℝ) / ((q' : ℝ) * Λ)
      have hα_pos : 0 < α := by positivity
      have hterm_eq : ∀ m : ℕ, (1 + ((d * m : ℕ) : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 = (1 + α * (m : ℝ))⁻¹ ^ 3 := fun m => by
        dsimp only [α]; push_cast; congr 2; ring
      have hsumm_m : Summable (fun m : ℕ => if 1 ≤ m then (d : ℝ) * (1 + α * (m : ℝ))⁻¹ ^ 3 else 0) := by
        have hdom : Summable (fun m : ℕ => ((d : ℝ) / α ^ 3) * ((m : ℝ) ^ 3)⁻¹) :=
          (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).mul_left _
        refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_) hdom
        by_cases hm : 1 ≤ m
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have h1 : α * (m : ℝ) ≤ 1 + α * (m : ℝ) := by linarith
          have hinv : (1 + α * (m : ℝ))⁻¹ ^ 3 ≤ (α * (m : ℝ))⁻¹ ^ 3 :=
            pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) h1) 3
          calc (d : ℝ) * (1 + α * (m : ℝ))⁻¹ ^ 3 ≤ (d : ℝ) * (α * (m : ℝ))⁻¹ ^ 3 := mul_le_mul_of_nonneg_left hinv hd_R.le
            _ = ((d : ℝ) / α ^ 3) * ((m : ℝ) ^ 3)⁻¹ := by rw [mul_inv, mul_pow, inv_pow, inv_pow]; ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]; positivity
      refine ⟨hsumm_m.congr fun m => by split_ifs; rw [hterm_eq]; rfl, ?_⟩
      simp_rw [hterm_eq]
      -- Split `m ≤ ⌊1 / α⌋₊` (`≤ 1` each) and `m > ⌊1 / α⌋₊` (`≤ (α * m)^(-3)`):
      set M0 : ℕ := ⌊1 / α⌋₊
      have hsplit : (∑' m : ℕ, if 1 ≤ m then (d : ℝ) * (1 + α * (m : ℝ))⁻¹ ^ 3 else 0) =
          (∑ m ∈ Finset.Icc 1 M0, (d : ℝ) * (1 + α * (m : ℝ))⁻¹ ^ 3) +
          (∑' m : ℕ, (d : ℝ) * (1 + α * ((m + M0 + 1 : ℕ) : ℝ))⁻¹ ^ 3) := by
        refine (hsumm_m.sum_add_tsum_nat_add (M0 + 1)).symm.trans (congrArg₂ (· + ·) ?_ ?_)
        · rw [← Finset.sum_filter (p := fun m => 1 ≤ m)]
          have hfilt : (Finset.range (M0 + 1)).filter (fun m => 1 ≤ m) = Finset.Icc 1 M0 := by
            ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
          rw [hfilt]
        · refine tsum_congr fun m => by
            rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show m + (M0 + 1) = m + M0 + 1 by omega]
      rw [hsplit]
      have hpart1 : (∑ m ∈ Finset.Icc 1 M0, (d : ℝ) * (1 + α * (m : ℝ))⁻¹ ^ 3) ≤ (q' : ℝ) * Λ := by
        have hle1 (m : ℕ) : (d : ℝ) * (1 + α * (m : ℝ))⁻¹ ^ 3 ≤ (d : ℝ) := by
          have : (1 + α * (m : ℝ))⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [show 0 ≤ α * (m : ℝ) by positivity]))
          nlinarith
        calc _ ≤ ((Finset.Icc 1 M0).card : ℝ) * (d : ℝ) :=
              (Finset.sum_le_sum fun m _ => hle1 m).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ = (M0 : ℝ) * (d : ℝ) := by rw [Nat.card_Icc]; simp
          _ ≤ (1 / α) * (d : ℝ) := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hd_R.le
          _ = (q' : ℝ) * Λ := by dsimp only [α]; field_simp [hd_R.ne', hq'_pos.ne', hΛ.ne']
      have hpart2 : (∑' m : ℕ, (d : ℝ) * (1 + α * ((m + M0 + 1 : ℕ) : ℝ))⁻¹ ^ 3) ≤ 3 * ((q' : ℝ) * Λ + 1) := by
        have hM0_gt : 1 / α < (M0 : ℝ) + 1 := Nat.lt_floor_add_one (1 / α)
        have htele_M : Summable (fun m : ℕ => (2 : ℝ) / (((m + M0 + 1 : ℕ) : ℝ) * ((m + M0 + 2 : ℕ) : ℝ))) ∧
            (∑' m : ℕ, (2 : ℝ) / (((m + M0 + 1 : ℕ) : ℝ) * ((m + M0 + 2 : ℕ) : ℝ))) ≤ 2 / ((M0 + 1 : ℕ) : ℝ) := by
          have hsub : ∀ m : ℕ, (2 : ℝ) / (((m + M0 + 1 : ℕ) : ℝ) * ((m + M0 + 2 : ℕ) : ℝ)) =
              (2 : ℝ) / ((m + M0 + 1 : ℕ) : ℝ) - (2 : ℝ) / ((m + M0 + 2 : ℕ) : ℝ) := fun m => by
            push_cast; field_simp; ring
          have hps : ∀ N : ℕ, (∑ m ∈ Finset.range N, (2 : ℝ) / (((m + M0 + 1 : ℕ) : ℝ) * ((m + M0 + 2 : ℕ) : ℝ))) =
              2 / ((M0 + 1 : ℕ) : ℝ) - 2 / ((N + M0 + 1 : ℕ) : ℝ) := fun N => by
            induction N with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, ih, hsub k]; push_cast; ring
          have hfin : ∀ s : Finset ℕ,
              (∑ m ∈ s, (2 : ℝ) / (((m + M0 + 1 : ℕ) : ℝ) * ((m + M0 + 2 : ℕ) : ℝ))) ≤ 2 / ((M0 + 1 : ℕ) : ℝ) := fun s => by
            obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
            calc _ ≤ ∑ m ∈ Finset.range N, (2 : ℝ) / (((m + M0 + 1 : ℕ) : ℝ) * ((m + M0 + 2 : ℕ) : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity
              _ = 2 / ((M0 + 1 : ℕ) : ℝ) - 2 / ((N + M0 + 1 : ℕ) : ℝ) := hps N
              _ ≤ 2 / ((M0 + 1 : ℕ) : ℝ) := by linarith [show (0 : ℝ) ≤ 2 / ((N + M0 + 1 : ℕ) : ℝ) by positivity]
          have hs := summable_of_sum_le (fun _ => by positivity) hfin
          exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
        have hdom_m (m : ℕ) : (d : ℝ) * (1 + α * ((m + M0 + 1 : ℕ) : ℝ))⁻¹ ^ 3 ≤
            ((d : ℝ) / α ^ 2) * ((2 : ℝ) / (((m + M0 + 1 : ℕ) : ℝ) * ((m + M0 + 2 : ℕ) : ℝ))) := by
          have hk1 : (1 : ℝ) ≤ ((m + M0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + M0)
          have h2le : ((m + M0 + 2 : ℕ) : ℝ) ≤ 2 * ((m + M0 + 1 : ℕ) : ℝ) := by push_cast; linarith
          have h3ge : (1 + α * ((m + M0 + 1 : ℕ) : ℝ)) ^ 3 ≥ (α * ((m + M0 + 1 : ℕ) : ℝ)) ^ 2 := by
            have ha1 : 1 ≤ α * ((m + M0 + 1 : ℕ) : ℝ) := by
              have h1 : 1 < α * ((M0 : ℝ) + 1) := by rwa [div_lt_iff₀ hα_pos, mul_comm] at hM0_gt
              have h2 : (M0 : ℝ) + 1 ≤ ((m + M0 + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
              nlinarith
            have hge2 : α * ((m + M0 + 1 : ℕ) : ℝ) ≤ 1 + α * ((m + M0 + 1 : ℕ) : ℝ) := by linarith
            calc (α * ((m + M0 + 1 : ℕ) : ℝ)) ^ 2 ≤ (α * ((m + M0 + 1 : ℕ) : ℝ)) ^ 2 * (α * ((m + M0 + 1 : ℕ) : ℝ)) :=
                  le_mul_of_one_le_right (by positivity) ha1
              _ = (α * ((m + M0 + 1 : ℕ) : ℝ)) ^ 3 := by ring
              _ ≤ (1 + α * ((m + M0 + 1 : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hge2 3
          have hinv : (1 + α * ((m + M0 + 1 : ℕ) : ℝ))⁻¹ ^ 3 ≤ (α ^ 2)⁻¹ * (2 / (((m + M0 + 1 : ℕ) : ℝ) * ((m + M0 + 2 : ℕ) : ℝ))) := by
            rw [inv_pow]
            calc ((1 + α * ((m + M0 + 1 : ℕ) : ℝ)) ^ 3)⁻¹ ≤ ((α * ((m + M0 + 1 : ℕ) : ℝ)) ^ 2)⁻¹ :=
                  inv_anti₀ (by positivity) h3ge
              _ = (α ^ 2)⁻¹ * ((((m + M0 + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by rw [mul_pow, mul_inv]
              _ ≤ (α ^ 2)⁻¹ * (2 / (((m + M0 + 1 : ℕ) : ℝ) * ((m + M0 + 2 : ℕ) : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith
          exact (mul_le_mul_of_nonneg_left hinv hd_R.le).trans_eq (by ring)
        have hsumm_tail : Summable (fun m : ℕ => (d : ℝ) * (1 + α * ((m + M0 + 1 : ℕ) : ℝ))⁻¹ ^ 3) :=
          Summable.of_nonneg_of_le (fun _ => by positivity) hdom_m (htele_M.1.mul_left _)
        calc _ ≤ ∑' m : ℕ, ((d : ℝ) / α ^ 2) * ((2 : ℝ) / (((m + M0 + 1 : ℕ) : ℝ) * ((m + M0 + 2 : ℕ) : ℝ))) :=
              hsumm_tail.tsum_le_tsum hdom_m (htele_M.1.mul_left _)
          _ ≤ ((d : ℝ) / α ^ 2) * (2 / ((M0 + 1 : ℕ) : ℝ)) := by
              rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left htele_M.2 (by positivity)
          _ ≤ 2 * ((q' : ℝ) * Λ) := by
              have h1 : 1 < α * ((M0 + 1 : ℕ) : ℝ) := by
                push_cast; rwa [div_lt_iff₀ hα_pos, mul_comm] at hM0_gt
              have heq : ((d : ℝ) / α ^ 2) * (2 / ((M0 + 1 : ℕ) : ℝ)) =
                  2 * ((q' : ℝ) * Λ) / (α * ((M0 + 1 : ℕ) : ℝ)) := by
                dsimp only [α]; field_simp [hd_R.ne', hq'_pos.ne', hΛ.ne', (show ((M0 + 1 : ℕ) : ℝ) ≠ 0 by positivity)]
              rw [heq]; exact div_le_self (by positivity) h1.le
          _ ≤ 3 * ((q' : ℝ) * Λ + 1) := by linarith [show 0 < (q' : ℝ) * Λ by positivity]
      linarith
    -- Now bound `∑'_{k ≠ 0} gcd(|k|, q') * (...)` by `2 * ∑_{d ∣ q'} ∑'_{m ≥ 1} d * (...)`!
    have hsum_nat : Summable (fun n : ℕ => if 1 ≤ n then (Nat.gcd n q' : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0) ∧
        (∑' n : ℕ, if 1 ≤ n then (Nat.gcd n q' : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0) ≤
          4 * (q'.divisors.card : ℝ) * ((q' : ℝ) * Λ + 1) := by
      have hdom_n (n : ℕ) :
          (if 1 ≤ n then (Nat.gcd n q' : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0) ≤
          ∑ d ∈ q'.divisors, if 1 ≤ n ∧ d ∣ n then (d : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0 := by
        by_cases hn : 1 ≤ n
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
          have hmem : Nat.gcd n q' ∈ q'.divisors :=
            Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q', (NeZero.pos q').ne'⟩
          have hdvd : Nat.gcd n q' ∣ n := Nat.gcd_dvd_left n q'
          have h1 := Finset.single_le_sum (f := fun d => if 1 ≤ n ∧ d ∣ n then (d : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0)
            (fun _ _ => by split_ifs <;> positivity) hmem
          simpa only [hn, hdvd, and_self, ite_true] using h1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hsumm_d_nat (d : ℕ) (hd : d ∈ q'.divisors) :
          Summable (fun n : ℕ => if 1 ≤ n ∧ d ∣ n then (d : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0) ∧
          (∑' n : ℕ, if 1 ≤ n ∧ d ∣ n then (d : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0) ≤
            ∑' m : ℕ, if 1 ≤ m then (d : ℝ) * (1 + ((d * m : ℕ) : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0 := by
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hfin : ∀ s : Finset ℕ,
            (∑ n ∈ s, if 1 ≤ n ∧ d ∣ n then (d : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0) ≤
              ∑' m : ℕ, if 1 ≤ m then (d : ℝ) * (1 + ((d * m : ℕ) : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0 := fun s => by
          rw [← Finset.sum_filter]
          have heq : (∑ n ∈ s.filter (fun n => 1 ≤ n ∧ d ∣ n), (d : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3) =
              ∑ m ∈ (s.filter (fun n => 1 ≤ n ∧ d ∣ n)).image (· / d),
                if 1 ≤ m then (d : ℝ) * (1 + ((d * m : ℕ) : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0 := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun n hn => ?_
              have hn1 := (Finset.mem_filter.mp hn).2.1
              have hdn := (Finset.mem_filter.mp hn).2.2
              have hm1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd_pos
              simp only [hm1, ↓reduceIte, Nat.mul_div_cancel' hdn]
            · intro n₁ h₁ n₂ h₂ hdiv
              have hd1 := (Finset.mem_filter.mp h₁).2.2
              have hd2 := (Finset.mem_filter.mp h₂).2.2
              dsimp only at hdiv
              rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv]
          rw [heq]
          exact (hdom_d d hd).1.sum_le_tsum _ fun _ _ => by split_ifs <;> positivity
        have hs := summable_of_sum_le (fun _ => by split_ifs <;> positivity) hfin
        exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
      have hsumm_sum : Summable (fun n : ℕ => ∑ d ∈ q'.divisors, if 1 ≤ n ∧ d ∣ n then (d : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0) :=
        summable_sum fun d hd => (hsumm_d_nat d hd).1
      have hsumm_lhs : Summable (fun n : ℕ => if 1 ≤ n then (Nat.gcd n q' : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hdom_n hsumm_sum
      refine ⟨hsumm_lhs, ?_⟩
      calc _ ≤ ∑' n : ℕ, ∑ d ∈ q'.divisors, if 1 ≤ n ∧ d ∣ n then (d : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0 :=
            hsumm_lhs.tsum_le_tsum hdom_n hsumm_sum
        _ = ∑ d ∈ q'.divisors, ∑' n : ℕ, if 1 ≤ n ∧ d ∣ n then (d : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0 :=
            Summable.tsum_finsetSum (fun d hd => (hsumm_d_nat d hd).1)
        _ ≤ ∑ _d ∈ q'.divisors, (4 * ((q' : ℝ) * Λ + 1)) :=
            Finset.sum_le_sum fun d hd => (hsumm_d_nat d hd).2.trans (hdom_d d hd).2
        _ = 4 * (q'.divisors.card : ℝ) * ((q' : ℝ) * Λ + 1) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    -- Lift from `ℕ` to `ℤ` using `scs_summable_and_tsum_int_of_nat`!
    let fZ : ℤ → ℝ := fun k => if k ≠ 0 then (Nat.gcd k.natAbs q' : ℝ) * (1 + |(k : ℝ) / (q' : ℝ)| / Λ)⁻¹ ^ 3 else 0
    have hf_pos (n : ℕ) : fZ (n : ℤ) = if 1 ≤ n then (Nat.gcd n q' : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0 := by
      dsimp only [fZ]
      by_cases hn : 1 ≤ n
      · have hne : (n : ℤ) ≠ 0 := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hne), ite_eq_left_of_eq_true _ _ (eq_true hn)]
        simp only [Int.natAbs_natCast, Int.cast_natCast, abs_div, abs_of_pos hq'_pos, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), div_div]
      · have hn0 : n = 0 := by omega
        subst hn0; simp
    have hf_neg_nat (n : ℕ) : fZ (-(n : ℤ)) = if 1 ≤ n then (Nat.gcd n q' : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0 := by
      dsimp only [fZ]
      by_cases hn : 1 ≤ n
      · have hne : (-(n : ℤ)) ≠ 0 := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hne), ite_eq_left_of_eq_true _ _ (eq_true hn)]
        simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_div, abs_neg,
          abs_div, abs_of_pos hq'_pos, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), div_div]
      · have hn0 : n = 0 := by omega
        subst hn0; simp
    have hZ := scs_summable_and_tsum_int_of_nat (f := fZ) (fun _ => by dsimp only [fZ]; split_ifs <;> positivity)
      (hsum_nat.1.congr fun n => (hf_pos n).symm) (hsum_nat.1.congr fun n => (hf_neg_nat n).symm)
    refine ⟨hZ.1, hZ.2.trans ?_⟩
    have hp : (∑' n : ℕ, fZ (n : ℤ)) = ∑' n : ℕ, if 1 ≤ n then (Nat.gcd n q' : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0 :=
      tsum_congr hf_pos
    have hn : (∑' n : ℕ, fZ (-(n : ℤ))) = ∑' n : ℕ, if 1 ≤ n then (Nat.gcd n q' : ℝ) * (1 + (n : ℝ) / ((q' : ℝ) * Λ))⁻¹ ^ 3 else 0 :=
      tsum_congr hf_neg_nat
    rw [hp, hn]; linarith [hsum_nat.2]
  -- Combine `h1d_gcd Λy` and `h1d_gcd Λz` with `scsFhat2D_decay_of_1d (m := 3)` and `norm_kloostermanSum_zero_right_le`!
  let D : ℝ := 2 * (2 : ℝ) ^ 6 * ((3 / 2 * B) * (3 / 2 * C) * M₀)
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have hpt_bd (kl : ℤ × ℤ) :
      ‖if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
          scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
            (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 / (Nat.totient q' : ℂ))
        else 0‖ ≤
      (D / (Nat.totient q' : ℝ)) *
        ((if kl.1 ≠ 0 then (Nat.gcd kl.1.natAbs q' : ℝ) * (1 + |(kl.1 : ℝ) / (q' : ℝ)| / Λy)⁻¹ ^ 3 else 0) *
         (if kl.2 ≠ 0 then (Nat.gcd kl.2.natAbs q' : ℝ) * (1 + |(kl.2 : ℝ) / (q' : ℝ)| / Λz)⁻¹ ^ 3 else 0)) := by
    by_cases hnz : kl.1 ≠ 0 ∧ kl.2 ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnz), ite_eq_left_of_eq_true _ _ (eq_true hnz.1),
        ite_eq_left_of_eq_true _ _ (eq_true hnz.2)]
      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
      have hF := scsFhat2D_decay_of_1d (m := 3) hB_pos hC_pos hΛy hΛz hM₀ hcont hsupp hsm_y hsm_z hb0 hby hbz
        ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))
      have hr1 : ‖kloostermanSum q' (kl.1 : ZMod q') 0‖ ≤ (Nat.gcd kl.1.natAbs q' : ℝ) := by
        rw [Nat.gcd_comm]; exact norm_kloostermanSum_zero_right_le q' hnz.1
      have hr2 : ‖kloostermanSum q' (kl.2 : ZMod q') 0‖ ≤ (Nat.gcd kl.2.natAbs q' : ℝ) := by
        rw [Nat.gcd_comm]; exact norm_kloostermanSum_zero_right_le q' hnz.2
      calc ‖scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ))‖ *
            (‖kloostermanSum q' (kl.1 : ZMod q') 0‖ * ‖kloostermanSum q' (kl.2 : ZMod q') 0‖ / (Nat.totient q' : ℝ))
          ≤ (D * (1 + |(kl.1 : ℝ) / (q' : ℝ)| / Λy)⁻¹ ^ 3 * (1 + |(kl.2 : ℝ) / (q' : ℝ)| / Λz)⁻¹ ^ 3) *
              (((Nat.gcd kl.1.natAbs q' : ℝ) * (Nat.gcd kl.2.natAbs q' : ℝ)) / (Nat.totient q' : ℝ)) :=
            mul_le_mul hF (div_le_div_of_nonneg_right (mul_le_mul hr1 hr2 (norm_nonneg _) (Nat.cast_nonneg _)) hphi_pos.le)
              (by positivity) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnz), norm_zero]; positivity
  have hprod_base := scs_summable_prod_mul (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> positivity)
    (h1d_gcd Λy hΛy).1 (h1d_gcd Λz hΛz).1
  have hprod_summ := hprod_base.mul_left (D / (Nat.totient q' : ℝ))
  have hsumm_lhs : Summable (fun kl : ℤ × ℤ =>
      if kl.1 ≠ 0 ∧ kl.2 ≠ 0 then
        scsFhat2D F ((kl.1 : ℝ) / (q' : ℝ)) ((kl.2 : ℝ) / (q' : ℝ)) *
          (kloostermanSum q' (kl.1 : ZMod q') 0 * kloostermanSum q' (kl.2 : ZMod q') 0 / (Nat.totient q' : ℂ))
      else 0) :=
    Summable.of_norm_bounded hprod_summ hpt_bd
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((q' : ℝ) ^ 2)⁻¹ * ‖∑' kl : ℤ × ℤ, _‖
      ≤ ((q' : ℝ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsumm_lhs.norm) (by positivity)
    _ ≤ ((q' : ℝ) ^ 2)⁻¹ * ∑' kl : ℤ × ℤ, (D / (Nat.totient q' : ℝ)) * _ :=
        mul_le_mul_of_nonneg_left (hsumm_lhs.norm.tsum_le_tsum hpt_bd hprod_summ) (by positivity)
    _ = ((q' : ℝ) ^ 2)⁻¹ * ((D / (Nat.totient q' : ℝ)) *
          ((∑' k : ℤ, if k ≠ 0 then (Nat.gcd k.natAbs q' : ℝ) * (1 + |(k : ℝ) / (q' : ℝ)| / Λy)⁻¹ ^ 3 else 0) *
           (∑' l : ℤ, if l ≠ 0 then (Nat.gcd l.natAbs q' : ℝ) * (1 + |(l : ℝ) / (q' : ℝ)| / Λz)⁻¹ ^ 3 else 0))) := by
        rw [tsum_mul_left, hprod_base.tsum_prod' (fun b => by
          dsimp only
          exact (h1d_gcd Λz hΛz).1.mul_left (if b ≠ 0 then (Nat.gcd b.natAbs q' : ℝ) * (1 + |(b : ℝ) / (q' : ℝ)| / Λy)⁻¹ ^ 3 else 0))]
        simp_rw [tsum_mul_left, tsum_mul_right]
    _ ≤ ((q' : ℝ) ^ 2)⁻¹ * ((D / (Nat.totient q' : ℝ)) *
          ((8 * (q'.divisors.card : ℝ) * ((q' : ℝ) * Λy + 1)) * (8 * (q'.divisors.card : ℝ) * ((q' : ℝ) * Λz + 1)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul (h1d_gcd Λy hΛy).2 (h1d_gcd Λz hΛz).2 (tsum_nonneg fun _ => by split_ifs <;> positivity) (by positivity))
          (by positivity)) (by positivity)
    _ = (18432 * (q'.divisors.card : ℝ) ^ 2 * B * C * M₀ * (Λy + 1 / (q' : ℝ)) * (Λz + 1 / (q' : ℝ))) /
          (Nat.totient q' : ℝ) := by
        dsimp only [D]; field_simp [hq'_pos.ne', hphi_pos.ne']; ring

end Bfi47Scs
