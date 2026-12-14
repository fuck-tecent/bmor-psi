import Mathlib
import Conjectures.Goldbach.PolynomialFourierTransference
import Conjectures.Goldbach.PrimeLocalCompatibleColors

/-!
Ternary Bohr-autocorrelation transference principle in `ZMod M` at restriction exponent
`p = 29 / 10 < 3`, reusable core for Matomaki-Shao (2017).
-/

namespace MatomakiShao2017

open Finset Real
open scoped ComplexConjugate BigOperators

noncomputable section

private lemma nat_mod_def (a b : ℕ) : Nat.mod a b = HMod.hMod a b := rfl

private def conv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  PolynomialTransfer.E (fun y => f y * g (x - y))

private def refl {M : ℕ} (f : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  f (-x)

private def trilinear {M : ℕ} [NeZero M] (f₁ f₂ f₃ : ZMod M → ℝ) : ℝ :=
  PolynomialTransfer.E (fun x => conv f₁ f₂ x * f₃ (-x))

private lemma conv_nonneg {M : ℕ} [NeZero M] {f g : ZMod M → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ZMod M) : 0 ≤ conv f g x :=
  PolynomialTransfer.Enonneg fun y => mul_nonneg (hf y) (hg (x - y))

private lemma conv_mono_left {M : ℕ} [NeZero M] {f₁ f₂ g : ZMod M → ℝ}
    (h12 : ∀ x, f₁ x ≤ f₂ x) (hg : ∀ x, 0 ≤ g x) (x : ZMod M) :
    conv f₁ g x ≤ conv f₂ g x :=
  PolynomialTransfer.Emono fun y => mul_le_mul_of_nonneg_right (h12 y) (hg (x - y))

private lemma conv_sub_left {M : ℕ} [NeZero M] (f₁ f₂ g : ZMod M → ℝ) (x : ZMod M) :
    conv (fun y => f₁ y - f₂ y) g x = conv f₁ g x - conv f₂ g x := by
  unfold conv
  rw [← PolynomialTransfer.Esub]
  congr 1; funext y; ring

private lemma conv_const_left {M : ℕ} [NeZero M] (c : ℝ) (g : ZMod M → ℝ) (x : ZMod M) :
    conv (fun _ => c) g x = c * PolynomialTransfer.E g := by
  unfold conv
  rw [PolynomialTransfer.Emul]
  congr 1
  unfold PolynomialTransfer.E
  congr 1
  exact Equiv.sum_comp (Equiv.subLeft x) g

private lemma E_conv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    PolynomialTransfer.E (conv f g) = PolynomialTransfer.E f * PolynomialTransfer.E g := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  unfold conv
  simp only [PolynomialTransfer.E]
  rw [← sum_div, sum_comm, div_div]
  have hinner : ∀ y : ZMod M, ∑ x : ZMod M, f y * g (x - y) = f y * ∑ z : ZMod M, g z := by
    intro y
    rw [← mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.subRight y) g
  simp_rw [hinner, ← sum_mul]
  field_simp [hM]

private lemma ch_add_right {M : ℕ} [NeZero M] (r x y : ZMod M) :
    PolynomialTransfer.ch r (x + y) = PolynomialTransfer.ch r x * PolynomialTransfer.ch r y := by
  unfold PolynomialTransfer.ch
  rw [← AddChar.map_add_eq_mul]
  congr 1; ring

private lemma F_conv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) (r : ZMod M) :
    PolynomialTransfer.F (conv f g) r = PolynomialTransfer.F f r * PolynomialTransfer.F g r := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  unfold PolynomialTransfer.F PolynomialTransfer.C conv PolynomialTransfer.E
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    div_mul_eq_mul_div, ← sum_div, sum_mul, div_div]
  rw [sum_comm]
  have hinner : ∀ y : ZMod M,
      ∑ x : ZMod M, (f y : ℂ) * (g (x - y) : ℂ) * PolynomialTransfer.ch r x =
      ((f y : ℂ) * PolynomialTransfer.ch r y) *
        ∑ z : ZMod M, (g z : ℂ) * PolynomialTransfer.ch r z := by
    intro y
    rw [mul_sum]
    refine (sum_congr rfl fun x _ => ?_).trans (Equiv.sum_comp (Equiv.subRight y)
      (fun z => (f y : ℂ) * PolynomialTransfer.ch r y * ((g z : ℂ) * PolynomialTransfer.ch r z)))
    have hch : PolynomialTransfer.ch r x =
        PolynomialTransfer.ch r y * PolynomialTransfer.ch r (x - y) := by
      rw [← ch_add_right]; congr 1; ring
    dsimp [Equiv.subRight]
    rw [hch]; ring
  simp_rw [hinner, ← sum_mul]
  field_simp [hM]

private lemma F_refl {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (r : ZMod M) :
    PolynomialTransfer.F (refl f) r = conj (PolynomialTransfer.F f r) := by
  unfold PolynomialTransfer.F PolynomialTransfer.C refl
  rw [map_div₀, map_natCast, map_sum]
  congr 1
  refine (Equiv.sum_comp (Equiv.neg (ZMod M))
    (fun x : ZMod M => (f (-x) : ℂ) * PolynomialTransfer.ch r x)).symm.trans
    (sum_congr rfl fun x _ => ?_)
  dsimp [Equiv.neg]
  rw [neg_neg, map_mul, Complex.conj_ofReal, PolynomialTransfer.cflip]

private lemma abs_conv_le_fourier {M : ℕ} [NeZero M] (h g : ZMod M → ℝ) (x : ZMod M) :
    |conv h g x| ≤ ∑ r : ZMod M, ‖PolynomialTransfer.F h r‖ * ‖PolynomialTransfer.F g r‖ := by
  have hinv := PolynomialTransfer.inversion (conv h g) x
  have hnorm : |conv h g x| = ‖(conv h g x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ← hinv, PolynomialTransfer.P]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [F_conv, norm_mul, norm_mul, PolynomialTransfer.cn, mul_one]

private lemma trilinear_fourier {M : ℕ} [NeZero M] (f₁ f₂ f₃ : ZMod M → ℝ) :
    (trilinear f₁ f₂ f₃ : ℂ) =
      ∑ r : ZMod M, PolynomialTransfer.F f₁ r * PolynomialTransfer.F f₂ r * PolynomialTransfer.F f₃ r := by
  have heq : trilinear f₁ f₂ f₃ = conv (conv f₁ f₂) f₃ 0 := by
    unfold trilinear conv
    congr 1; funext x; rw [zero_sub]
  rw [heq, ← PolynomialTransfer.inversion (conv (conv f₁ f₂) f₃) 0, PolynomialTransfer.P]
  refine sum_congr rfl fun r _ => ?_
  rw [F_conv, F_conv, neg_zero]
  simp [PolynomialTransfer.ch]

private lemma norm_exp_I_sub_one (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  rw [Complex.exp_mul_I]
  have hre : (Complex.cos θ + Complex.sin θ * Complex.I - 1).re = Real.cos θ - 1 := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (Complex.cos θ + Complex.sin θ * Complex.I - 1).im = Real.sin θ := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  apply le_of_sq_le_sq _ (abs_nonneg θ)
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq θ
  have h2 := Real.cos_two_mul (θ / 2)
  have hcs2 := Real.cos_sq_add_sin_sq (θ / 2)
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hdouble : 2 * (θ / 2) = θ := by ring
  rw [hdouble] at h2
  nlinarith

private lemma bohr_set_card_lower {M : ℕ} [NeZero M] (Λ : Finset (ZMod M)) {ρ : ℝ} (hρ : 0 < ρ) :
    let L : ℕ := ⌈2 * Real.pi / ρ⌉₊ + 1
    let B : Finset (ZMod M) := Finset.univ.filter (fun y => ∀ r ∈ Λ, ‖PolynomialTransfer.ch r y - 1‖ ≤ ρ)
    1 ≤ B.card ∧ (M : ℝ) / ((L : ℝ) ^ Λ.card) ≤ (B.card : ℝ) := by
  classical
  intro L B
  have hMpos : 0 < M := NeZero.pos M
  have hLpos : 0 < L := Nat.succ_pos _
  have hLpos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have h2pi : 2 * Real.pi / (L : ℝ) ≤ ρ := by
    rw [div_le_iff₀ hLpos_r]
    have h1 : 2 * Real.pi / ρ ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 := (div_le_iff₀ hρ).mp h1
    linarith
  let box : ZMod M → ({r // r ∈ Λ} → Fin L) := fun y r =>
    ⟨((r.1 * y).val * L) / M,
      Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (r.1 * y).val_lt hLpos)⟩
  have hsum_fib : ∑ c : {r // r ∈ Λ} → Fin L, (Finset.univ.filter (fun y : ZMod M => box y = c)).card = M := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [ZMod.card]
  have hboxes_ne : (Finset.univ : Finset ({r // r ∈ Λ} → Fin L)).Nonempty :=
    ⟨fun _ => ⟨0, hLpos⟩, mem_univ _⟩
  obtain ⟨c0, _, hc0_max⟩ := Finset.exists_max_image _ (fun c => (Finset.univ.filter (fun y : ZMod M => box y = c)).card) hboxes_ne
  let F : Finset (ZMod M) := Finset.univ.filter (fun y : ZMod M => box y = c0)
  have hcard_boxes : Fintype.card ({r // r ∈ Λ} → Fin L) = L ^ Λ.card := by
    simp [Fintype.card_pi, Fintype.card_coe]
  have hM_le : M ≤ L ^ Λ.card * F.card := by
    calc
      M = ∑ c : {r // r ∈ Λ} → Fin L, (Finset.univ.filter (fun y : ZMod M => box y = c)).card := hsum_fib.symm
      _ ≤ ∑ _c : {r // r ∈ Λ} → Fin L, F.card := sum_le_sum fun c hc => hc0_max c hc
      _ = L ^ Λ.card * F.card := by rw [sum_const, card_univ, hcard_boxes, smul_eq_mul]
  have hFne : F.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have : F.card = 0 := by omega
    rw [this, mul_zero] at hM_le
    omega
  obtain ⟨y0, hy0⟩ := hFne
  have hy0_eq : box y0 = c0 := (mem_filter.mp hy0).2
  let S : Finset (ZMod M) := F.image (fun y => y - y0)
  have hSsub : S ⊆ B := by
    intro z hz
    rcases mem_image.mp hz with ⟨y, hy, rfl⟩
    have hy_eq : box y = c0 := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _, fun r hr => ?_⟩
    let u : ℕ := (r * y).val
    let v : ℕ := (r * y0).val
    have hq_eq : (u * L) / M = (v * L) / M := by
      have := congrFun (hy_eq.trans hy0_eq.symm) ⟨r, hr⟩
      exact congrArg Fin.val this
    have hdiff_nat : |(u : ℝ) - (v : ℝ)| * (L : ℝ) ≤ (M : ℝ) := by
      have hu1 := Nat.div_mul_le_self (u * L) M
      have hu2 := Nat.lt_div_mul_add (a := u * L) hMpos
      have hv1 := Nat.div_mul_le_self (v * L) M
      have hv2 := Nat.lt_div_mul_add (a := v * L) hMpos
      rw [hq_eq] at hu1 hu2
      let q : ℕ := (v * L) / M
      have h1r : (q : ℝ) * (M : ℝ) ≤ (u : ℝ) * (L : ℝ) := by exact_mod_cast hu1
      have h2r : (u : ℝ) * (L : ℝ) ≤ (q : ℝ) * (M : ℝ) + (M : ℝ) := by exact_mod_cast hu2.le
      have h3r : (q : ℝ) * (M : ℝ) ≤ (v : ℝ) * (L : ℝ) := by exact_mod_cast hv1
      have h4r : (v : ℝ) * (L : ℝ) ≤ (q : ℝ) * (M : ℝ) + (M : ℝ) := by exact_mod_cast hv2.le
      have habs : |(u : ℝ) * (L : ℝ) - (v : ℝ) * (L : ℝ)| ≤ (M : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [← sub_mul, abs_mul, abs_of_pos hLpos_r] at habs
    have hch_eq : ∀ a : ZMod M, PolynomialTransfer.ch r a =
        Complex.exp (((-(2 * Real.pi * ((r * a).val : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      intro a
      unfold PolynomialTransfer.ch
      have hcoe : (((-((r * a).val : ℤ)) : ℤ) : ZMod M) = -(r * a) := by
        push_cast; simp [ZMod.natCast_zmod_val]
      rw [← hcoe, ZMod.stdAddChar_coe]
      push_cast; congr 1; ring
    have hsub_ch : PolynomialTransfer.ch r (y - y0) - 1 =
        (PolynomialTransfer.ch r y - PolynomialTransfer.ch r y0) * conj (PolynomialTransfer.ch r y0) := by
      have h1 : PolynomialTransfer.ch r (y - y0) = PolynomialTransfer.ch r y * conj (PolynomialTransfer.ch r y0) := by
        rw [← PolynomialTransfer.cflip, ← ch_add_right, sub_eq_add_neg]
      have h2 : PolynomialTransfer.ch r y0 * conj (PolynomialTransfer.ch r y0) = 1 := by
        rw [Complex.mul_conj', PolynomialTransfer.cn]; simp
      rw [h1, sub_mul, h2]
    rw [hsub_ch, norm_mul, RCLike.norm_conj, PolynomialTransfer.cn, mul_one, hch_eq y, hch_eq y0]
    let θ1 : ℝ := -(2 * Real.pi * (u : ℝ) / (M : ℝ))
    let θ2 : ℝ := -(2 * Real.pi * (v : ℝ) / (M : ℝ))
    have hfac : Complex.exp ((θ1 : ℂ) * Complex.I) - Complex.exp ((θ2 : ℂ) * Complex.I) =
        (Complex.exp (((θ1 - θ2 : ℝ) : ℂ) * Complex.I) - 1) * Complex.exp ((θ2 : ℂ) * Complex.I) := by
      rw [sub_mul, ← Complex.exp_add, one_mul]
      push_cast; congr 2; ring
    rw [show ((-(2 * Real.pi * ((r * y).val : ℝ) / (M : ℝ)) : ℝ) : ℂ) = (θ1 : ℂ) from rfl,
      show ((-(2 * Real.pi * ((r * y0).val : ℝ) / (M : ℝ)) : ℝ) : ℂ) = (θ2 : ℂ) from rfl,
      hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (norm_exp_I_sub_one (θ1 - θ2)).trans ?_
    have hMpos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hθ_eq : |θ1 - θ2| = 2 * Real.pi * |(u : ℝ) - (v : ℝ)| / (M : ℝ) := by
      dsimp [θ1, θ2]
      rw [show -(2 * Real.pi * (u : ℝ) / (M : ℝ)) - -(2 * Real.pi * (v : ℝ) / (M : ℝ)) =
          -(2 * Real.pi * ((u : ℝ) - (v : ℝ)) / (M : ℝ)) by ring,
        abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hMpos_r]
    rw [hθ_eq]
    have hfrac : |(u : ℝ) - (v : ℝ)| / (M : ℝ) ≤ 1 / (L : ℝ) := by
      rw [div_le_div_iff₀ hMpos_r hLpos_r]; linarith
    have : 2 * Real.pi * |(u : ℝ) - (v : ℝ)| / (M : ℝ) ≤ 2 * Real.pi / (L : ℝ) := by
      rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (by ring)
    exact this.trans h2pi
  have hcard_le : F.card ≤ B.card := by
    have hinj : Function.Injective (fun y : ZMod M => y - y0) := fun a b h => sub_left_injective h
    rw [← Finset.card_image_of_injective F hinj]
    exact card_le_card hSsub
  refine ⟨by have := Finset.card_pos.mpr ⟨y0, hy0⟩; omega, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h1 : (M : ℝ) ≤ (L : ℝ) ^ Λ.card * (F.card : ℝ) := by exact_mod_cast hM_le
  have h2 : (F.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard_le
  nlinarith [pow_nonneg hLpos_r.le Λ.card]

private lemma holder_three_29 {ι : Type*} (s : Finset ι) (a b c : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    ∑ i ∈ s, a i ^ (9 / 10 : ℝ) * b i * c i ≤
      (∑ i ∈ s, a i ^ (29 / 10 : ℝ)) ^ (9 / 29 : ℝ) *
      (∑ i ∈ s, b i ^ (29 / 10 : ℝ)) ^ (10 / 29 : ℝ) *
      (∑ i ∈ s, c i ^ (29 / 10 : ℝ)) ^ (10 / 29 : ℝ) := by
  have hc1 : Real.HolderConjugate (29 / 9 : ℝ) (29 / 20 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 := Real.inner_le_Lp_mul_Lq s (fun i => a i ^ (9 / 10 : ℝ)) (fun i => b i * c i) hc1
  simp_rw [← mul_assoc] at h1
  have hA : ∑ i ∈ s, |a i ^ (9 / 10 : ℝ)| ^ (29 / 9 : ℝ) = ∑ i ∈ s, a i ^ (29 / 10 : ℝ) := by
    refine sum_congr rfl fun i _ => ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (ha i) _), ← Real.rpow_mul (ha i)]
    norm_num
  have hBC_sum : ∑ i ∈ s, |b i * c i| ^ (29 / 20 : ℝ) ≤
      (∑ i ∈ s, b i ^ (29 / 10 : ℝ)) ^ (1 / 2 : ℝ) * (∑ i ∈ s, c i ^ (29 / 10 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hc2 : Real.HolderConjugate (2 : ℝ) (2 : ℝ) :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2 := Real.inner_le_Lp_mul_Lq s (fun i => b i ^ (29 / 20 : ℝ)) (fun i => c i ^ (29 / 20 : ℝ)) hc2
    have hl : ∑ i ∈ s, |b i * c i| ^ (29 / 20 : ℝ) =
        ∑ i ∈ s, b i ^ (29 / 20 : ℝ) * c i ^ (29 / 20 : ℝ) :=
      sum_congr rfl fun i _ => by rw [abs_of_nonneg (mul_nonneg (hb i) (hc i)), Real.mul_rpow (hb i) (hc i)]
    have hrB : ∑ i ∈ s, |b i ^ (29 / 20 : ℝ)| ^ (2 : ℝ) = ∑ i ∈ s, b i ^ (29 / 10 : ℝ) :=
      sum_congr rfl fun i _ => by rw [abs_of_nonneg (Real.rpow_nonneg (hb i) _), ← Real.rpow_mul (hb i)]; norm_num
    have hrC : ∑ i ∈ s, |c i ^ (29 / 20 : ℝ)| ^ (2 : ℝ) = ∑ i ∈ s, c i ^ (29 / 10 : ℝ) :=
      sum_congr rfl fun i _ => by rw [abs_of_nonneg (Real.rpow_nonneg (hc i) _), ← Real.rpow_mul (hc i)]; norm_num
    rw [hl, ← hrB, ← hrC]
    simpa [one_div] using h2
  have hBC : (∑ i ∈ s, |b i * c i| ^ (29 / 20 : ℝ)) ^ (20 / 29 : ℝ) ≤
      (∑ i ∈ s, b i ^ (29 / 10 : ℝ)) ^ (10 / 29 : ℝ) *
      (∑ i ∈ s, c i ^ (29 / 10 : ℝ)) ^ (10 / 29 : ℝ) := by
    calc
      (∑ i ∈ s, |b i * c i| ^ (29 / 20 : ℝ)) ^ (20 / 29 : ℝ)
          ≤ ((∑ i ∈ s, b i ^ (29 / 10 : ℝ)) ^ (1 / 2 : ℝ) *
              (∑ i ∈ s, c i ^ (29 / 10 : ℝ)) ^ (1 / 2 : ℝ)) ^ (20 / 29 : ℝ) :=
        Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) hBC_sum (by norm_num)
      _ = ((∑ i ∈ s, b i ^ (29 / 10 : ℝ)) ^ (1 / 2 : ℝ)) ^ (20 / 29 : ℝ) *
          ((∑ i ∈ s, c i ^ (29 / 10 : ℝ)) ^ (1 / 2 : ℝ)) ^ (20 / 29 : ℝ) :=
        Real.mul_rpow (Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hb i) _) _)
          (Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hc i) _) _)
      _ = (∑ i ∈ s, b i ^ (29 / 10 : ℝ)) ^ (10 / 29 : ℝ) *
          (∑ i ∈ s, c i ^ (29 / 10 : ℝ)) ^ (10 / 29 : ℝ) := by
        rw [← Real.rpow_mul (sum_nonneg fun i _ => Real.rpow_nonneg (hb i) _),
          ← Real.rpow_mul (sum_nonneg fun i _ => Real.rpow_nonneg (hc i) _)]
        norm_num
  rw [hA, show (1 : ℝ) / (29 / 9 : ℝ) = 9 / 29 by norm_num,
    show (1 : ℝ) / (29 / 20 : ℝ) = 20 / 29 by norm_num] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left hBC (Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _) _))

set_option maxHeartbeats 800000 in
/-- Bohr-autocorrelation ternary transference principle in `ZMod M` at exponent `29 / 10 < 3`. -/
lemma ternary_transference {M₀ δ₁ η₁ : ℝ} (hM₀ : 1 ≤ M₀)
    (hδ₁ : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (hη₁ : 0 < η₁) :
    ∃ ε_dec : ℝ, 0 < ε_dec ∧
      ∀ (M : ℕ) [NeZero M] (f₁ f₂ f₃ u₁ u₂ u₃ : ZMod M → ℝ),
        (∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ u₁ x) →
        (∀ x, 0 ≤ f₂ x ∧ f₂ x ≤ u₂ x) →
        (∀ x, 0 ≤ f₃ x ∧ f₃ x ≤ u₃ x) →
        PolynomialTransfer.E f₁ ≤ 2 →
        PolynomialTransfer.E f₂ ≤ 2 →
        PolynomialTransfer.E f₃ ≤ 2 →
        1 + δ₁ ≤ PolynomialTransfer.E f₁ + PolynomialTransfer.E f₂ →
        η₁ ≤ PolynomialTransfer.E f₃ →
        ∑ r : ZMod M, ‖PolynomialTransfer.F f₁ r‖ ^ (29 / 10 : ℝ) ≤ M₀ ^ (29 / 10 : ℝ) →
        ∑ r : ZMod M, ‖PolynomialTransfer.F f₂ r‖ ^ (29 / 10 : ℝ) ≤ M₀ ^ (29 / 10 : ℝ) →
        ∑ r : ZMod M, ‖PolynomialTransfer.F f₃ r‖ ^ (29 / 10 : ℝ) ≤ M₀ ^ (29 / 10 : ℝ) →
        (∀ r : ZMod M, ‖PolynomialTransfer.F (fun x => u₁ x - 1) r‖ ≤ ε_dec) →
        (∀ r : ZMod M, ‖PolynomialTransfer.F (fun x => u₂ x - 1) r‖ ≤ ε_dec) →
        (∀ r : ZMod M, ‖PolynomialTransfer.F (fun x => u₃ x - 1) r‖ ≤ ε_dec) →
        ∃ x y z : ZMod M, x + y + z = 0 ∧ 0 < f₁ x ∧ 0 < f₂ y ∧ 0 < f₃ z := by
  classical
  let τ : ℝ := min (δ₁ / 4) (1 / 2)
  have hτ_pos : 0 < τ := lt_min (by linarith) (by norm_num)
  have hτ_δ : τ ≤ δ₁ / 4 := min_le_left _ _
  have hτ_half : τ ≤ 1 / 2 := min_le_right _ _
  let ν : ℝ := min 1 ((δ₁ * η₁ / (24 * M₀ ^ 3)) ^ 10)
  have hν_pos : 0 < ν := lt_min one_pos (by positivity)
  have hν_rt : ν ^ (1 / 10 : ℝ) ≤ δ₁ * η₁ / (24 * M₀ ^ 3) := by
    calc
      ν ^ (1 / 10 : ℝ) ≤ ((δ₁ * η₁ / (24 * M₀ ^ 3)) ^ 10) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow hν_pos.le (min_le_right _ _) (by norm_num)
      _ = δ₁ * η₁ / (24 * M₀ ^ 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
  let ρ : ℝ := ν / 4
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let KΛ : ℕ := ⌈3 * (M₀ / ν) ^ (29 / 10 : ℝ)⌉₊
  let L : ℕ := ⌈2 * Real.pi / ρ⌉₊ + 1
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.succ_pos _
  let ε_dec : ℝ := τ / ((L : ℝ) ^ KΛ)
  refine ⟨ε_dec, by positivity, ?_⟩
  intro M inst f₁ f₂ f₃ u₁ u₂ u₃ hf₁ hf₂ hf₃ hE1_le hE2_le hE3_le hE12 hE3
    hr1 hr2 hr3 hu1 hu2 hu3
  let Λ : Finset (ZMod M) := Finset.univ.filter fun r =>
    ν ≤ ‖PolynomialTransfer.F f₁ r‖ ∨ ν ≤ ‖PolynomialTransfer.F f₂ r‖ ∨ ν ≤ ‖PolynomialTransfer.F f₃ r‖
  have hΛ_card : Λ.card ≤ KΛ := by
    have hνp : 0 < ν ^ (29 / 10 : ℝ) := Real.rpow_pos_of_pos hν_pos _
    have hmark : (Λ.card : ℝ) * ν ^ (29 / 10 : ℝ) ≤ 3 * M₀ ^ (29 / 10 : ℝ) := by
      have hsum_ge : (Λ.card : ℝ) * ν ^ (29 / 10 : ℝ) ≤
          ∑ r ∈ Λ, (‖PolynomialTransfer.F f₁ r‖ ^ (29 / 10 : ℝ) +
            ‖PolynomialTransfer.F f₂ r‖ ^ (29 / 10 : ℝ) +
            ‖PolynomialTransfer.F f₃ r‖ ^ (29 / 10 : ℝ)) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun r hr => ?_
        have hnn1 : 0 ≤ ‖PolynomialTransfer.F f₁ r‖ ^ (29 / 10 : ℝ) := by positivity
        have hnn2 : 0 ≤ ‖PolynomialTransfer.F f₂ r‖ ^ (29 / 10 : ℝ) := by positivity
        have hnn3 : 0 ≤ ‖PolynomialTransfer.F f₃ r‖ ^ (29 / 10 : ℝ) := by positivity
        rcases (mem_filter.mp hr).2 with h | h | h
        · linarith [Real.rpow_le_rpow hν_pos.le h (by norm_num : (0 : ℝ) ≤ 29 / 10)]
        · linarith [Real.rpow_le_rpow hν_pos.le h (by norm_num : (0 : ℝ) ≤ 29 / 10)]
        · linarith [Real.rpow_le_rpow hν_pos.le h (by norm_num : (0 : ℝ) ≤ 29 / 10)]
      have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ Λ)
        (f := fun r : ZMod M => ‖PolynomialTransfer.F f₁ r‖ ^ (29 / 10 : ℝ) +
          ‖PolynomialTransfer.F f₂ r‖ ^ (29 / 10 : ℝ) +
          ‖PolynomialTransfer.F f₃ r‖ ^ (29 / 10 : ℝ)) (fun _ _ _ => by positivity)
      simp only [sum_add_distrib] at hsub hsum_ge
      linarith only [hsum_ge, hsub, hr1, hr2, hr3]
    have hdiv : (Λ.card : ℝ) ≤ 3 * (M₀ / ν) ^ (29 / 10 : ℝ) := by
      rw [Real.div_rpow (by linarith only [hM₀]) hν_pos.le, ← mul_div_assoc, le_div_iff₀ hνp]
      exact hmark
    exact_mod_cast hdiv.trans (Nat.le_ceil _)
  obtain ⟨hB1, hBcard⟩ := bohr_set_card_lower Λ hρ_pos
  let B : Finset (ZMod M) := Finset.univ.filter (fun y => ∀ r ∈ Λ, ‖PolynomialTransfer.ch r y - 1‖ ≤ ρ)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  let μB : ZMod M → ℝ := fun y => if y ∈ B then (M : ℝ) / (B.card : ℝ) else 0
  have hμ0 : ∀ y, 0 ≤ μB y := fun y => by dsimp [μB]; split_ifs <;> positivity
  have hEμ : PolynomialTransfer.E μB = 1 := by
    unfold PolynomialTransfer.E
    dsimp [μB]
    rw [← sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, sum_const, nsmul_eq_mul]
    field_simp [hBpos.ne', hMpos.ne']
  let β : ZMod M → ℝ := conv μB (refl μB)
  have hβ0 : ∀ y, 0 ≤ β y := conv_nonneg hμ0 (fun y => hμ0 (-y))
  have hEβ : PolynomialTransfer.E β = 1 := by
    rw [E_conv, hEμ, one_mul]
    unfold PolynomialTransfer.E refl
    rw [show (∑ x : ZMod M, μB (-x)) = ∑ x : ZMod M, μB ((Equiv.neg (ZMod M)) x) from rfl,
      Equiv.sum_comp (Equiv.neg (ZMod M)) μB]
    exact hEμ
  have hFβ_eq : ∀ r : ZMod M, PolynomialTransfer.F β r = ((‖PolynomialTransfer.F μB r‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [F_conv, F_refl, Complex.mul_conj', Complex.ofReal_pow]
  have hFβ_01 : ∀ r : ZMod M, 0 ≤ ‖PolynomialTransfer.F μB r‖ ^ 2 ∧ ‖PolynomialTransfer.F μB r‖ ^ 2 ≤ 1 := by
    intro r
    have hb := (PolynomialTransfer.boundF μB hμ0 r).trans_eq hEμ
    exact ⟨sq_nonneg _, by nlinarith [norm_nonneg (PolynomialTransfer.F μB r)]⟩
  have hFβ_L1 : ∑ r : ZMod M, ‖PolynomialTransfer.F β r‖ ≤ (L : ℝ) ^ KΛ := by
    have heq : ∑ r : ZMod M, ‖PolynomialTransfer.F β r‖ = ∑ r : ZMod M, ‖PolynomialTransfer.F μB r‖ ^ 2 :=
      sum_congr rfl fun r _ => by rw [hFβ_eq r, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq, PolynomialTransfer.parseF]
    have hsq : PolynomialTransfer.E (fun x => (μB x) ^ 2) = (M : ℝ) / (B.card : ℝ) := by
      unfold PolynomialTransfer.E
      have hpt : ∑ x : ZMod M, (μB x) ^ 2 = ∑ x ∈ B, ((M : ℝ) / (B.card : ℝ)) ^ 2 := by
        rw [← sum_subset (subset_univ B) (fun x _ hx => by dsimp [μB]; simp [hx])]
        exact sum_congr rfl fun x hx => by dsimp [μB]; simp [hx]
      rw [hpt, sum_const, nsmul_eq_mul]
      field_simp [hBpos.ne', hMpos.ne']
    rw [hsq]
    have hdiv : (M : ℝ) / (B.card : ℝ) ≤ (L : ℝ) ^ Λ.card := by
      rw [div_le_iff₀ hBpos]
      rw [div_le_iff₀ (by positivity)] at hBcard
      linarith
    exact hdiv.trans (pow_le_pow_right₀ hL1 hΛ_card)
  have hFβ_close : ∀ r ∈ Λ, 1 - ‖PolynomialTransfer.F μB r‖ ^ 2 ≤ 2 * ρ := by
    intro r hr
    have hdiff : PolynomialTransfer.F μB r - 1 =
        PolynomialTransfer.C (fun y => (μB y : ℂ) * (PolynomialTransfer.ch r y - 1)) := by
      have h1 : (1 : ℂ) = PolynomialTransfer.C (fun y => (μB y : ℂ)) := by
        rw [PolynomialTransfer.Cof, hEμ, Complex.ofReal_one]
      conv_lhs => rw [h1]
      unfold PolynomialTransfer.F
      rw [← PolynomialTransfer.Csub]
      congr 1; funext y; ring
    have hnd : ‖PolynomialTransfer.F μB r - 1‖ ≤ ρ := by
      rw [hdiff]
      unfold PolynomialTransfer.C
      rw [norm_div, Complex.norm_natCast]
      have hsum : ‖∑ y : ZMod M, (μB y : ℂ) * (PolynomialTransfer.ch r y - 1)‖ ≤
          ∑ y : ZMod M, μB y * ρ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ0 y)]
        by_cases hy : y ∈ B
        · exact mul_le_mul_of_nonneg_left ((mem_filter.mp hy).2 r hr) (hμ0 y)
        · dsimp [μB]; rw [if_neg hy, zero_mul, zero_mul]
      refine (div_le_div_of_nonneg_right hsum hMpos.le).trans ?_
      rw [← sum_mul, mul_div_right_comm]
      change PolynomialTransfer.E μB * ρ ≤ ρ
      rw [hEμ, one_mul]
    have h1sub : 1 - ‖PolynomialTransfer.F μB r‖ ≤ ρ := by
      have := norm_sub_norm_le (1 : ℂ) (PolynomialTransfer.F μB r)
      rw [norm_one, norm_sub_rev] at this
      linarith
    have hle1 := (PolynomialTransfer.boundF μB hμ0 r).trans_eq hEμ
    nlinarith [norm_nonneg (PolynomialTransfer.F μB r)]
  let g₁ := conv f₁ β
  let g₂ := conv f₂ β
  let g₃ := conv f₃ β
  have hdiff_one : ∀ (d a b : ZMod M → ℂ),
      (∀ r, ‖d r‖ ≤ ν) →
      ∑ r : ZMod M, ‖d r‖ ^ (29 / 10 : ℝ) ≤ M₀ ^ (29 / 10 : ℝ) →
      ∑ r : ZMod M, ‖a r‖ ^ (29 / 10 : ℝ) ≤ M₀ ^ (29 / 10 : ℝ) →
      ∑ r : ZMod M, ‖b r‖ ^ (29 / 10 : ℝ) ≤ M₀ ^ (29 / 10 : ℝ) →
      ∑ r : ZMod M, ‖d r‖ * ‖a r‖ * ‖b r‖ ≤ δ₁ * η₁ / 24 := by
    intro d a b hdν hd ha hb
    have hpt : ∀ r : ZMod M, ‖d r‖ * ‖a r‖ * ‖b r‖ ≤ ν ^ (1 / 10 : ℝ) * (‖d r‖ ^ (9 / 10 : ℝ) * ‖a r‖ * ‖b r‖) := by
      intro r
      have h1 : ‖d r‖ ≤ ν ^ (1 / 10 : ℝ) * ‖d r‖ ^ (9 / 10 : ℝ) := by
        by_cases hz : ‖d r‖ = 0
        · rw [hz, Real.zero_rpow (by norm_num), mul_zero]
        · have hp : 0 < ‖d r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
          have hsp : ‖d r‖ = ‖d r‖ ^ (1 / 10 : ℝ) * ‖d r‖ ^ (9 / 10 : ℝ) := by
            rw [← Real.rpow_add hp]; norm_num
          conv_lhs => rw [hsp]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le (hdν r) (by norm_num)) (by positivity)
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg (a r))) (norm_nonneg (b r))
      linarith
    have hhol := holder_three_29 Finset.univ (fun r => ‖d r‖) (fun r => ‖a r‖) (fun r => ‖b r‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hpow_le : ∀ (s : ℝ) (e : ℝ), 0 ≤ s → s ≤ M₀ ^ (29 / 10 : ℝ) → 0 ≤ e →
        s ^ e ≤ M₀ ^ ((29 / 10 : ℝ) * e) := by
      intro s e hs hle he
      exact (Real.rpow_le_rpow hs hle he).trans_eq (by rw [← Real.rpow_mul (by linarith)])
    have hprod_M : (∑ r : ZMod M, ‖d r‖ ^ (29 / 10 : ℝ)) ^ (9 / 29 : ℝ) *
        (∑ r : ZMod M, ‖a r‖ ^ (29 / 10 : ℝ)) ^ (10 / 29 : ℝ) *
        (∑ r : ZMod M, ‖b r‖ ^ (29 / 10 : ℝ)) ^ (10 / 29 : ℝ) ≤ M₀ ^ 3 := by
      calc
        _ ≤ M₀ ^ ((29 / 10 : ℝ) * (9 / 29 : ℝ)) * M₀ ^ ((29 / 10 : ℝ) * (10 / 29 : ℝ)) *
            M₀ ^ ((29 / 10 : ℝ) * (10 / 29 : ℝ)) :=
          mul_le_mul (mul_le_mul (hpow_le _ _ (sum_nonneg fun _ _ => by positivity) hd (by norm_num))
            (hpow_le _ _ (sum_nonneg fun _ _ => by positivity) ha (by norm_num)) (by positivity) (by positivity))
            (hpow_le _ _ (sum_nonneg fun _ _ => by positivity) hb (by norm_num)) (by positivity) (by positivity)
        _ = M₀ ^ (29 / 10 : ℝ) := by
          rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; norm_num
        _ ≤ M₀ ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM₀ (by norm_num)
        _ = M₀ ^ 3 := by norm_num
    calc
      ∑ r : ZMod M, ‖d r‖ * ‖a r‖ * ‖b r‖
          ≤ ∑ r : ZMod M, ν ^ (1 / 10 : ℝ) * (‖d r‖ ^ (9 / 10 : ℝ) * ‖a r‖ * ‖b r‖) := sum_le_sum fun r _ => hpt r
      _ = ν ^ (1 / 10 : ℝ) * ∑ r : ZMod M, ‖d r‖ ^ (9 / 10 : ℝ) * ‖a r‖ * ‖b r‖ := (mul_sum _ _ _).symm
      _ ≤ (δ₁ * η₁ / (24 * M₀ ^ 3)) * M₀ ^ 3 :=
        mul_le_mul hν_rt (hhol.trans hprod_M) (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = δ₁ * η₁ / 24 := by field_simp [show M₀ ≠ 0 by linarith]
  -- Re-prove the ν bound cleanly for f₁, f₂, f₃ using mem_filter of Λ
  have hν_f : ∀ (f : ZMod M → ℝ), (∀ x, 0 ≤ f x) → PolynomialTransfer.E f ≤ 2 →
      (∀ r, ν ≤ ‖PolynomialTransfer.F f r‖ → r ∈ Λ) →
      ∀ r, ‖PolynomialTransfer.F f r - PolynomialTransfer.F (conv f β) r‖ ≤ ν := by
    intro f hf0 hEf hmemΛ r
    rw [F_conv, hFβ_eq r,
      show PolynomialTransfer.F f r - PolynomialTransfer.F f r * ((‖PolynomialTransfer.F μB r‖ ^ 2 : ℝ) : ℂ) =
        PolynomialTransfer.F f r * (((1 - ‖PolynomialTransfer.F μB r‖ ^ 2 : ℝ) : ℂ)) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hFβ_01 r).2])]
    by_cases hrf : ν ≤ ‖PolynomialTransfer.F f r‖
    · have h2 := (PolynomialTransfer.boundF f hf0 r).trans hEf
      have hc := hFβ_close r (hmemΛ r hrf)
      dsimp [ρ] at hc
      nlinarith [norm_nonneg (PolynomialTransfer.F f r), (hFβ_01 r).2]
    · push Not at hrf
      nlinarith [norm_nonneg (PolynomialTransfer.F f r), (hFβ_01 r).1, (hFβ_01 r).2]
  have hbound_conv : ∀ (f u : ZMod M → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ u x) →
      (∀ r : ZMod M, ‖PolynomialTransfer.F (fun x => u x - 1) r‖ ≤ ε_dec) →
      (∀ x, 0 ≤ conv f β x ∧ conv f β x ≤ 1 + τ) ∧
      PolynomialTransfer.E (conv f β) = PolynomialTransfer.E f ∧
      (∀ r, ‖PolynomialTransfer.F (conv f β) r‖ ≤ ‖PolynomialTransfer.F f r‖) ∧
      (∀ r, ‖PolynomialTransfer.F f r - PolynomialTransfer.F (conv f β) r‖ ≤ ‖PolynomialTransfer.F f r‖) := by
    intro f u hfu hudec
    refine ⟨fun x => ⟨conv_nonneg (fun y => (hfu y).1) hβ0 x, ?_⟩, ?_, ?_, ?_⟩
    · have h1 := conv_mono_left (fun y => (hfu y).2) hβ0 x
      have h2 : conv u β x = 1 + conv (fun y => u y - 1) β x := by
        have := conv_sub_left u (fun _ => 1) β x
        rw [conv_const_left, hEβ, mul_one] at this; linarith
      have h3 : conv (fun y => u y - 1) β x ≤ τ :=
        (le_abs_self _).trans ((abs_conv_le_fourier _ _ x).trans <|
          (sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hudec r) (norm_nonneg _)).trans <| by
            rw [← mul_sum]; exact (mul_le_mul_of_nonneg_left hFβ_L1 (by positivity)).trans_eq (div_mul_cancel₀ τ (by positivity)))
      linarith
    · rw [E_conv, hEβ, mul_one]
    · intro r
      rw [F_conv, hFβ_eq r, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hFβ_01 r).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hFβ_01 r).2
    · intro r
      rw [F_conv, hFβ_eq r,
        show PolynomialTransfer.F f r - PolynomialTransfer.F f r * ((‖PolynomialTransfer.F μB r‖ ^ 2 : ℝ) : ℂ) =
          PolynomialTransfer.F f r * (((1 - ‖PolynomialTransfer.F μB r‖ ^ 2 : ℝ) : ℂ)) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hFβ_01 r).2])]
      exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [(hFβ_01 r).1])
  obtain ⟨hg1_01, hg1_E, hg1_F, hg1_dF⟩ := hbound_conv f₁ u₁ hf₁ hu1
  obtain ⟨hg2_01, hg2_E, hg2_F, hg2_dF⟩ := hbound_conv f₂ u₂ hf₂ hu2
  obtain ⟨hg3_01, hg3_E, hg3_F, hg3_dF⟩ := hbound_conv f₃ u₃ hf₃ hu3
  have htri_g : δ₁ * η₁ / 4 ≤ trilinear g₁ g₂ g₃ := by
    have h1τ : 1 ≤ 1 + τ := by linarith
    have h1τ_pos : 0 < 1 + τ := by linarith
    have hE12' : 1 + δ₁ / 2 ≤ PolynomialTransfer.E g₁ / (1 + τ) + PolynomialTransfer.E g₂ / (1 + τ) := by
      rw [hg1_E, hg2_E, ← add_div, le_div_iff₀ h1τ_pos]
      nlinarith only [hE12, hτ_δ, hδ₁, hδ₁_le]
    have hE3' : η₁ / 2 ≤ PolynomialTransfer.E g₃ / (1 + τ) := by
      rw [hg3_E, le_div_iff₀ h1τ_pos]
      nlinarith only [hE3, hτ_half, hη₁]
    have hconv_lo : ∀ x : ZMod M, (δ₁ / 2) * (1 + τ) ^ 2 ≤ conv g₁ g₂ x := by
      intro x
      have hpt : ∀ y : ZMod M, (1 + τ) * g₁ y + (1 + τ) * g₂ (x - y) - (1 + τ) ^ 2 ≤ g₁ y * g₂ (x - y) := by
        intro y; nlinarith only [(hg1_01 y).2, (hg2_01 (x - y)).2]
      have hm := PolynomialTransfer.Emono hpt
      rw [PolynomialTransfer.Esub, PolynomialTransfer.Eadd, PolynomialTransfer.Emul,
        PolynomialTransfer.Emul, PolynomialTransfer.Econst] at hm
      have hsh : PolynomialTransfer.E (fun y => g₂ (x - y)) = PolynomialTransfer.E g₂ := by
        unfold PolynomialTransfer.E; congr 1; exact Equiv.sum_comp (Equiv.subLeft x) g₂
      rw [hsh] at hm
      have h12s : (1 + δ₁ / 2) * (1 + τ) ≤ PolynomialTransfer.E g₁ + PolynomialTransfer.E g₂ := by
        rw [← add_div, le_div_iff₀ h1τ_pos] at hE12'; exact hE12'
      unfold conv; nlinarith only [hm, h12s, h1τ_pos]
    have htr := PolynomialTransfer.Emono fun x : ZMod M =>
      mul_le_mul_of_nonneg_right (hconv_lo x) (hg3_01 (-x)).1
    rw [PolynomialTransfer.Emul] at htr
    have hsh3 : PolynomialTransfer.E (fun x => g₃ (-x)) = PolynomialTransfer.E g₃ := by
      unfold PolynomialTransfer.E; congr 1; exact Equiv.sum_comp (Equiv.neg (ZMod M)) g₃
    rw [hsh3] at htr
    have h3 : (η₁ / 2) * (1 + τ) ≤ PolynomialTransfer.E g₃ := (le_div_iff₀ h1τ_pos).mp hE3'
    have hpow1 : 1 ≤ (1 + τ) ^ 3 := one_le_pow₀ h1τ
    have hprod : (δ₁ / 2) * (1 + τ) ^ 2 * ((η₁ / 2) * (1 + τ)) ≤
        (δ₁ / 2) * (1 + τ) ^ 2 * PolynomialTransfer.E g₃ :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have hlow : δ₁ * η₁ / 4 ≤ (δ₁ / 2) * (1 + τ) ^ 2 * ((η₁ / 2) * (1 + τ)) := by
      have heq : (δ₁ / 2) * (1 + τ) ^ 2 * ((η₁ / 2) * (1 + τ)) = (δ₁ * η₁ / 4) * (1 + τ) ^ 3 := by ring
      rw [heq]; exact le_mul_of_one_le_right (by positivity) hpow1
    exact hlow.trans (hprod.trans htr)
  have htri_diff : |trilinear f₁ f₂ f₃ - trilinear g₁ g₂ g₃| ≤ δ₁ * η₁ / 8 := by
    have hC : ((trilinear f₁ f₂ f₃ - trilinear g₁ g₂ g₃ : ℝ) : ℂ) =
        ∑ r : ZMod M,
          ((PolynomialTransfer.F f₁ r - PolynomialTransfer.F g₁ r) * PolynomialTransfer.F f₂ r * PolynomialTransfer.F f₃ r +
           PolynomialTransfer.F g₁ r * (PolynomialTransfer.F f₂ r - PolynomialTransfer.F g₂ r) * PolynomialTransfer.F f₃ r +
           PolynomialTransfer.F g₁ r * PolynomialTransfer.F g₂ r * (PolynomialTransfer.F f₃ r - PolynomialTransfer.F g₃ r)) := by
      rw [Complex.ofReal_sub, trilinear_fourier, trilinear_fourier, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => by ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hC, sum_add_distrib, sum_add_distrib]
    have hlp_le : ∀ (a b : ZMod M → ℂ), (∀ r, ‖a r‖ ≤ ‖b r‖) →
        ∑ r : ZMod M, ‖b r‖ ^ (29 / 10 : ℝ) ≤ M₀ ^ (29 / 10 : ℝ) →
        ∑ r : ZMod M, ‖a r‖ ^ (29 / 10 : ℝ) ≤ M₀ ^ (29 / 10 : ℝ) := fun a b hab hb =>
      (sum_le_sum fun r _ => Real.rpow_le_rpow (norm_nonneg _) (hab r) (by norm_num)).trans hb
    have ht1 : ‖∑ r : ZMod M, (PolynomialTransfer.F f₁ r - PolynomialTransfer.F g₁ r) *
        PolynomialTransfer.F f₂ r * PolynomialTransfer.F f₃ r‖ ≤ δ₁ * η₁ / 24 :=
      (norm_sum_le _ _).trans <| (sum_le_sum fun r _ => by rw [norm_mul, norm_mul]).trans <|
        hdiff_one _ _ _ (hν_f f₁ (fun x => (hf₁ x).1) hE1_le fun r h => mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          (hlp_le _ _ hg1_dF hr1) hr2 hr3
    have ht2 : ‖∑ r : ZMod M, PolynomialTransfer.F g₁ r *
        (PolynomialTransfer.F f₂ r - PolynomialTransfer.F g₂ r) * PolynomialTransfer.F f₃ r‖ ≤ δ₁ * η₁ / 24 :=
      (norm_sum_le _ _).trans <| (sum_le_sum fun r _ => by rw [norm_mul, norm_mul]; exact le_of_eq (by ring)).trans <|
        hdiff_one _ _ _ (hν_f f₂ (fun x => (hf₂ x).1) hE2_le fun r h => mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl h)⟩)
          (hlp_le _ _ hg2_dF hr2) (hlp_le _ _ hg1_F hr1) hr3
    have ht3 : ‖∑ r : ZMod M, PolynomialTransfer.F g₁ r *
        PolynomialTransfer.F g₂ r * (PolynomialTransfer.F f₃ r - PolynomialTransfer.F g₃ r)‖ ≤ δ₁ * η₁ / 24 :=
      (norm_sum_le _ _).trans <| (sum_le_sum fun r _ => by rw [norm_mul, norm_mul]; exact le_of_eq (by ring)).trans <|
        hdiff_one _ _ _ (hν_f f₃ (fun x => (hf₃ x).1) hE3_le fun r h => mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr h)⟩)
          (hlp_le _ _ hg3_dF hr3) (hlp_le _ _ hg1_F hr1) (hlp_le _ _ hg2_F hr2)
    have htri1 := norm_add_le
      (∑ r : ZMod M, (PolynomialTransfer.F f₁ r - PolynomialTransfer.F g₁ r) * PolynomialTransfer.F f₂ r * PolynomialTransfer.F f₃ r +
       ∑ r : ZMod M, PolynomialTransfer.F g₁ r * (PolynomialTransfer.F f₂ r - PolynomialTransfer.F g₂ r) * PolynomialTransfer.F f₃ r)
      (∑ r : ZMod M, PolynomialTransfer.F g₁ r * PolynomialTransfer.F g₂ r * (PolynomialTransfer.F f₃ r - PolynomialTransfer.F g₃ r))
    have htri2 := norm_add_le
      (∑ r : ZMod M, (PolynomialTransfer.F f₁ r - PolynomialTransfer.F g₁ r) * PolynomialTransfer.F f₂ r * PolynomialTransfer.F f₃ r)
      (∑ r : ZMod M, PolynomialTransfer.F g₁ r * (PolynomialTransfer.F f₂ r - PolynomialTransfer.F g₂ r) * PolynomialTransfer.F f₃ r)
    linarith
  have hpos : 0 < trilinear f₁ f₂ f₃ := by nlinarith only [htri_g, (abs_le.mp htri_diff).1, hδ₁, hη₁]
  unfold trilinear PolynomialTransfer.E at hpos
  have hex_pos : ∀ (φ : ZMod M → ℝ), 0 < ∑ x : ZMod M, φ x → ∃ x : ZMod M, 0 < φ x := fun φ h => by
    by_contra hall; push Not at hall
    exact not_le_of_gt h ((Finset.sum_le_sum fun x _ => hall x).trans_eq Finset.sum_const_zero)
  have hsum_pos : 0 < ∑ x : ZMod M, conv f₁ f₂ x * f₃ (-x) := (div_pos_iff_of_pos_right hMpos).mp hpos
  obtain ⟨x0, hx0⟩ := hex_pos _ hsum_pos
  have hf3_pos : 0 < f₃ (-x0) := by
    by_contra hle; push Not at hle
    have : f₃ (-x0) = 0 := le_antisymm hle (hf₃ (-x0)).1
    rw [this, mul_zero] at hx0; exact lt_irrefl 0 hx0
  have hconv_pos : 0 < conv f₁ f₂ x0 := by
    by_contra hle; push Not at hle
    have : conv f₁ f₂ x0 = 0 := le_antisymm hle (conv_nonneg (fun y => (hf₁ y).1) (fun y => (hf₂ y).1) x0)
    rw [this, zero_mul] at hx0; exact lt_irrefl 0 hx0
  unfold conv PolynomialTransfer.E at hconv_pos
  obtain ⟨y0, hy0⟩ := hex_pos _ ((div_pos_iff_of_pos_right hMpos).mp hconv_pos)
  have hf1_pos : 0 < f₁ y0 := by
    by_contra hle; push Not at hle
    have : f₁ y0 = 0 := le_antisymm hle (hf₁ y0).1
    rw [this, zero_mul] at hy0; exact lt_irrefl 0 hy0
  have hf2_pos : 0 < f₂ (x0 - y0) := by
    by_contra hle; push Not at hle
    have : f₂ (x0 - y0) = 0 := le_antisymm hle (hf₂ (x0 - y0)).1
    rw [this, mul_zero] at hy0; exact lt_irrefl 0 hy0
  exact ⟨y0, x0 - y0, -x0, by ring, hf1_pos, hf2_pos, hf3_pos⟩


/-- Average is invariant under translation in `ZMod M`. -/
lemma E_translate {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (c : ZMod M) :
    PolynomialTransfer.E (fun z => f (z - c)) = PolynomialTransfer.E f := by
  unfold PolynomialTransfer.E
  congr 1
  exact Equiv.sum_comp (Equiv.subRight c) f

/-- Fourier transform magnitude is invariant under translation in `ZMod M`. -/
lemma norm_F_translate {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (c r : ZMod M) :
    ‖PolynomialTransfer.F (fun z => f (z - c)) r‖ = ‖PolynomialTransfer.F f r‖ := by
  unfold PolynomialTransfer.F PolynomialTransfer.C
  have hsum2 : ∑ z : ZMod M, (f (z - c) : ℂ) * PolynomialTransfer.ch r z =
      PolynomialTransfer.ch r c * ∑ y : ZMod M, (f y : ℂ) * PolynomialTransfer.ch r y := by
    rw [Finset.mul_sum]
    have h1 : ∑ z : ZMod M, (f (z - c) : ℂ) * PolynomialTransfer.ch r z =
        ∑ z : ZMod M, PolynomialTransfer.ch r c * ((f (z - c) : ℂ) * PolynomialTransfer.ch r (z - c)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hch : PolynomialTransfer.ch r z =
          PolynomialTransfer.ch r c * PolynomialTransfer.ch r (z - c) := by
        rw [← ch_add_right]; congr 1; ring
      rw [hch]; ring
    rw [h1]
    exact Equiv.sum_comp (Equiv.subRight c)
      (fun y : ZMod M => PolynomialTransfer.ch r c * ((f y : ℂ) * PolynomialTransfer.ch r y))
  rw [hsum2, mul_div_assoc, norm_mul, PolynomialTransfer.cn, one_mul]

/-- The `l^(29/10)` Fourier norm is invariant under translation in `ZMod M`. -/
lemma lp_F_translate {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (c : ZMod M) :
    ∑ r : ZMod M, ‖PolynomialTransfer.F (fun z => f (z - c)) r‖ ^ (29 / 10 : ℝ) =
      ∑ r : ZMod M, ‖PolynomialTransfer.F f r‖ ^ (29 / 10 : ℝ) :=
  Finset.sum_congr rfl fun r _ => by rw [norm_F_translate]

/-- Uniform Fourier decay relative to `1` is invariant under translation in `ZMod M`. -/
lemma norm_F_sub_one_translate {M : ℕ} [NeZero M] (u : ZMod M → ℝ) (c r : ZMod M) :
    ‖PolynomialTransfer.F (fun z => u (z - c) - 1) r‖ =
      ‖PolynomialTransfer.F (fun z => u z - 1) r‖ :=
  norm_F_translate (fun z => u z - 1) c r

/-- Prime modulus decomposition of any integer (odd when `p = 2`) into three units mod `p`. -/
private lemma exists_unit_triple_prime {p N : ℕ} (hp : p.Prime) (hodd : p = 2 → Odd N) :
    ∃ b₁ b₂ b₃ : ℕ, Nat.Coprime b₁ p ∧ Nat.Coprime b₂ p ∧ Nat.Coprime b₃ p ∧
      b₁ + b₂ + b₃ ≡ N [MOD p] := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases hodd rfl with ⟨k, rfl⟩
    refine ⟨1, 1, 1, by decide, by decide, by decide, ?_⟩
    rw [Nat.ModEq]; omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    set r := Nat.mod N p
    have hr_lt : r < p := Nat.mod_lt N hp.pos
    have hrmod : r ≡ N [MOD p] := Nat.mod_modEq N p
    have cop_of_lt : ∀ x : ℕ, 1 ≤ x → x < p → Nat.Coprime x p := fun x hx1 hxp =>
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx1 hxp)).symm
    by_cases hp3eq : p = 3
    · subst hp3eq
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact ⟨1, 1, 1, by decide, by decide, by decide,
          (show 1 + 1 + 1 ≡ r [MOD 3] by rw [Nat.ModEq, h0]).trans hrmod⟩
      · exact ⟨1, 1, 2, by decide, by decide, by decide,
          (show 1 + 1 + 2 ≡ r [MOD 3] by rw [Nat.ModEq, h1]).trans hrmod⟩
      · exact ⟨1, 2, 2, by decide, by decide, by decide,
          (show 1 + 2 + 2 ≡ r [MOD 3] by rw [Nat.ModEq, h2]).trans hrmod⟩
    · have hp4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp (by decide)
      have hp5 : 5 ≤ p := by omega
      by_cases h0 : r = 0
      · refine ⟨1, 1, p - 2, cop_of_lt 1 (by omega) (by omega), cop_of_lt 1 (by omega) (by omega),
          cop_of_lt (p - 2) (by omega) (by omega), ?_⟩
        exact (show 1 + 1 + (p - 2) ≡ r [MOD p] by
          rw [show 1 + 1 + (p - 2) = p by omega, h0, Nat.ModEq]; simp).trans hrmod
      · by_cases h1 : r = 1
        · refine ⟨1, 2, p - 2, cop_of_lt 1 (by omega) (by omega), cop_of_lt 2 (by omega) (by omega),
            cop_of_lt (p - 2) (by omega) (by omega), ?_⟩
          exact (show 1 + 2 + (p - 2) ≡ r [MOD p] by
            rw [show 1 + 2 + (p - 2) = p + 1 by omega, h1, Nat.ModEq, Nat.add_mod_left]).trans hrmod
        · by_cases h2 : r = 2
          · refine ⟨2, 2, p - 2, cop_of_lt 2 (by omega) (by omega), cop_of_lt 2 (by omega) (by omega),
              cop_of_lt (p - 2) (by omega) (by omega), ?_⟩
            exact (show 2 + 2 + (p - 2) ≡ r [MOD p] by
              rw [show 2 + 2 + (p - 2) = p + 2 by omega, h2, Nat.ModEq, Nat.add_mod_left]).trans hrmod
          · refine ⟨1, 1, r - 2, cop_of_lt 1 (by omega) (by omega), cop_of_lt 1 (by omega) (by omega),
              cop_of_lt (r - 2) (by omega) (by omega), ?_⟩
            rw [show 1 + 1 + (r - 2) = r by omega]
            exact hrmod

private lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : Nat.Coprime b m) :
    Nat.Coprime a m := by
  have h1 : Nat.gcd a m = Nat.gcd (Nat.mod a m) m := by
    rw [nat_mod_def, Nat.gcd_comm a m, Nat.gcd_rec]
  have h2 : Nat.gcd b m = Nat.gcd (Nat.mod b m) m := by
    rw [nat_mod_def, Nat.gcd_comm b m, Nat.gcd_rec]
  rw [Nat.Coprime, h1, show Nat.mod a m = Nat.mod b m from h, ← h2]
  exact hb

/-- Any odd `N` is congruent mod any squarefree `W ≥ 2` to `b₁ + b₂ + b₃` with `1 ≤ bᵢ < W` coprime to `W`. -/
lemma exists_odd_unit_triple {W N : ℕ} (hW : 2 ≤ W) (hsq : Squarefree W) (hodd : Odd N) :
    ∃ b₁ b₂ b₃ : ℕ,
      1 ≤ b₁ ∧ b₁ < W ∧ Nat.Coprime b₁ W ∧
      1 ≤ b₂ ∧ b₂ < W ∧ Nat.Coprime b₂ W ∧
      1 ≤ b₃ ∧ b₃ < W ∧ Nat.Coprime b₃ W ∧
      b₁ + b₂ + b₃ ≡ N [MOD W] := by
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∃ b₁ b₂ b₃ : ℕ,
        Nat.Coprime b₁ (∏ p ∈ s, p) ∧ Nat.Coprime b₂ (∏ p ∈ s, p) ∧ Nat.Coprime b₃ (∏ p ∈ s, p) ∧
        b₁ + b₂ + b₃ ≡ N [MOD (∏ p ∈ s, p)] := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, 1, 1, by simp, by simp, by simp, by simp [Nat.ModEq, Nat.mod_one]⟩
    | @insert p s hps ih =>
      intro hs
      have hpp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      obtain ⟨a₁, a₂, a₃, ha1, ha2, ha3, hamod⟩ := ih hs'
      obtain ⟨c₁, c₂, c₃, hc1, hc2, hc3, hcmod⟩ := exists_unit_triple_prime hpp (fun _ => hodd)
      set P := ∏ q ∈ s, q
      have hcop : Nat.Coprime p P := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpp (hs' q hq)).mpr (fun heq => hps (heq ▸ hq))
      let r₁ := Nat.chineseRemainder hcop c₁ a₁
      let r₂ := Nat.chineseRemainder hcop c₂ a₂
      let r₃ := Nat.chineseRemainder hcop c₃ a₃
      have hcop1 : Nat.Coprime r₁.val (p * P) :=
        Nat.Coprime.mul_right (coprime_of_modEq r₁.property.1 hc1) (coprime_of_modEq r₁.property.2 ha1)
      have hcop2 : Nat.Coprime r₂.val (p * P) :=
        Nat.Coprime.mul_right (coprime_of_modEq r₂.property.1 hc2) (coprime_of_modEq r₂.property.2 ha2)
      have hcop3 : Nat.Coprime r₃.val (p * P) :=
        Nat.Coprime.mul_right (coprime_of_modEq r₃.property.1 hc3) (coprime_of_modEq r₃.property.2 ha3)
      have hm1 : r₁.val + r₂.val + r₃.val ≡ N [MOD p] :=
        ((r₁.property.1.add r₂.property.1).add r₃.property.1).trans hcmod
      have hm2 : r₁.val + r₂.val + r₃.val ≡ N [MOD P] :=
        ((r₁.property.2.add r₂.property.2).add r₃.property.2).trans hamod
      rw [Finset.prod_insert hps]
      exact ⟨r₁.val, r₂.val, r₃.val, hcop1, hcop2, hcop3,
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩⟩
  have hWeq : ∏ p ∈ W.primeFactors, p = W :=
    (PrimeLocalCompatibleColors.squarefree_eq_prod_primeFactors hsq).symm
  obtain ⟨x₁, x₂, x₃, hx1, hx2, hx3, hmod⟩ :=
    hgen W.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [hWeq] at hx1 hx2 hx3 hmod
  have hWpos : 0 < W := by omega
  set b₁ := Nat.mod x₁ W
  set b₂ := Nat.mod x₂ W
  set b₃ := Nat.mod x₃ W
  have hb1c : Nat.Coprime b₁ W := coprime_of_modEq (Nat.mod_modEq x₁ W) hx1
  have hb2c : Nat.Coprime b₂ W := coprime_of_modEq (Nat.mod_modEq x₂ W) hx2
  have hb3c : Nat.Coprime b₃ W := coprime_of_modEq (Nat.mod_modEq x₃ W) hx3
  have pos_of_cop : ∀ b : ℕ, Nat.Coprime b W → 1 ≤ b := fun b hb => by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, Nat.coprime_zero_left] at hb
    omega
  refine ⟨b₁, b₂, b₃, pos_of_cop b₁ hb1c, Nat.mod_lt x₁ hWpos, hb1c,
    pos_of_cop b₂ hb2c, Nat.mod_lt x₂ hWpos, hb2c,
    pos_of_cop b₃ hb3c, Nat.mod_lt x₃ hWpos, hb3c, ?_⟩
  exact (((Nat.mod_modEq x₁ W).add (Nat.mod_modEq x₂ W)).add (Nat.mod_modEq x₃ W)).trans hmod

end

end MatomakiShao2017
