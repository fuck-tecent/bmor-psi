import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISpinPoisson

/-!
# Layer-3 Bilinear Gaussian Spin Sums in Arithmetic Progressions and Sectors (Pod 4)

Proves:
1. `bilinear_gQuad_bound`: separated bilinear bound for `gQuad u (star v)` saving `(min M N)^(-1/8)`.
2. `bilinear_gQuad_congr_sector_bound`: coupled bilinear `gQuad` bound with congruence `(Q, a₀, b₀)`,
   norm window `[L_fn u, R_fn u]`, and angular sector `[θ₁, θ₂]`.
3. `bilinear_gSpin_congr_sector_bound`: coupled bilinear spin bound via FI Lemma 2.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

private lemma gnorm_nonneg (z : GaussianInt) : 0 ≤ z.norm :=
  GaussianChen.gnorm_nonneg_int z

/-- Bounding box of all Gaussian integers with norm at most `R`. -/
def gDisk (R : ℕ) : Finset GaussianInt :=
  let S : Finset ℤ := Finset.Icc (-(Nat.sqrt R : ℤ)) (Nat.sqrt R : ℤ)
  (S ×ˢ S).image (fun p => (⟨p.1, p.2⟩ : GaussianInt))

lemma mem_gDisk_of_norm_le {R : ℕ} {w : GaussianInt} (hle : w.norm ≤ (R : ℤ)) :
    w ∈ gDisk R := by
  unfold gDisk
  rw [Finset.mem_image]
  refine ⟨(w.re, w.im), ?_, by cases w; rfl⟩
  rw [gnorm_eq] at hle
  have hre : w.re.natAbs ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by
    have hsq : ((w.re.natAbs * w.re.natAbs : ℕ) : ℤ) = w.re ^ 2 := by rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
    have : ((w.re.natAbs * w.re.natAbs : ℕ) : ℤ) ≤ (R : ℤ) := by nlinarith [sq_nonneg w.im]
    exact_mod_cast this)
  have him : w.im.natAbs ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by
    have hsq : ((w.im.natAbs * w.im.natAbs : ℕ) : ℤ) = w.im ^ 2 := by rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
    have : ((w.im.natAbs * w.im.natAbs : ℕ) : ℤ) ≤ (R : ℤ) := by nlinarith [sq_nonneg w.re]
    exact_mod_cast this)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Canonical embedding `ℤ[i] → ℂ`. -/
def gToComplex (z : GaussianInt) : ℂ := ⟨(z.re : ℝ), (z.im : ℝ)⟩

open scoped BigOperators Classical
open Real (pi sqrt exp)
open GaussianChen (gnorm gSquarefree gDivisors gMu gTau gLambda gPrimaryBall primary)

/-! ### Section 1: Separated Bilinear Bound for `gQuad` -/

lemma card_primary_le_nine_mul {M : ℕ} (hM : 1 ≤ M) {U : Finset GaussianInt}
    (hU : ∀ u ∈ U, IsPrimary u ∧ u.norm ≤ (M : ℤ)) : (U.card : ℝ) ≤ 9 * (M : ℝ) := by
  set R : ℤ := (Nat.sqrt M : ℤ)
  have hsub : U ⊆ (Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R).image (fun p => ⟨p.1, p.2⟩) := fun u hu => by
    have hle := (hU u hu).2; rw [gnorm_eq] at hle
    have hre_nat : u.re.natAbs ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by
      have hsq : ((u.re.natAbs * u.re.natAbs : ℕ) : ℤ) = u.re ^ 2 := by rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
      have : ((u.re.natAbs * u.re.natAbs : ℕ) : ℤ) ≤ (M : ℤ) := by nlinarith [sq_nonneg u.im]
      exact_mod_cast this)
    have him_nat : u.im.natAbs ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by
      have hsq : ((u.im.natAbs * u.im.natAbs : ℕ) : ℤ) = u.im ^ 2 := by rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
      have : ((u.im.natAbs * u.im.natAbs : ℕ) : ℤ) ≤ (M : ℤ) := by nlinarith [sq_nonneg u.re]
      exact_mod_cast this)
    exact Finset.mem_image.mpr ⟨(u.re, u.im), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by cases u; rfl⟩
  have hcard : U.card ≤ (2 * Nat.sqrt M + 1) ^ 2 := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Int.card_Icc, sq]
    have : (R + 1 - -R).toNat = 2 * Nat.sqrt M + 1 := by omega
    rw [this]
  have h1 : 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by omega)
  have hsq : Nat.sqrt M ^ 2 ≤ M := by rw [sq]; exact Nat.sqrt_le M
  exact_mod_cast hcard.trans (by nlinarith : (2 * Nat.sqrt M + 1) ^ 2 ≤ 9 * M)

lemma primary_assoc_spec {z : GaussianInt} (hz : z ≠ 0) :
    Associated z (primary z) ∧ GaussianChen.IsPrimary (primary z) ∧
      gnorm (primary z) = gnorm z ∧ gTau (primary z) = gTau z :=
  ⟨(GaussianChen.primary_associated z).symm, GaussianChen.isPrimary_primary hz,
   GaussianChen.gnorm_primary z, congrArg Finset.card (GaussianChen.gDivisors_primary z)⟩

lemma sum_gTau_sq_primary_le {M : ℕ} (hM : 1 ≤ M) {U : Finset GaussianInt}
    (hU : ∀ u ∈ U, IsPrimary u ∧ u.norm ≤ (M : ℤ)) :
    ∑ u ∈ U, (gTau u : ℝ) ^ 2 ≤ (M : ℝ) * (20 * (Real.log (M : ℝ) + 1)) ^ 4 := by
  have hinj : Set.InjOn primary U := fun u₁ hu₁ u₂ hu₂ heq => by
    have h1 := (primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hU u₁ hu₁).1))).1
    have h2 := (primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hU u₂ hu₂).1))).1
    exact eq_of_associated_primary (hU u₁ hu₁).1 (hU u₂ hu₂).1 (h1.trans (heq ▸ h2.symm))
  have hsub : U.image primary ⊆ gPrimaryBall M := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
    have hsp := primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hU u hu).1))
    rw [GaussianChen.mem_gPrimaryBall]
    refine ⟨hsp.2.1, ?_⟩; rw [hsp.2.2.1]
    have hcast : (u.norm.natAbs : ℤ) = u.norm := Int.natAbs_of_nonneg (gnorm_nonneg u)
    have hle := (hU u hu).2; change u.norm.natAbs ≤ M; omega
  calc ∑ u ∈ U, (gTau u : ℝ) ^ 2
      = ∑ u ∈ U, (gTau (primary u) : ℝ) ^ 2 := Finset.sum_congr rfl (fun u hu => by
          rw [(primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hU u hu).1))).2.2.2])
    _ = ∑ a ∈ U.image primary, (gTau a : ℝ) ^ 2 := (Finset.sum_image (f := fun a => (gTau a : ℝ) ^ 2) hinj).symm
    _ ≤ ∑ a ∈ gPrimaryBall M, (gTau a : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (M : ℝ) * (20 * (Real.log (M : ℝ) + 1)) ^ 4 := GaussianChen.sum_gTau_sq_le hM

/-- Diagonal square-product pair count for `‖b v‖ ≤ 1`:
`#{(v₁, v₂) ∈ V × V : ∃ s primary, v₁ * v₂ = s^2} ≤ N * (20 * (log N + 1))^4`. -/
private lemma card_sq_prod_pairs_le {N : ℕ} (hN : 1 ≤ N) {V : Finset GaussianInt}
    (hV : ∀ v ∈ V, IsPrimary v ∧ v.norm ≤ (N : ℤ)) :
    (((V ×ˢ V).filter (fun p => ∃ s : GaussianInt, IsPrimary s ∧ p.1 * p.2 = s ^ 2)).card : ℝ) ≤
      (N : ℝ) * (20 * (Real.log (N : ℝ) + 1)) ^ 4 := by
  set P := (V ×ˢ V).filter (fun p => ∃ s : GaussianInt, IsPrimary s ∧ p.1 * p.2 = s ^ 2)
  let rootOf : GaussianInt × GaussianInt → GaussianInt := fun p =>
    if h : ∃ s : GaussianInt, IsPrimary s ∧ p.1 * p.2 = s ^ 2 then Classical.choose h else 1
  set S := P.image rootOf
  have hS_prim : ∀ s ∈ S, IsPrimary s ∧ s.norm ≤ (N : ℤ) := fun s hs => by
    rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpV, hex⟩
    rcases Finset.mem_product.mp hpV with ⟨h1, h2⟩
    have hspec := Classical.choose_spec hex
    set s₀ := Classical.choose hex
    have hr_eq : rootOf p = s₀ := by simp only [rootOf, hex, ↓reduceDIte, s₀]
    rw [hr_eq]; refine ⟨hspec.1, ?_⟩
    have hsq_le : s₀.norm ^ 2 ≤ (N : ℤ) ^ 2 := by
      have hn : (p.1 * p.2).norm = s₀.norm ^ 2 := by rw [hspec.2, sq, Zsqrtd.norm_mul, sq]
      rw [← hn, Zsqrtd.norm_mul, sq]
      exact mul_le_mul (hV p.1 h1).2 (hV p.2 h2).2 (gnorm_nonneg _) (Nat.cast_nonneg _)
    nlinarith [gnorm_nonneg s₀]
  have hfib : ∀ s ∈ S, (P.filter (fun p => rootOf p = s)).card ≤ gTau s ^ 2 := fun s hs => by
    have hs_ne := ne_zero_of_odd_norm (odd_norm_of_isPrimary (hS_prim s hs).1)
    have hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => primary p.1)
        (P.filter (fun p => rootOf p = s)) := fun p₁ hp₁ p₂ hp₂ heq => by
      dsimp only at heq
      rcases Finset.mem_filter.mp hp₁ with ⟨h1P, h1r⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨h2P, h2r⟩
      rcases Finset.mem_filter.mp h1P with ⟨h1V, h1ex⟩
      rcases Finset.mem_filter.mp h2P with ⟨h2V, h2ex⟩
      have h1_eq : p₁.1 * p₁.2 = s ^ 2 := by
        have := (Classical.choose_spec h1ex).2; simp only [rootOf, h1ex, ↓reduceDIte] at h1r; rwa [h1r] at this
      have h2_eq : p₂.1 * p₂.2 = s ^ 2 := by
        have := (Classical.choose_spec h2ex).2; simp only [rootOf, h2ex, ↓reduceDIte] at h2r; rwa [h2r] at this
      have h1p := (hV p₁.1 (Finset.mem_product.mp h1V).1).1
      have h2p := (hV p₂.1 (Finset.mem_product.mp h2V).1).1
      have h1_a := (primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary h1p))).1
      have h2_a := (primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary h2p))).1
      have hp1eq : p₁.1 = p₂.1 := eq_of_associated_primary h1p h2p (h1_a.trans (heq ▸ h2_a.symm))
      have hp2eq : p₁.2 = p₂.2 := mul_left_cancel₀ (ne_zero_of_odd_norm (odd_norm_of_isPrimary h1p)) (by rw [h1_eq, ← h2_eq, hp1eq])
      exact Prod.ext hp1eq hp2eq
    have hsub : (P.filter (fun p => rootOf p = s)).image (fun p => primary p.1) ⊆ gDivisors (s ^ 2) := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpr⟩
      rcases Finset.mem_filter.mp hpP with ⟨hpV, hpex⟩
      have h1_eq : p.1 * p.2 = s ^ 2 := by
        have := (Classical.choose_spec hpex).2; simp only [rootOf, hpex, ↓reduceDIte] at hpr; rwa [hpr] at this
      have hsp := primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hV p.1 (Finset.mem_product.mp hpV).1).1))
      rw [GaussianChen.mem_gDivisors]
      rcases hsp.1 with ⟨u, hu⟩
      exact ⟨pow_ne_zero 2 hs_ne, hsp.2.1, ⟨(u⁻¹ : GaussianIntˣ) * p.2, by rw [← h1_eq, ← hu]; simp [mul_assoc]⟩⟩
    calc (P.filter (fun p => rootOf p = s)).card
        = ((P.filter (fun p => rootOf p = s)).image (fun p => primary p.1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ gTau (s ^ 2) := Finset.card_le_card hsub
      _ ≤ gTau s ^ 2 := by rw [sq, sq]; exact GaussianChen.gTau_mul_le hs_ne hs_ne
  have hpart : P.card = ∑ s ∈ S, (P.filter (fun p => rootOf p = s)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := rootOf) (t := S) (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
    refine Finset.sum_congr rfl (fun s _ => by rw [Finset.card_eq_sum_ones])
  calc (P.card : ℝ) = ∑ s ∈ S, ((P.filter (fun p => rootOf p = s)).card : ℝ) := by rw [hpart]; push_cast; rfl
    _ ≤ ∑ s ∈ S, (gTau s : ℝ) ^ 2 := Finset.sum_le_sum (fun s hs => by exact_mod_cast hfib s hs)
    _ ≤ (N : ℝ) * (20 * (Real.log (N : ℝ) + 1)) ^ 4 := sum_gTau_sq_primary_le hN hS_prim

/-- Reusable Gaussian-weighted Cauchy–Schwarz bound for `gQuad` sums with `‖b v‖ ≤ 1`. -/
private lemma gaussian_cs_gQuad_bound {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {U V : Finset GaussianInt}
    (hU : ∀ u ∈ U, IsPrimary u ∧ u.norm ≤ (M : ℤ)) (hV : ∀ v ∈ V, IsPrimary v ∧ v.norm ≤ (N : ℤ))
    (a b : GaussianInt → ℂ) (hb : ∀ v ∈ V, ‖b v‖ ≤ 1) :
    ‖∑ u ∈ U, ∑ v ∈ V, a u * b v * (gQuad u (star v) : ℂ)‖ ^ 2 ≤
      81 * (∑ u ∈ U, ‖a u‖ ^ 2) *
        ((4 * (M : ℝ) * (N : ℝ) + 288 * (N : ℝ) ^ 3) * (20 * (Real.log (N : ℝ) + 1)) ^ 4) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcs : ‖∑ u ∈ U, ∑ v ∈ V, a u * b v * (gQuad u (star v) : ℂ)‖ ^ 2 ≤
      (∑ u ∈ U, ‖a u‖ ^ 2) * ∑ u ∈ U, ‖∑ v ∈ V, b v * (gQuad (star u) v : ℂ)‖ ^ 2 := by
    have h2 : ∑ u ∈ U, ∑ v ∈ V, a u * b v * (gQuad u (star v) : ℂ) =
        ∑ u ∈ U, a u * (∑ v ∈ V, b v * (gQuad (star u) v : ℂ)) :=
      Finset.sum_congr rfl (fun u _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun v _ => by
          rw [← gQuad_star_eq u (star v), star_star]; ring))
    have h1 : ‖∑ u ∈ U, a u * (∑ v ∈ V, b v * (gQuad (star u) v : ℂ))‖ ≤
        ∑ u ∈ U, ‖a u‖ * ‖∑ v ∈ V, b v * (gQuad (star u) v : ℂ)‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl (fun _ _ => norm_mul _ _))
    rw [h2]; exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq U _ _)
  have hexp_pi : exp pi ≤ 81 := by
    have h1 : exp pi ≤ exp 4 := Real.exp_le_exp.mpr Real.pi_lt_four.le
    have h2 : exp 4 = (exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    linarith [pow_le_pow_left₀ (Real.exp_pos 1).le h3 4, show (3 : ℝ) ^ 4 = 81 by norm_num]
  let G : GaussianInt → ℝ := fun w => if IsPrimary w then
    exp (-pi * (w.norm : ℝ) / (M : ℝ)) * ‖∑ v ∈ V, b v * (gQuad w v : ℂ)‖ ^ 2 else 0
  have hG_summ : Summable G := by
    set B : ℝ := (V.card : ℝ)
    refine Summable.of_nonneg_of_le (fun w => by dsimp only [G]; split_ifs <;> positivity) (fun w => ?_)
      ((summable_exp_neg_pi_gnorm (inv_pos.mpr hM_pos)).mul_right (B ^ 2))
    dsimp only [G]; split_ifs
    · have hle : ‖∑ v ∈ V, b v * (gQuad w v : ℂ)‖ ≤ B :=
        calc ‖∑ v ∈ V, b v * (gQuad w v : ℂ)‖
            ≤ ∑ v ∈ V, ‖b v * (gQuad w v : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _v ∈ V, (1 : ℝ) := Finset.sum_le_sum (fun v hv => by
                rw [norm_mul, Complex.norm_intCast]
                exact (mul_le_mul (hb v hv) (by exact_mod_cast gQuad_abs_le_one w v) (abs_nonneg _) zero_le_one).trans_eq (mul_one _))
          _ = B := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [show -pi * (w.norm : ℝ) / (M : ℝ) = -pi * (M : ℝ)⁻¹ * (w.norm : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (Real.exp_pos _).le
    · positivity
  have hdom : ∑ u ∈ U, ‖∑ v ∈ V, b v * (gQuad (star u) v : ℂ)‖ ^ 2 ≤ exp pi * ∑' w : GaussianInt, G w := by
    have hinj_st : Set.InjOn (star : GaussianInt → GaussianInt) U := fun _ _ _ _ h => by
      have := congrArg star h; rwa [star_star, star_star] at this
    have hpt : ∀ u ∈ U, ‖∑ v ∈ V, b v * (gQuad (star u) v : ℂ)‖ ^ 2 ≤ exp pi * G (star u) := fun u hu => by
      dsimp only [G]; simp only [(isPrimary_star_iff u).mpr (hU u hu).1, norm_star_eq, ↓reduceIte]
      rw [← mul_assoc, ← Real.exp_add]
      have hge1 : 1 ≤ exp (pi + -pi * (u.norm : ℝ) / (M : ℝ)) := by
        rw [Real.one_le_exp_iff]
        have hdiv : (u.norm : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast (hU u hu).2)
        nlinarith [Real.pi_pos, show -pi * (u.norm : ℝ) / (M : ℝ) = -pi * ((u.norm : ℝ) / (M : ℝ)) by ring]
      exact le_mul_of_one_le_left (sq_nonneg _) hge1
    calc ∑ u ∈ U, ‖∑ v ∈ V, b v * (gQuad (star u) v : ℂ)‖ ^ 2
        ≤ ∑ u ∈ U, exp pi * G (star u) := Finset.sum_le_sum hpt
      _ = exp pi * ∑ w ∈ U.image star, G w := by rw [← Finset.mul_sum, Finset.sum_image hinj_st]
      _ ≤ exp pi * ∑' w : GaussianInt, G w := mul_le_mul_of_nonneg_left
          (hG_summ.sum_le_tsum (U.image star) (fun w _ => by dsimp only [G]; split_ifs <;> positivity)) (Real.exp_pos _).le
  have hG_expand : ((∑' w : GaussianInt, G w : ℝ) : ℂ) =
      ∑ p ∈ V ×ˢ V, b p.1 * starRingEnd ℂ (b p.2) *
        ∑' w : GaussianInt, if IsPrimary w then (exp (-pi * (w.norm : ℝ) / (M : ℝ)) * (gQuad w (p.1 * p.2) : ℝ) : ℂ) else 0 := by
    have hpt_C : ∀ w : GaussianInt, (G w : ℂ) =
        ∑ p ∈ V ×ˢ V, b p.1 * starRingEnd ℂ (b p.2) *
          (if IsPrimary w then (exp (-pi * (w.norm : ℝ) / (M : ℝ)) * (gQuad w (p.1 * p.2) : ℝ) : ℂ) else 0) := fun w => by
      dsimp only [G]
      by_cases hw : IsPrimary w
      · simp only [hw, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow]
        have hsq : ((‖∑ v ∈ V, b v * (gQuad w v : ℂ)‖ : ℂ) ^ 2) =
            (∑ v ∈ V, b v * (gQuad w v : ℂ)) * starRingEnd ℂ (∑ v ∈ V, b v * (gQuad w v : ℂ)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hsq, map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl (fun v₁ hv₁ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v₂ hv₂ => ?_)
        rw [map_mul, map_intCast, gQuad_mul_right w (hV v₁ hv₁).1 (hV v₂ hv₂).1]; push_cast; ring
      · simp [hw]
    have hs_p : ∀ p ∈ V ×ˢ V, Summable (fun w : GaussianInt =>
        b p.1 * starRingEnd ℂ (b p.2) *
          (if IsPrimary w then (exp (-pi * (w.norm : ℝ) / (M : ℝ)) * (gQuad w (p.1 * p.2) : ℝ) : ℂ) else 0)) := fun p _ => by
      refine Summable.of_norm_bounded (g := fun w => ‖b p.1‖ * ‖b p.2‖ * exp (-pi * (M : ℝ)⁻¹ * (w.norm : ℝ)))
        ((summable_exp_neg_pi_gnorm (inv_pos.mpr hM_pos)).mul_left _) (fun w => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      by_cases hw : IsPrimary w
      · simp only [hw, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
        rw [show -pi * (M : ℝ)⁻¹ * (w.norm : ℝ) = -pi * (w.norm : ℝ) / (M : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (by exact_mod_cast gQuad_abs_le_one _ _)
          (Real.exp_pos _).le).trans_eq (mul_one _)) (by positivity)
      · simp only [hw, ↓reduceIte, norm_zero, mul_zero]; positivity
    rw [Complex.ofReal_tsum, tsum_congr hpt_C, Summable.tsum_finsetSum hs_p]
    exact Finset.sum_congr rfl (fun _ _ => tsum_mul_left)
  have htsum_triv : ∑' w : GaussianInt, exp (-pi * (M : ℝ)⁻¹ * (w.norm : ℝ)) ≤ 4 * (M : ℝ) := by
    rw [tsum_exp_neg_pi_gnorm_eq (inv_pos.mpr hM_pos)]
    have h1d := tsum_exp_neg_pi_int_sq_le (inv_pos.mpr hM_pos)
    rw [Real.sqrt_inv, inv_inv] at h1d
    have h1M : (1 : ℝ) ≤ sqrt (M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
    have hnn : 0 ≤ ∑' n : ℤ, exp (-pi * (M : ℝ)⁻¹ * (n : ℝ) ^ 2) := tsum_nonneg (fun _ => (Real.exp_pos _).le)
    calc (∑' n : ℤ, exp (-pi * (M : ℝ)⁻¹ * (n : ℝ) ^ 2)) ^ 2
        ≤ (2 * sqrt (M : ℝ)) ^ 2 := pow_le_pow_left₀ hnn (by linarith) 2
      _ = 4 * (M : ℝ) := by rw [mul_pow, Real.sq_sqrt hM_pos.le]; ring
  have hG_bound : ∑' w : GaussianInt, G w ≤
      (4 * (M : ℝ) * (N : ℝ) + 288 * (N : ℝ) ^ 3) * (20 * (Real.log (N : ℝ) + 1)) ^ 4 := by
    have hnn_G : 0 ≤ ∑' w : GaussianInt, G w := tsum_nonneg (fun w => by dsimp only [G]; split_ifs <;> positivity)
    rw [← Real.norm_of_nonneg hnn_G, ← Complex.norm_real, hG_expand]
    refine (norm_sum_le _ _).trans ?_
    have hp_le : ∀ p ∈ V ×ˢ V,
        ‖b p.1 * starRingEnd ℂ (b p.2) * ∑' w : GaussianInt, if IsPrimary w then
          (exp (-pi * (w.norm : ℝ) / (M : ℝ)) * (gQuad w (p.1 * p.2) : ℝ) : ℂ) else 0‖ ≤
        (if ∃ s : GaussianInt, IsPrimary s ∧ p.1 * p.2 = s ^ 2 then 4 * (M : ℝ) else 0) +
        32 * (N : ℝ) * (gTau p.1 : ℝ) * (gTau p.2 : ℝ) := fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have hb12 : ‖b p.1‖ * ‖b p.2‖ ≤ 1 := (mul_le_mul (hb p.1 hp1) (hb p.2 hp2) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
      obtain ⟨q, s, hq, hs, hqsq, hfac⟩ := exists_primary_sqf_mul_sq (isPrimary_mul (hV p.1 hp1).1 (hV p.2 hp2).1)
      by_cases hq1 : q.norm = 1
      · have hq_eq1 : q = 1 := eq_of_associated_primary hq isPrimary_one
          (associated_one_iff_isUnit.mpr (isUnit_iff_dvd_one.mpr ⟨star q, by rw [mul_star_eq_norm, hq1]; rfl⟩))
        have hex : ∃ s₀ : GaussianInt, IsPrimary s₀ ∧ p.1 * p.2 = s₀ ^ 2 := ⟨s, hs, by rw [hfac, hq_eq1, one_mul]⟩
        simp only [hex, ↓reduceIte]
        have hs_triv := summable_exp_neg_pi_gnorm (inv_pos.mpr hM_pos)
        have hpt_le : ∀ w : GaussianInt, ‖if IsPrimary w then
            (exp (-pi * (w.norm : ℝ) / (M : ℝ)) * (gQuad w (p.1 * p.2) : ℝ) : ℂ) else 0‖ ≤
            exp (-pi * (M : ℝ)⁻¹ * (w.norm : ℝ)) := fun w => by
          by_cases hw : IsPrimary w
          · simp only [hw, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
            rw [show -pi * (M : ℝ)⁻¹ * (w.norm : ℝ) = -pi * (w.norm : ℝ) / (M : ℝ) by ring]
            exact (mul_le_mul_of_nonneg_left (by exact_mod_cast gQuad_abs_le_one _ _) (Real.exp_pos _).le).trans_eq (mul_one _)
          · simp only [hw, ↓reduceIte, norm_zero]; positivity
        have hts_le : ‖∑' w : GaussianInt, if IsPrimary w then
            (exp (-pi * (w.norm : ℝ) / (M : ℝ)) * (gQuad w (p.1 * p.2) : ℝ) : ℂ) else 0‖ ≤ 4 * (M : ℝ) :=
          (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le hs_triv)).trans
            (((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le hs_triv).tsum_le_tsum hpt_le hs_triv).trans htsum_triv)
        have h1 := (mul_le_mul hb12 hts_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hnn2 : 0 ≤ 32 * (N : ℝ) * (gTau p.1 : ℝ) * (gTau p.2 : ℝ) := by positivity
        linarith
      · have hgt1 : 1 < q.norm := by
          have hgn := (GaussianChen.gnorm_pos_iff q).mpr (ne_zero_of_odd_norm (odd_norm_of_isPrimary hq))
          change 0 < q.norm.natAbs at hgn; have := Int.natAbs_of_nonneg (gnorm_nonneg q); omega
        have hoff := gaussian_weighted_gQuad_offdiag_bound hq hs hqsq hgt1 hM_pos
        rw [← hfac] at hoff
        have hsq_q : sqrt (q.norm : ℝ) ≤ (N : ℝ) := by
          rw [Real.sqrt_le_iff]; refine ⟨Nat.cast_nonneg _, ?_⟩
          have hs_ge1 : (1 : ℤ) ≤ s.norm ^ 2 := by
            have hgn := (GaussianChen.gnorm_pos_iff s).mpr (ne_zero_of_odd_norm (odd_norm_of_isPrimary hs))
            change 0 < s.norm.natAbs at hgn; have := Int.natAbs_of_nonneg (gnorm_nonneg s)
            have hs1 : (1 : ℤ) ≤ s.norm := by omega
            nlinarith
          have hn_fac : (p.1 * p.2).norm = q.norm * s.norm ^ 2 := by rw [hfac, Zsqrtd.norm_mul, sq, Zsqrtd.norm_mul, sq]
          have h12 : (p.1 * p.2).norm ≤ (N : ℤ) ^ 2 := by
            rw [Zsqrtd.norm_mul, sq]; exact mul_le_mul (hV p.1 hp1).2 (hV p.2 hp2).2 (gnorm_nonneg _) (Nat.cast_nonneg _)
          exact_mod_cast (by nlinarith [gnorm_nonneg q] : q.norm ≤ (N : ℤ) ^ 2)
        have htau_s : gTau s ≤ gTau p.1 * gTau p.2 := by
          have hsub_div : gDivisors s ⊆ gDivisors (p.1 * p.2) := fun d hd => by
            rw [GaussianChen.mem_gDivisors] at hd ⊢
            exact ⟨mul_ne_zero (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hV p.1 hp1).1))
              (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hV p.2 hp2).1)), hd.2.1,
              dvd_trans hd.2.2 ⟨q * s, by rw [hfac]; ring⟩⟩
          exact (Finset.card_le_card hsub_div).trans
            (GaussianChen.gTau_mul_le (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hV p.1 hp1).1))
              (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hV p.2 hp2).1)))
        have hoff' : ‖∑' w : GaussianInt, if IsPrimary w then
            (exp (-pi * (w.norm : ℝ) / (M : ℝ)) * (gQuad w (p.1 * p.2) : ℝ) : ℂ) else 0‖ ≤
            32 * (N : ℝ) * (gTau p.1 : ℝ) * (gTau p.2 : ℝ) := by
          have htauR : (gTau s : ℝ) ≤ (gTau p.1 : ℝ) * (gTau p.2 : ℝ) := by exact_mod_cast htau_s
          calc _ ≤ 32 * (gTau s : ℝ) * sqrt (q.norm : ℝ) := hoff
            _ ≤ 32 * ((gTau p.1 : ℝ) * (gTau p.2 : ℝ)) * (N : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left htauR (by norm_num)) hsq_q (Real.sqrt_nonneg _) (by positivity)
            _ = _ := by ring
        have h1 := (mul_le_mul hb12 hoff' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hnn1 : 0 ≤ if ∃ s : GaussianInt, IsPrimary s ∧ p.1 * p.2 = s ^ 2 then 4 * (M : ℝ) else 0 := by
          split_ifs <;> positivity
        linarith
    refine (Finset.sum_le_sum hp_le).trans ?_
    rw [Finset.sum_add_distrib]
    have hdiag : ∑ p ∈ V ×ˢ V, (if ∃ s : GaussianInt, IsPrimary s ∧ p.1 * p.2 = s ^ 2 then 4 * (M : ℝ) else 0) ≤
        4 * (M : ℝ) * ((N : ℝ) * (20 * (Real.log (N : ℝ) + 1)) ^ 4) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (card_sq_prod_pairs_le hN hV) (by positivity)
    have hoff_sum : ∑ p ∈ V ×ˢ V, 32 * (N : ℝ) * (gTau p.1 : ℝ) * (gTau p.2 : ℝ) ≤
        288 * (N : ℝ) ^ 3 * (20 * (Real.log (N : ℝ) + 1)) ^ 4 := by
      have heq : ∑ p ∈ V ×ˢ V, 32 * (N : ℝ) * (gTau p.1 : ℝ) * (gTau p.2 : ℝ) =
          32 * (N : ℝ) * (∑ v ∈ V, (gTau v : ℝ)) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
      rw [heq]
      have hcsV : (∑ v ∈ V, (gTau v : ℝ)) ^ 2 ≤ (V.card : ℝ) * ∑ v ∈ V, (gTau v : ℝ) ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ)) (fun v => (gTau v : ℝ)); simpa using this
      have htau2 := sum_gTau_sq_primary_le hN hV
      have hVc := card_primary_le_nine_mul hN hV
      have h1 : (∑ v ∈ V, (gTau v : ℝ)) ^ 2 ≤ 9 * (N : ℝ) ^ 2 * (20 * (Real.log (N : ℝ) + 1)) ^ 4 :=
        hcsV.trans ((mul_le_mul hVc htau2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    linarith
  calc ‖∑ u ∈ U, ∑ v ∈ V, a u * b v * (gQuad u (star v) : ℂ)‖ ^ 2
      ≤ (∑ u ∈ U, ‖a u‖ ^ 2) * (exp pi * ∑' w : GaussianInt, G w) :=
        hcs.trans (mul_le_mul_of_nonneg_left hdom (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    _ ≤ (∑ u ∈ U, ‖a u‖ ^ 2) * (81 * ((4 * (M : ℝ) * (N : ℝ) + 288 * (N : ℝ) ^ 3) * (20 * (Real.log (N : ℝ) + 1)) ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hexp_pi hG_bound
          (tsum_nonneg (fun w => by dsimp only [G]; split_ifs <;> positivity)) (by norm_num))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := by ring

/-- **Separated Bilinear `gQuad` Bound** (saves `(min M N)^(-1/8)` for ALL `2 ≤ M, N`). -/
theorem bilinear_gQuad_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M N : ℕ}, 2 ≤ M → 2 ≤ N →
        ∀ {U V : Finset GaussianInt},
          (∀ u ∈ U, IsPrimary u ∧ u.norm ≤ (M : ℤ)) →
          (∀ v ∈ V, IsPrimary v ∧ v.norm ≤ (N : ℤ)) →
          ∀ (a b : GaussianInt → ℂ),
            (∀ u ∈ U, ‖a u‖ ≤ 1) → (∀ v ∈ V, ‖b v‖ ≤ 1) →
            ‖∑ u ∈ U, ∑ v ∈ V, a u * b v * (gQuad u (star v) : ℂ)‖ ≤
              C * (M : ℝ) * (N : ℝ) * ((min M N : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) *
                (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2 := by
  have hmain : ∃ C : ℝ, 0 < C ∧
      ∀ {M N : ℕ}, 2 ≤ N → N ≤ M →
        ∀ {U V : Finset GaussianInt},
          (∀ u ∈ U, IsPrimary u ∧ u.norm ≤ (M : ℤ)) →
          (∀ v ∈ V, IsPrimary v ∧ v.norm ≤ (N : ℤ)) →
          ∀ (a b : GaussianInt → ℂ),
            (∀ u ∈ U, ‖a u‖ ≤ 1) → (∀ v ∈ V, ‖b v‖ ≤ 1) →
            ‖∑ u ∈ U, ∑ v ∈ V, a u * b v * (gQuad u (star v) : ℂ)‖ ≤
              C * (M : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 8) *
                (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2 := by
    refine ⟨10 ^ 6, by positivity, fun {M N} hN2 hNM {U V} hU hV a b ha hb => ?_⟩
    have hM1 : 1 ≤ M := by omega
    have hN1 : 1 ≤ N := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hNM_R : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
    have hN2_R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    set L : ℝ := Real.log ((M : ℝ) * (N : ℝ)) + 2
    have hL_ge2 : 2 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) * (N : ℝ) by nlinarith)]
    have hLM : Real.log (M : ℝ) + 1 ≤ L := by dsimp only [L]; linarith [Real.log_le_log hM_pos (show (M : ℝ) ≤ (M : ℝ) * (N : ℝ) by nlinarith)]
    have hLN : Real.log (N : ℝ) + 1 ≤ L := by dsimp only [L]; linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ (M : ℝ) * (N : ℝ) by nlinarith)]
    have hLN2 : Real.log ((N ^ 2 : ℕ) : ℝ) + 1 ≤ 2 * L := by
      dsimp only [L]; have h1 : Real.log ((N ^ 2 : ℕ) : ℝ) = 2 * Real.log (N : ℝ) := by push_cast; rw [Real.log_pow]; ring
      linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ (M : ℝ) * (N : ℝ) by nlinarith)]
    have hU_card : (U.card : ℝ) ≤ 9 * (M : ℝ) := card_primary_le_nine_mul hM1 hU
    have hsum_a2 : ∑ u ∈ U, ‖a u‖ ^ 2 ≤ 9 * (M : ℝ) :=
      (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun u hu => by have := pow_le_pow_left₀ (norm_nonneg _) (ha u hu) 2; linarith)).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hU_card)
    set S_bil : ℝ := ‖∑ u ∈ U, ∑ v ∈ V, a u * b v * (gQuad u (star v) : ℂ)‖
    by_cases hcase : (N : ℝ) ^ ((3 : ℝ) / 2) < (M : ℝ)
    · have hcs := gaussian_cs_gQuad_bound hM1 hN1 hU hV a b hb
      have hN3_le : (N : ℝ) ^ 3 ≤ (M : ℝ) * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        have h1 : (N : ℝ) ^ 3 = (N : ℝ) ^ ((3 : ℝ) / 2) * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_natCast (N : ℝ) 3]
          congr 1; norm_num
        rw [h1, mul_assoc]; exact mul_le_mul_of_nonneg_right hcase.le (by positivity)
      have hMN_le : (M : ℝ) * (N : ℝ) ≤ (M : ℝ) * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]
          have h2 : (N : ℝ) ^ ((1 : ℝ)) ≤ (N : ℝ) ^ ((2 : ℝ) + -(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          simpa using h2
        exact (mul_le_mul_of_nonneg_left h1 hM_pos.le).trans_eq (by ring)
      have hL4 : (20 * (Real.log (N : ℝ) + 1)) ^ 4 ≤ (20 * L) ^ 4 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by linarith)]) (by linarith) 4
      have hS2 : S_bil ^ 2 ≤ 10 ^ 12 * ((M : ℝ) * (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 4) * L ^ 4 := by
        have h1 : (4 * (M : ℝ) * (N : ℝ) + 288 * (N : ℝ) ^ 3) * (20 * (Real.log (N : ℝ) + 1)) ^ 4 ≤
            292 * (M : ℝ) * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) * (20 * L) ^ 4 :=
          mul_le_mul (by linarith) hL4 (by positivity) (by positivity)
        have h2 := hcs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum_a2 (by norm_num)) h1 (by positivity) (by positivity))
        have h3 : 81 * (9 * (M : ℝ)) * (292 * (M : ℝ) * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) * (20 * L) ^ 4) =
            (81 * 9 * 292 * 20 ^ 4 : ℝ) * ((M : ℝ) * (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) * L ^ 4 := by ring
        rw [h3] at h2
        have hpow_le : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hconst : (81 * 9 * 292 * 20 ^ 4 : ℝ) ≤ 10 ^ 12 := by norm_num
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) 4))
        exact mul_le_mul (mul_le_mul_of_nonneg_right hconst (sq_nonneg _)) hpow_le
          (Real.rpow_nonneg hN_pos.le _) (by positivity)
      have hrhs_sq : (10 ^ 6 * (M : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 8) * L ^ 2) ^ 2 =
          10 ^ 12 * ((M : ℝ) * (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 4) * L ^ 4 := by
        have hpow2 : ((N : ℝ) ^ (-(1 : ℝ) / 8)) ^ 2 = (N : ℝ) ^ (-(1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
        calc _ = (10 ^ 6 : ℝ) ^ 2 * ((M : ℝ) * (N : ℝ)) ^ 2 * ((N : ℝ) ^ (-(1 : ℝ) / 8)) ^ 2 * L ^ 4 := by ring
          _ = _ := by rw [hpow2]; ring
      nlinarith [sq_nonneg (S_bil - 10 ^ 6 * (M : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 8) * L ^ 2),
        show (0 : ℝ) ≤ S_bil from norm_nonneg _,
        show (0 : ℝ) ≤ 10 ^ 6 * (M : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 8) * L ^ 2 by positivity]
    · push Not at hcase
      set W : Finset GaussianInt := (V ×ˢ V).image (fun p => p.1 * p.2)
      let c : GaussianInt → ℂ := fun w => ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 * p.2 = w), b p.1 * starRingEnd ℂ (b p.2)
      have hW_prim : ∀ w ∈ W, IsPrimary w ∧ w.norm ≤ ((N ^ 2 : ℕ) : ℤ) := fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨⟨v₁, v₂⟩, hv, rfl⟩
        rcases Finset.mem_product.mp hv with ⟨hv1, hv2⟩
        refine ⟨isPrimary_mul (hV v₁ hv1).1 (hV v₂ hv2).1, ?_⟩
        rw [Zsqrtd.norm_mul]; push_cast; rw [sq]
        exact mul_le_mul (hV v₁ hv1).2 (hV v₂ hv2).2 (gnorm_nonneg _) (Nat.cast_nonneg _)
      have hc_le_tau : ∀ w ∈ W, ‖c w‖ ≤ (gTau w : ℝ) := fun w hw => by
        have hw_ne := ne_zero_of_odd_norm (odd_norm_of_isPrimary (hW_prim w hw).1)
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 * p.2 = w), ‖b p.1 * starRingEnd ℂ (b p.2)‖ ≤
            ((V ×ˢ V).filter (fun p => p.1 * p.2 = w)).card := by
          calc _ ≤ ∑ _p ∈ (V ×ˢ V).filter (fun p => p.1 * p.2 = w), (1 : ℝ) := Finset.sum_le_sum (fun p hp => by
                rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
                rw [norm_mul, Complex.norm_conj]
                exact (mul_le_mul (hb p.1 hp1) (hb p.2 hp2) (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        refine h1.trans ?_
        have hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => primary p.1)
            ((V ×ˢ V).filter (fun p => p.1 * p.2 = w)) := fun p₁ hp₁ p₂ hp₂ heq => by
          dsimp only at heq
          rcases Finset.mem_filter.mp hp₁ with ⟨h1V, h1mul⟩
          rcases Finset.mem_filter.mp hp₂ with ⟨h2V, h2mul⟩
          have h1p := (hV p₁.1 (Finset.mem_product.mp h1V).1).1
          have h2p := (hV p₂.1 (Finset.mem_product.mp h2V).1).1
          have hp1eq : p₁.1 = p₂.1 := eq_of_associated_primary h1p h2p
            ((primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary h1p))).1.trans
              (heq ▸ (primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary h2p))).1.symm))
          exact Prod.ext hp1eq (mul_left_cancel₀ (ne_zero_of_odd_norm (odd_norm_of_isPrimary h1p)) (by rw [h1mul, ← h2mul, hp1eq]))
        have hsub : ((V ×ˢ V).filter (fun p => p.1 * p.2 = w)).image (fun p => primary p.1) ⊆ gDivisors w := fun a ha => by
          rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          rcases Finset.mem_filter.mp hp with ⟨hpV, hpmul⟩
          have hsp := primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hV p.1 (Finset.mem_product.mp hpV).1).1))
          rw [GaussianChen.mem_gDivisors]; rcases hsp.1 with ⟨u, hu⟩
          exact ⟨hw_ne, hsp.2.1, ⟨(u⁻¹ : GaussianIntˣ) * p.2, by rw [← hpmul, ← hu]; simp [mul_assoc]⟩⟩
        exact_mod_cast (by rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub)
      have hfirst_cs : S_bil ^ 2 ≤ (U.card : ℝ) * ‖∑ w ∈ W, ∑ u ∈ U, c w * (1 : ℂ) * (gQuad w (star u) : ℂ)‖ := by
        have hcs1 : S_bil ^ 2 ≤ (∑ u ∈ U, ‖a u‖ ^ 2) * ∑ u ∈ U, ‖∑ v ∈ V, b v * (gQuad u (star v) : ℂ)‖ ^ 2 := by
          have h2 : ∑ u ∈ U, ∑ v ∈ V, a u * b v * (gQuad u (star v) : ℂ) =
              ∑ u ∈ U, a u * (∑ v ∈ V, b v * (gQuad u (star v) : ℂ)) :=
            Finset.sum_congr rfl (fun u _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring))
          have h1 : ‖∑ u ∈ U, a u * (∑ v ∈ V, b v * (gQuad u (star v) : ℂ))‖ ≤
              ∑ u ∈ U, ‖a u‖ * ‖∑ v ∈ V, b v * (gQuad u (star v) : ℂ)‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl (fun _ _ => norm_mul _ _))
          dsimp only [S_bil]; rw [h2]
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq U _ _)
        have ha2_le : ∑ u ∈ U, ‖a u‖ ^ 2 ≤ (U.card : ℝ) :=
          (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun u hu => by have := pow_le_pow_left₀ (norm_nonneg _) (ha u hu) 2; linarith)).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
        have hident : ((∑ u ∈ U, ‖∑ v ∈ V, b v * (gQuad u (star v) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
            ∑ w ∈ W, ∑ u ∈ U, c w * (1 : ℂ) * (gQuad w (star u) : ℂ) := by
          push_cast
          have hsq : ∀ u ∈ U, ((‖∑ v ∈ V, b v * (gQuad u (star v) : ℂ)‖ : ℂ) ^ 2) =
              ∑ p ∈ V ×ˢ V, b p.1 * starRingEnd ℂ (b p.2) * (gQuad (p.1 * p.2) (star u) : ℂ) := fun u hu => by
            rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
                map_sum, Finset.sum_mul, Finset.sum_product]
            refine Finset.sum_congr rfl (fun v₁ hv₁ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun v₂ hv₂ => ?_)
            rw [map_mul, map_intCast, gQuad_symm_star (hU u hu).1 (hV v₁ hv₁).1,
                gQuad_symm_star (hU u hu).1 (hV v₂ hv₂).1, gQuad_mul_left v₁ v₂ ((isPrimary_star_iff u).mpr (hU u hu).1)]
            push_cast; ring
          rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
          rw [← Finset.sum_fiberwise_of_maps_to (s := V ×ˢ V) (t := W) (g := fun p => p.1 * p.2)
            (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun u _ => ?_)
          dsimp only [c]; rw [mul_one, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        have hnorm_eq : ∑ u ∈ U, ‖∑ v ∈ V, b v * (gQuad u (star v) : ℂ)‖ ^ 2 =
            ‖∑ w ∈ W, ∑ u ∈ U, c w * (1 : ℂ) * (gQuad w (star u) : ℂ)‖ := by
          rw [← hident, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
        rw [← hnorm_eq]
        exact hcs1.trans (mul_le_mul_of_nonneg_right ha2_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      have hN2_ge1 : 1 ≤ N ^ 2 := by nlinarith
      have hcs2 := gaussian_cs_gQuad_bound hN2_ge1 hM1 hW_prim hU c (fun _ => (1 : ℂ)) (fun _ _ => by simp)
      have hc2_sum : ∑ w ∈ W, ‖c w‖ ^ 2 ≤ (N : ℝ) ^ 2 * (40 * L) ^ 4 := by
        have h1 : ∑ w ∈ W, ‖c w‖ ^ 2 ≤ ∑ w ∈ W, (gTau w : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun w hw => pow_le_pow_left₀ (norm_nonneg _) (hc_le_tau w hw) 2)
        have h2 := sum_gTau_sq_primary_le hN2_ge1 hW_prim
        have h3 : (20 * (Real.log ((N ^ 2 : ℕ) : ℝ) + 1)) ^ 4 ≤ (40 * L) ^ 4 :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) by exact_mod_cast hN2_ge1)])
            (by linarith) 4
        exact h1.trans (h2.trans (by push_cast at *; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)))
      have hS4 : S_bil ^ 4 ≤ 10 ^ 24 * ((M : ℝ) * (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 : ℝ) / 2) * L ^ 8 := by
        have hsq1 : S_bil ^ 4 ≤ (9 * (M : ℝ)) ^ 2 * ‖∑ w ∈ W, ∑ u ∈ U, c w * (1 : ℂ) * (gQuad w (star u) : ℂ)‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (sq_nonneg S_bil) hfirst_cs 2
          rw [mul_pow, show (S_bil ^ 2) ^ 2 = S_bil ^ 4 by ring] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hU_card 2) (sq_nonneg _))
        have hM_le : (M : ℝ) ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          have h1 : (N : ℝ) ^ ((3 : ℝ) / 2) = (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]; congr 1; norm_num
          linarith
        have hbr : (4 * ((N ^ 2 : ℕ) : ℝ) * (M : ℝ) + 288 * (M : ℝ) ^ 3) * (20 * (Real.log (M : ℝ) + 1)) ^ 4 ≤
            292 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) * (20 * L) ^ 4 := by
          have h1 : 4 * ((N ^ 2 : ℕ) : ℝ) * (M : ℝ) ≤ 4 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
            push_cast
            have hN_half : (1 : ℝ) ≤ (M : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
              have ha : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (M : ℝ) := by
                have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (N : ℝ)) (by norm_num : (1 : ℝ) / 2 ≤ 1)
                rw [Real.rpow_one] at this; linarith
              have hb : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
                rw [← Real.rpow_add hN_pos]; norm_num
              have := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hN_pos.le (-(1 : ℝ) / 2))
              linarith
            have := mul_le_mul_of_nonneg_left hN_half (by positivity : 0 ≤ 4 * (M : ℝ) * (N : ℝ) ^ 2)
            linarith
          have h2 : 288 * (M : ℝ) ^ 3 ≤ 288 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
            have := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ 288 * (M : ℝ) ^ 2); linarith
          have hL4 : (20 * (Real.log (M : ℝ) + 1)) ^ 4 ≤ (20 * L) ^ 4 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by linarith)]) (by linarith) 4
          exact mul_le_mul (by linarith) hL4 (by positivity) (by positivity)
        have hcomb := hsq1.trans (mul_le_mul_of_nonneg_left (hcs2.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hc2_sum (by norm_num)) hbr (by positivity) (by positivity))) (sq_nonneg _))
        have hrew : (9 * (M : ℝ)) ^ 2 * (81 * ((N : ℝ) ^ 2 * (40 * L) ^ 4) *
            (292 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) * (20 * L) ^ 4)) =
            (9 ^ 2 * 81 * 292 * 40 ^ 4 * 20 ^ 4 : ℝ) * ((M : ℝ) * (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 : ℝ) / 2) * L ^ 8 := by ring
        rw [hrew] at hcomb
        have hconst : (9 ^ 2 * 81 * 292 * 40 ^ 4 * 20 ^ 4 : ℝ) ≤ 10 ^ 24 := by norm_num
        exact hcomb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)) (by positivity))
      have hrhs_p4 : (10 ^ 6 * (M : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 8) * L ^ 2) ^ 4 =
          10 ^ 24 * ((M : ℝ) * (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 : ℝ) / 2) * L ^ 8 := by
        have hpow4 : ((N : ℝ) ^ (-(1 : ℝ) / 8)) ^ 4 = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
        calc _ = (10 ^ 6 : ℝ) ^ 4 * ((M : ℝ) * (N : ℝ)) ^ 4 * ((N : ℝ) ^ (-(1 : ℝ) / 8)) ^ 4 * L ^ 8 := by ring
          _ = _ := by rw [hpow4]; ring
      by_contra hgt; push Not at hgt
      have h4 := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ 10 ^ 6 * (M : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 8) * L ^ 2) (by norm_num : 4 ≠ 0)
      linarith
  rcases hmain with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun {M N} hM hN {U V} hU hV a b ha hb => ?_⟩
  by_cases hNM : N ≤ M
  · rw [min_eq_right hNM]; exact hbd hN hNM hU hV a b ha hb
  · push Not at hNM
    have hswap : ∑ u ∈ U, ∑ v ∈ V, a u * b v * (gQuad u (star v) : ℂ) =
        ∑ v ∈ V, ∑ u ∈ U, b v * a u * (gQuad v (star u) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun u hu => ?_))
      rw [gQuad_symm_star (hU u hu).1 (hV v hv).1]; ring
    rw [hswap, min_eq_left hNM.le]
    have h := hbd hM hNM.le hV hU b a hb ha
    have heq : C * (N : ℝ) * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((N : ℝ) * (M : ℝ)) + 2) ^ 2 =
        C * (M : ℝ) * (N : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2 := by
      rw [mul_comm (N : ℝ) (M : ℝ)]; ring
    linarith

/-! ### Section 2: Sector/Annulus Lattice Counts & Coupled Bilinear Spin Bound -/

/-- Lattice count inside a thin angular strip `|x sin γ - y cos γ| ≤ √N * Δ` of disk `x² + y² ≤ N`. -/
private lemma card_gDisk_strip_le {N : ℕ} (hN : 1 ≤ N) (γ Δ : ℝ) (hΔ : 0 ≤ Δ) :
    (((gDisk N).filter (fun z => z.norm ≤ (N : ℤ) ∧
        |(z.re : ℝ) * Real.sin γ - (z.im : ℝ) * Real.cos γ| ≤ sqrt (N : ℝ) * Δ)).card : ℝ) ≤
      12 * (N : ℝ) * Δ + 12 * sqrt (N : ℝ) := by
  set S := (gDisk N).filter (fun z => z.norm ≤ (N : ℤ) ∧
    |(z.re : ℝ) * Real.sin γ - (z.im : ℝ) * Real.cos γ| ≤ sqrt (N : ℝ) * Δ)
  have hR_le : (Nat.sqrt N : ℝ) ≤ sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le N
  have h1_le_sq : (1 : ℝ) ≤ sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hcs : Real.cos γ ^ 2 + Real.sin γ ^ 2 = 1 := Real.cos_sq_add_sin_sq γ
  have hbig : (1 / 2 : ℝ) ≤ |Real.cos γ| ∨ (1 / 2 : ℝ) ≤ |Real.sin γ| := by
    by_contra h; push Not at h
    have h1 : Real.cos γ ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos γ)]
    have h2 : Real.sin γ ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin γ)]
    linarith
  have hcard_int : ∀ (c w : ℝ), 0 ≤ w →
      ((Finset.Icc (- (Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ)).filter (fun y : ℤ => |(y : ℝ) - c| ≤ w)).card ≤
      ⌊2 * w⌋₊ + 2 := fun c w hw => by
    set L : ℤ := ⌈c - w⌉
    set U : ℤ := ⌊c + w⌋
    have hsub : (Finset.Icc (- (Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ)).filter (fun y : ℤ => |(y : ℝ) - c| ≤ w) ⊆
        Finset.Icc L U := fun y hy => by
      have hab := (Finset.mem_filter.mp hy).2; rw [abs_le] at hab
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    have hle : (U + 1 - L : ℤ) ≤ (⌊2 * w⌋₊ : ℤ) + 2 := by
      have hU : (U : ℝ) ≤ c + w := Int.floor_le _
      have hL : c - w ≤ (L : ℝ) := Int.le_ceil _
      have hfl : 2 * w < (⌊2 * w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hR : ((U + 1 - L : ℤ) : ℝ) < ((⌊2 * w⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
      have : U + 1 - L < ((⌊2 * w⌋₊ + 2 : ℕ) : ℤ) := by exact_mod_cast hR
      omega
    omega
  have hpair_count : ∀ (proj₁ proj₂ : GaussianInt → ℤ) (a b : ℝ),
      (∀ z ∈ S, proj₁ z ∈ Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ) ∧
                proj₂ z ∈ Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ)) →
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, proj₁ z₁ = proj₁ z₂ → proj₂ z₁ = proj₂ z₂ → z₁ = z₂) →
      (1 / 2 : ℝ) ≤ |b| →
      (∀ z ∈ S, |a * (proj₁ z : ℝ) - b * (proj₂ z : ℝ)| ≤ sqrt (N : ℝ) * Δ) →
      (S.card : ℝ) ≤ 12 * (N : ℝ) * Δ + 12 * sqrt (N : ℝ) := fun proj₁ proj₂ a b hmem hinj hb hstrip => by
    set R := Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ)
    have hfib : S.card = ∑ x ∈ R, (S.filter (fun z => proj₁ z = x)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := proj₁) (t := R) (fun z hz => (hmem z hz).1)]
      exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.card_eq_sum_ones])
    have hb_pos : 0 < |b| := by linarith
    have hrow : ∀ x ∈ R, ((S.filter (fun z => proj₁ z = x)).card : ℝ) ≤ 4 * sqrt (N : ℝ) * Δ + 2 := fun x _ => by
      have hsub : (S.filter (fun z => proj₁ z = x)).image proj₂ ⊆
          R.filter (fun y : ℤ => |(y : ℝ) - (a * (x : ℝ)) / b| ≤ 2 * sqrt (N : ℝ) * Δ) := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_filter.mp hz with ⟨hzS, hzx⟩
        refine Finset.mem_filter.mpr ⟨(hmem z hzS).2, ?_⟩
        have hs := hstrip z hzS; rw [hzx] at hs
        have hrew : (proj₂ z : ℝ) - a * (x : ℝ) / b = -(a * (x : ℝ) - b * (proj₂ z : ℝ)) / b := by
          have hbn : b ≠ 0 := abs_pos.mp hb_pos; field_simp [hbn]; ring
        rw [hrew, abs_div, abs_neg]
        calc |a * (x : ℝ) - b * (proj₂ z : ℝ)| / |b|
            ≤ (sqrt (N : ℝ) * Δ) / (1 / 2) := div_le_div₀ (by positivity) hs (by norm_num) hb
          _ = 2 * sqrt (N : ℝ) * Δ := by ring
      have hinj2 : Set.InjOn proj₂ (S.filter (fun z => proj₁ z = x)) := fun z₁ h1 z₂ h2 hy =>
        hinj z₁ (Finset.mem_filter.mp h1).1 z₂ (Finset.mem_filter.mp h2).1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hy
      have hc := (Finset.card_image_of_injOn hinj2).symm ▸ (Finset.card_le_card hsub).trans
        (hcard_int ((a * (x : ℝ)) / b) (2 * sqrt (N : ℝ) * Δ) (by positivity))
      have hcR : ((S.filter (fun z => proj₁ z = x)).card : ℝ) ≤ (⌊2 * (2 * sqrt (N : ℝ) * Δ)⌋₊ : ℝ) + 2 := by exact_mod_cast hc
      have hfl : (⌊2 * (2 * sqrt (N : ℝ) * Δ)⌋₊ : ℝ) ≤ 4 * sqrt (N : ℝ) * Δ :=
        (Nat.floor_le (by positivity)).trans_eq (by ring)
      linarith
    have hRcard : (R.card : ℝ) ≤ 3 * sqrt (N : ℝ) := by
      have hc : R.card = 2 * Nat.sqrt N + 1 := by rw [Int.card_Icc]; omega
      rw [hc]; push_cast; linarith
    calc (S.card : ℝ) = ∑ x ∈ R, ((S.filter (fun z => proj₁ z = x)).card : ℝ) := by rw [hfib]; push_cast; rfl
      _ ≤ ∑ _x ∈ R, (4 * sqrt (N : ℝ) * Δ + 2) := Finset.sum_le_sum hrow
      _ = (R.card : ℝ) * (4 * sqrt (N : ℝ) * Δ + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * sqrt (N : ℝ)) * (4 * sqrt (N : ℝ) * Δ + 2) := mul_le_mul_of_nonneg_right hRcard (by positivity)
      _ = 12 * (sqrt (N : ℝ) ^ 2) * Δ + 6 * sqrt (N : ℝ) := by ring
      _ ≤ 12 * (N : ℝ) * Δ + 12 * sqrt (N : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]; linarith
  have hmem_box : ∀ z ∈ S, z.re ∈ Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ) ∧
      z.im ∈ Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ) := fun z hz => by
    have h1 := (Finset.mem_filter.mp hz).1
    simp only [gDisk, Finset.mem_image, Finset.mem_product] at h1
    rcases h1 with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy⟩
  rcases hbig with hcos | hsin
  · exact hpair_count Zsqrtd.re Zsqrtd.im (Real.sin γ) (Real.cos γ) hmem_box
      (fun _ _ _ _ h1 h2 => Zsqrtd.ext h1 h2) hcos (fun z hz => by simpa [mul_comm] using (Finset.mem_filter.mp hz).2.2)
  · exact hpair_count Zsqrtd.im Zsqrtd.re (Real.cos γ) (Real.sin γ)
      (fun z hz => (hmem_box z hz).symm) (fun _ _ _ _ h1 h2 => Zsqrtd.ext h2 h1) hsin
      (fun z hz => by rw [abs_sub_comm]; simpa [mul_comm] using (Finset.mem_filter.mp hz).2.2)

set_option maxHeartbeats 400000 in
/-- Lattice count inside an annulus `A ≤ z.norm ≤ B` (`B ≤ N`): `≤ 24 * (B - A) + 24 * √N`. -/
private lemma card_gAnnulus_le {N A B : ℕ} (hN : 1 ≤ N) (hAB : A ≤ B) (hBN : B ≤ N) :
    (((gDisk N).filter (fun z => (A : ℤ) ≤ z.norm ∧ z.norm ≤ (B : ℤ))).card : ℝ) ≤
      24 * ((B - A : ℕ) : ℝ) + 24 * sqrt (N : ℝ) := by
  set S := (gDisk N).filter (fun z => (A : ℤ) ≤ z.norm ∧ z.norm ≤ (B : ℤ))
  have h1_le_sq : (1 : ℝ) ≤ sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  by_cases hB0 : B = 0
  · subst hB0
    have hle1 : S.card ≤ 1 := Finset.card_le_one.mpr (fun z₁ h1 z₂ h2 => by
      have hn1 : z₁.norm = 0 := le_antisymm (Finset.mem_filter.mp h1).2.2 (gnorm_nonneg z₁)
      have hn2 : z₂.norm = 0 := le_antisymm (Finset.mem_filter.mp h2).2.2 (gnorm_nonneg z₂)
      rw [gnorm_eq] at hn1 hn2
      have hr1 : z₁.re = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z₁.re, sq_nonneg z₁.im])
      have hi1 : z₁.im = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z₁.re, sq_nonneg z₁.im])
      have hr2 : z₂.re = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z₂.re, sq_nonneg z₂.im])
      have hi2 : z₂.im = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z₂.re, sq_nonneg z₂.im])
      exact Zsqrtd.ext (by omega) (by omega))
    have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith [show (0 : ℝ) ≤ 24 * ((0 - A : ℕ) : ℝ) by positivity]
  · have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
    have h1_le_sqB : (1 : ℝ) ≤ sqrt (B : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.pos_of_ne_zero hB0)
    have hsqB_le : sqrt (B : ℝ) ≤ sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hBN)
    have hhalf : ∀ (proj₁ proj₂ : GaussianInt → ℤ),
        (∀ z₁ ∈ S, ∀ z₂ ∈ S, proj₁ z₁ = proj₁ z₂ → proj₂ z₁ = proj₂ z₂ → z₁ = z₂) →
        (∀ z ∈ S, (proj₁ z : ℝ) ^ 2 + (proj₂ z : ℝ) ^ 2 = (z.norm : ℝ)) →
        ((S.filter (fun z => (proj₁ z : ℝ) ^ 2 ≤ (B : ℝ) / 2)).card : ℝ) ≤
          12 * ((B - A : ℕ) : ℝ) + 12 * sqrt (N : ℝ) := fun proj₁ proj₂ hinj hnsq => by
      set S' := S.filter (fun z => (proj₁ z : ℝ) ^ 2 ≤ (B : ℝ) / 2)
      set RB := Finset.Icc (-(Nat.sqrt B : ℤ)) (Nat.sqrt B : ℤ)
      have hmemB : ∀ z ∈ S', proj₁ z ∈ RB := fun z hz => by
        have h1 := (Finset.mem_filter.mp hz).2
        have hn : (proj₁ z).natAbs ≤ Nat.sqrt B := Nat.le_sqrt.mpr (by
          have hZ : (((proj₁ z).natAbs * (proj₁ z).natAbs : ℕ) : ℤ) = (proj₁ z) ^ 2 := by rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
          have hsq : (((proj₁ z).natAbs * (proj₁ z).natAbs : ℕ) : ℝ) = (proj₁ z : ℝ) ^ 2 := by
            have := congrArg (Int.cast (R := ℝ)) hZ; simpa using this
          have : (((proj₁ z).natAbs * (proj₁ z).natAbs : ℕ) : ℝ) ≤ (B : ℝ) := by linarith
          exact_mod_cast this)
        have h1abs : ((proj₁ z).natAbs : ℤ) ≤ (Nat.sqrt B : ℤ) := by exact_mod_cast hn
        exact Finset.mem_Icc.mpr (abs_le.mp (by simpa [Int.natCast_natAbs] using h1abs))
      have hfib : S'.card = ∑ x ∈ RB, (S'.filter (fun z => proj₁ z = x)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := proj₁) (t := RB) hmemB]
        exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.card_eq_sum_ones])
      have hrow : ∀ x ∈ RB, ((S'.filter (fun z => proj₁ z = x)).card : ℝ) ≤
          4 * ((B - A : ℕ) : ℝ) / sqrt (B : ℝ) + 4 := fun x _ => by
        by_cases hxB : (x : ℝ) ^ 2 ≤ (B : ℝ) / 2
        · set u_hi : ℝ := sqrt ((B : ℝ) - (x : ℝ) ^ 2)
          set u_lo : ℝ := sqrt (max 0 ((A : ℝ) - (x : ℝ) ^ 2))
          have hdiff : u_hi - u_lo ≤ 2 * ((B - A : ℕ) : ℝ) / sqrt (B : ℝ) := by
            have hhi_ge : sqrt ((B : ℝ) / 2) ≤ u_hi := Real.sqrt_le_sqrt (by linarith)
            have hsum_ge : sqrt (B : ℝ) / 2 ≤ u_hi + u_lo := by
              have hsq : (sqrt (B : ℝ) / 2) ^ 2 ≤ (sqrt ((B : ℝ) / 2)) ^ 2 := by
                rw [div_pow, Real.sq_sqrt hBpos.le, Real.sq_sqrt (by positivity)]; norm_num; linarith
              have : sqrt (B : ℝ) / 2 ≤ sqrt ((B : ℝ) / 2) := by
                nlinarith [sq_nonneg (sqrt (B : ℝ) / 2 - sqrt ((B : ℝ) / 2)), Real.sqrt_nonneg (B : ℝ), Real.sqrt_nonneg ((B : ℝ) / 2)]
              linarith [Real.sqrt_nonneg (max 0 ((A : ℝ) - (x : ℝ) ^ 2))]
            have hdiff_sq : u_hi ^ 2 - u_lo ^ 2 ≤ ((B - A : ℕ) : ℝ) := by
              rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (le_max_left _ _), Nat.cast_sub hAB]
              linarith [le_max_right (0 : ℝ) ((A : ℝ) - (x : ℝ) ^ 2)]
            have hpos_sum : 0 < u_hi + u_lo := lt_of_lt_of_le (by positivity) hsum_ge
            have h1 : u_hi - u_lo ≤ ((B - A : ℕ) : ℝ) / (u_hi + u_lo) := (le_div_iff₀ hpos_sum).mpr (by linarith)
            exact h1.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hsum_ge).trans_eq (by ring))
          have hsub : (S'.filter (fun z => proj₁ z = x)).image proj₂ ⊆
              Finset.Icc ⌈u_lo⌉ ⌊u_hi⌋ ∪ Finset.Icc (-⌊u_hi⌋) (-⌈u_lo⌉) := fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
            rcases Finset.mem_filter.mp hz with ⟨hzS', hzx⟩
            have hzS := (Finset.mem_filter.mp hzS').1
            have hnorm := hnsq z hzS; rw [hzx] at hnorm
            have hA : (A : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hzS).2.1
            have hB : (z.norm : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hzS).2.2
            have hy_hi : |(proj₂ z : ℝ)| ≤ u_hi := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
            have hy_lo : u_lo ≤ |(proj₂ z : ℝ)| := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (max_le (sq_nonneg _) (by linarith))
            by_cases hy0 : 0 ≤ proj₂ z
            · refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ?_)
              have hab : |(proj₂ z : ℝ)| = (proj₂ z : ℝ) := abs_of_nonneg (by exact_mod_cast hy0)
              rw [hab] at hy_hi hy_lo; exact ⟨Int.ceil_le.mpr hy_lo, Int.le_floor.mpr hy_hi⟩
            · refine Finset.mem_union_right _ (Finset.mem_Icc.mpr ?_)
              have hyneg : proj₂ z < 0 := not_le.mp hy0
              have hab : |(proj₂ z : ℝ)| = -(proj₂ z : ℝ) := abs_of_neg (by exact_mod_cast hyneg)
              rw [hab] at hy_hi hy_lo
              exact ⟨neg_le.mp (Int.le_floor.mpr hy_hi), le_neg.mpr (Int.ceil_le.mpr hy_lo)⟩
          have hinj2 : Set.InjOn proj₂ (S'.filter (fun z => proj₁ z = x)) := fun z₁ h1 z₂ h2 hy =>
            hinj z₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
              z₂ (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
              ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hy
          have hcard_le : (S'.filter (fun z => proj₁ z = x)).card ≤ 2 * (⌊u_hi⌋ + 1 - ⌈u_lo⌉).toNat := by
            rw [← Finset.card_image_of_injOn hinj2]
            refine (Finset.card_le_card hsub).trans (Finset.card_union_le _ _ |>.trans ?_)
            rw [Int.card_Icc, Int.card_Icc]
            have : (-⌈u_lo⌉ + 1 - -⌊u_hi⌋) = ⌊u_hi⌋ + 1 - ⌈u_lo⌉ := by ring
            rw [this, ← two_mul]
          have htoNat : ((⌊u_hi⌋ + 1 - ⌈u_lo⌉).toNat : ℝ) ≤ u_hi - u_lo + 2 := by
            by_cases hnn : 0 ≤ ⌊u_hi⌋ + 1 - ⌈u_lo⌉
            · have h1 : ((⌊u_hi⌋ + 1 - ⌈u_lo⌉).toNat : ℤ) = ⌊u_hi⌋ + 1 - ⌈u_lo⌉ := Int.toNat_of_nonneg hnn
              have h2 : ((⌊u_hi⌋ + 1 - ⌈u_lo⌉).toNat : ℝ) = (⌊u_hi⌋ : ℝ) + 1 - (⌈u_lo⌉ : ℝ) := by exact_mod_cast h1
              linarith [Int.floor_le u_hi, Int.le_ceil u_lo]
            · rw [Int.toNat_of_nonpos (not_le.mp hnn).le]; push_cast
              have : u_lo ≤ u_hi := Real.sqrt_le_sqrt (max_le (by linarith) (by linarith [show (A : ℝ) ≤ (B : ℝ) by exact_mod_cast hAB]))
              linarith
          have hcR : ((S'.filter (fun z => proj₁ z = x)).card : ℝ) ≤ 2 * ((⌊u_hi⌋ + 1 - ⌈u_lo⌉).toNat : ℝ) := by exact_mod_cast hcard_le
          have h2d : 2 * (u_hi - u_lo) ≤ 4 * ((B - A : ℕ) : ℝ) / sqrt (B : ℝ) :=
            (mul_le_mul_of_nonneg_left hdiff zero_le_two).trans_eq (by ring)
          linarith
        · have hemp : S'.filter (fun z => proj₁ z = x) = ∅ := Finset.filter_eq_empty_iff.mpr (fun z hz hzx =>
            hxB (hzx ▸ (Finset.mem_filter.mp hz).2))
          rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      have hRBcard : (RB.card : ℝ) ≤ 3 * sqrt (B : ℝ) := by
        have hc : RB.card = 2 * Nat.sqrt B + 1 := by
          rw [Int.card_Icc]
          have : (Nat.sqrt B : ℤ) + 1 - -(Nat.sqrt B : ℤ) = ((2 * Nat.sqrt B + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        have hsq : (Nat.sqrt B : ℝ) ≤ sqrt (B : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le B
        rw [hc]; push_cast; linarith
      calc (S'.card : ℝ) = ∑ x ∈ RB, ((S'.filter (fun z => proj₁ z = x)).card : ℝ) := by rw [hfib]; push_cast; rfl
        _ ≤ ∑ _x ∈ RB, (4 * ((B - A : ℕ) : ℝ) / sqrt (B : ℝ) + 4) := Finset.sum_le_sum hrow
        _ = (RB.card : ℝ) * (4 * ((B - A : ℕ) : ℝ) / sqrt (B : ℝ) + 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * sqrt (B : ℝ)) * (4 * ((B - A : ℕ) : ℝ) / sqrt (B : ℝ) + 4) := mul_le_mul_of_nonneg_right hRBcard (by positivity)
        _ = 12 * ((B - A : ℕ) : ℝ) + 12 * sqrt (B : ℝ) := by field_simp [(Real.sqrt_pos.mpr hBpos).ne']; ring
        _ ≤ 12 * ((B - A : ℕ) : ℝ) + 12 * sqrt (N : ℝ) := by linarith
    have hcover : S ⊆ S.filter (fun z => (z.re : ℝ) ^ 2 ≤ (B : ℝ) / 2) ∪
        S.filter (fun z => (z.im : ℝ) ^ 2 ≤ (B : ℝ) / 2) := fun z hz => by
      have hB : (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 ≤ (B : ℝ) := by
        have h1 : (z.norm : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hz).2.2
        rw [gnorm_eq] at h1; exact_mod_cast h1
      by_cases hre : (z.re : ℝ) ^ 2 ≤ (B : ℝ) / 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hre⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, by linarith⟩)
    have hcard_u : (S.card : ℝ) ≤ ((S.filter (fun z => (z.re : ℝ) ^ 2 ≤ (B : ℝ) / 2)).card : ℝ) +
        ((S.filter (fun z => (z.im : ℝ) ^ 2 ≤ (B : ℝ) / 2)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h1 := hhalf Zsqrtd.re Zsqrtd.im (fun _ _ _ _ h1 h2 => Zsqrtd.ext h1 h2)
      (fun z _ => by rw [gnorm_eq]; push_cast; rfl)
    have h2 := hhalf Zsqrtd.im Zsqrtd.re (fun _ _ _ _ h1 h2 => Zsqrtd.ext h2 h1)
      (fun z _ => by rw [gnorm_eq]; push_cast; ring)
    linarith

noncomputable def wrapPi (t : ℝ) : ℝ :=
  if pi < t then t - 2 * pi else if t ≤ -pi then t + 2 * pi else t

lemma gToComplex_mul (u v : GaussianInt) :
    gToComplex (u * v) = gToComplex u * gToComplex v := by
  apply Complex.ext
  · simp [gToComplex]; ring
  · simp [gToComplex]

lemma gToComplex_ne_zero {z : GaussianInt} (hz : z ≠ 0) : gToComplex z ≠ 0 := fun h0 =>
  hz (Zsqrtd.ext
    (by have := congrArg Complex.re h0; simp only [gToComplex, Complex.zero_re] at this; exact_mod_cast this)
    (by have := congrArg Complex.im h0; simp only [gToComplex, Complex.zero_im] at this; exact_mod_cast this))

lemma arg_mul_eq_wrapPi {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Complex.arg (x * y) = wrapPi (Complex.arg x + Complex.arg y) := by
  have hx1 := Complex.neg_pi_lt_arg x; have hx2 := Complex.arg_le_pi x
  have hy1 := Complex.neg_pi_lt_arg y; have hy2 := Complex.arg_le_pi y
  have hmem : -pi < wrapPi (Complex.arg x + Complex.arg y) ∧ wrapPi (Complex.arg x + Complex.arg y) ≤ pi := by
    unfold wrapPi; split_ifs <;> constructor <;> linarith
  have hang : ((Complex.arg (x * y) : ℝ) : Real.Angle) = ((wrapPi (Complex.arg x + Complex.arg y) : ℝ) : Real.Angle) := by
    rw [Complex.arg_mul_coe_angle hx hy]
    unfold wrapPi; split_ifs
    · rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero, Real.Angle.coe_add]
    · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, Real.Angle.coe_add]
    · rw [Real.Angle.coe_add]
  have h1 := Real.Angle.toReal_coe_eq_self_iff.mpr ⟨Complex.neg_pi_lt_arg (x * y), Complex.arg_le_pi (x * y)⟩
  have h2 := Real.Angle.toReal_coe_eq_self_iff.mpr hmem
  rw [← h1, hang, h2]

private lemma sin_sub_arg_eq_cross (v : GaussianInt) (γ : ℝ) :
    ‖gToComplex v‖ * |Real.sin (Complex.arg (gToComplex v) - γ)| =
      |(v.re : ℝ) * Real.sin γ - (v.im : ℝ) * Real.cos γ| := by
  have hcos : (v.re : ℝ) = ‖gToComplex v‖ * Real.cos (Complex.arg (gToComplex v)) := by
    simp [gToComplex]
  have hsin : (v.im : ℝ) = ‖gToComplex v‖ * Real.sin (Complex.arg (gToComplex v)) := by
    simp [gToComplex]
  rw [hcos, hsin, Real.sin_sub]
  have hrew : ‖gToComplex v‖ * Real.cos (Complex.arg (gToComplex v)) * Real.sin γ -
      ‖gToComplex v‖ * Real.sin (Complex.arg (gToComplex v)) * Real.cos γ =
      -(‖gToComplex v‖ * (Real.sin (Complex.arg (gToComplex v)) * Real.cos γ -
        Real.cos (Complex.arg (gToComplex v)) * Real.sin γ)) := by ring
  rw [hrew, abs_neg, abs_mul, abs_of_nonneg (norm_nonneg _)]

/-- If `|t₁ - t₂| ≤ Δ` and `wrapPi t₁ ∈ [θ₁, θ₂]` disagrees with `wrapPi t₂ ∈ [θ₁, θ₂]`,
then `t₂` is within `Δ` (mod `2π`) of one of `{θ₁, θ₂, pi}`. -/
private lemma wrapPi_mem_diff_imp_sin_le {t₁ t₂ θ₁ θ₂ Δ : ℝ} (_hΔ : 0 ≤ Δ) (hdist : |t₁ - t₂| ≤ Δ)
    (_h1 : -2 * pi < t₁ ∧ t₁ ≤ 2 * pi) (_h2 : -2 * pi < t₂ ∧ t₂ ≤ 2 * pi)
    (hdiff : (θ₁ ≤ wrapPi t₁ ∧ wrapPi t₁ ≤ θ₂) ≠ (θ₁ ≤ wrapPi t₂ ∧ wrapPi t₂ ≤ θ₂)) :
    |Real.sin (t₂ - θ₁)| ≤ Δ ∨ |Real.sin (t₂ - θ₂)| ≤ Δ ∨ |Real.sin (t₂ - pi)| ≤ Δ := by
  by_cases hwrap : (pi < t₁) ≠ (pi < t₂) ∨ (t₁ ≤ -pi) ≠ (t₂ ≤ -pi)
  · right; right
    rcases hwrap with hgt | hle
    · have hbd : |t₂ - pi| ≤ Δ := by
        rw [abs_le] at hdist ⊢
        by_cases hp1 : pi < t₁
        · have hp2 : ¬ pi < t₂ := fun h => hgt (by simp [hp1, h])
          constructor <;> linarith
        · have hp2 : pi < t₂ := by by_contra h; exact hgt (by simp [hp1, h])
          constructor <;> linarith
      exact Real.abs_sin_le_abs.trans hbd
    · have hbd : |t₂ + pi| ≤ Δ := by
        rw [abs_le] at hdist ⊢
        by_cases hp1 : t₁ ≤ -pi
        · have hp2 : ¬ t₂ ≤ -pi := fun h => hle (by simp [hp1, h])
          constructor <;> linarith
        · have hp2 : t₂ ≤ -pi := by by_contra h; exact hle (by simp [hp1, h])
          constructor <;> linarith
      have hsin : |Real.sin (t₂ - pi)| = |Real.sin (t₂ + pi)| := by
        rw [show t₂ - pi = (t₂ + pi) - 2 * pi by ring, Real.sin_sub_two_pi]
      rw [hsin]; exact Real.abs_sin_le_abs.trans hbd
  · push Not at hwrap
    have hshift : ∃ k : ℤ, wrapPi t₁ = t₁ + (k : ℝ) * (2 * pi) ∧ wrapPi t₂ = t₂ + (k : ℝ) * (2 * pi) := by
      unfold wrapPi
      by_cases hp : pi < t₁
      · have hp2 : pi < t₂ := hwrap.1 ▸ hp
        exact ⟨-1, by simp [hp]; ring, by simp [hp2]; ring⟩
      · have hp2 : ¬ pi < t₂ := fun h => hp (hwrap.1 ▸ h)
        by_cases hm : t₁ ≤ -pi
        · have hm2 : t₂ ≤ -pi := hwrap.2 ▸ hm
          exact ⟨1, by simp [hp, hm], by simp [hp2, hm2]⟩
        · have hm2 : ¬ t₂ ≤ -pi := fun h => hm (hwrap.2 ▸ h)
          exact ⟨0, by simp [hp, hm], by simp [hp2, hm2]⟩
    rcases hshift with ⟨k, hk1, hk2⟩
    have hwdist : |wrapPi t₁ - wrapPi t₂| ≤ Δ := by
      rw [hk1, hk2, show t₁ + (k : ℝ) * (2 * pi) - (t₂ + (k : ℝ) * (2 * pi)) = t₁ - t₂ by ring]; exact hdist
    have hsin_k : ∀ c : ℝ, |Real.sin (t₂ - c)| = |Real.sin (wrapPi t₂ - c)| := fun c => by
      rw [hk2, show t₂ + (k : ℝ) * (2 * pi) - c = (t₂ - c) + (k : ℝ) * (2 * pi) by ring,
          Real.sin_add_int_mul_two_pi]
    have hor : |wrapPi t₂ - θ₁| ≤ Δ ∨ |wrapPi t₂ - θ₂| ≤ Δ := by
      rw [abs_le] at hwdist
      by_cases hA : θ₁ ≤ wrapPi t₁ ∧ wrapPi t₁ ≤ θ₂
      · have hB : ¬ (θ₁ ≤ wrapPi t₂ ∧ wrapPi t₂ ≤ θ₂) := fun h => hdiff (by simp [hA, h])
        by_cases hlo : wrapPi t₂ < θ₁
        · left; rw [abs_le]; constructor <;> linarith
        · right; push Not at hlo; have hhi : θ₂ < wrapPi t₂ := by by_contra h; exact hB ⟨hlo, le_of_not_gt h⟩
          rw [abs_le]; constructor <;> linarith
      · have hB : θ₁ ≤ wrapPi t₂ ∧ wrapPi t₂ ≤ θ₂ := by by_contra h; exact hdiff (by simp [hA, h])
        by_cases hlo : wrapPi t₁ < θ₁
        · left; rw [abs_le]; constructor <;> linarith
        · right; push Not at hlo; have hhi : θ₂ < wrapPi t₁ := by by_contra h; exact hA ⟨hlo, le_of_not_gt h⟩
          rw [abs_le]; constructor <;> linarith
    rcases hor with hθ1 | hθ2
    · left; rw [hsin_k]; exact Real.abs_sin_le_abs.trans hθ1
    · right; left; rw [hsin_k]; exact Real.abs_sin_le_abs.trans hθ2

set_option maxHeartbeats 800000 in
/-- Coupled bilinear `gQuad` bound with `u`-dependent norm window `[L_fn u, R_fn u]`,
congruence `(Q, a₀, b₀)` on `u * v`, and angular sector `arg (u * v) ∈ [θ₁, θ₂]`. -/
lemma bilinear_gQuad_congr_sector_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M N Q K_rad K_ang : ℕ} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ}
        {U V : Finset GaussianInt} {L_fn R_fn : GaussianInt → ℕ} {a b : GaussianInt → ℂ},
        2 ≤ M → 2 ≤ N → 1 ≤ Q → 1 ≤ K_rad → 1 ≤ K_ang →
        (∀ u ∈ U, IsPrimary u ∧ u.norm ≤ (M : ℤ)) →
        (∀ v ∈ V, IsPrimary v ∧ v.norm ≤ (N : ℤ)) →
        (∀ u ∈ U, ‖a u‖ ≤ 1) → (∀ v ∈ V, ‖b v‖ ≤ 1) →
        ‖∑ u ∈ U, ∑ v ∈ V,
          if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
             (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
             θ₁ ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ θ₂
          then a u * b v * (gQuad u (star v) : ℂ) else 0‖ ≤
          C * ((M : ℝ) * (N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) +
               (M : ℝ) * sqrt (N : ℝ) +
               (Q : ℝ) ^ 4 * (K_rad : ℝ) * (K_ang : ℝ) * (M : ℝ) * (N : ℝ) *
                 ((min M N : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2) := by
  obtain ⟨C₀, hC₀, hbil⟩ := bilinear_gQuad_bound
  refine ⟨max C₀ 100000, by positivity, fun {M N Q K_rad K_ang a₀ b₀ θ₁ θ₂ U V L_fn R_fn a b}
      hM hN hQ hKr hKa hU hV ha hb => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hU_card : (U.card : ℝ) ≤ 9 * (M : ℝ) := card_primary_le_nine_mul hM1 hU
  have hV_disk : ∀ v ∈ V, v ∈ gDisk N := fun v hv => by
    have hle := (hV v hv).2; rw [gnorm_eq] at hle
    have hre : v.re.natAbs ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      have hsq : ((v.re.natAbs * v.re.natAbs : ℕ) : ℤ) = v.re ^ 2 := by rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
      have : ((v.re.natAbs * v.re.natAbs : ℕ) : ℤ) ≤ (N : ℤ) := by nlinarith [sq_nonneg v.im]
      exact_mod_cast this)
    have him : v.im.natAbs ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      have hsq : ((v.im.natAbs * v.im.natAbs : ℕ) : ℤ) = v.im ^ 2 := by rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
      have : ((v.im.natAbs * v.im.natAbs : ℕ) : ℤ) ≤ (N : ℤ) := by nlinarith [sq_nonneg v.re]
      exact_mod_cast this)
    simp only [gDisk, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    exact ⟨(v.re, v.im), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by cases v; rfl⟩
  set h : ℕ := N / K_rad + 1
  have hh_pos : 1 ≤ h := Nat.succ_pos _
  set Δ : ℝ := 2 * pi / (K_ang : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  let radIdx : GaussianInt → ℕ := fun v => min (K_rad - 1) (v.norm.toNat / h)
  let angIdx : GaussianInt → ℕ := fun u => min (K_ang - 1) ⌊(Complex.arg (gToComplex u) + pi) / Δ⌋₊
  let φ : ℕ → ℝ := fun k => -pi + ((k : ℝ) + 1 / 2) * Δ
  have hang_dist : ∀ u ∈ U, |Complex.arg (gToComplex u) - φ (angIdx u)| ≤ Δ := fun u _ => by
    set t : ℝ := Complex.arg (gToComplex u) + pi
    have ht0 : 0 ≤ t := by linarith [Complex.neg_pi_lt_arg (gToComplex u)]
    have ht2 : t ≤ 2 * pi := by linarith [Complex.arg_le_pi (gToComplex u)]
    have hdiv_le : t / Δ ≤ (K_ang : ℝ) := by
      dsimp only [Δ]; rw [div_div_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * pi)]
      nlinarith [Real.pi_pos]
    set j : ℕ := ⌊t / Δ⌋₊
    have hj_lo : (j : ℝ) ≤ t / Δ := Nat.floor_le (div_nonneg ht0 hΔ_pos.le)
    have hj_hi : t / Δ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hidx : |t / Δ - ((angIdx u : ℝ) + 1 / 2)| ≤ 1 := by
      have hang_eq : angIdx u = min (K_ang - 1) j := rfl
      rw [hang_eq]
      by_cases hlt : j ≤ K_ang - 1
      · rw [min_eq_right hlt, abs_le]; constructor <;> linarith
      · rw [min_eq_left (by omega)]
        have hj_ge : (K_ang : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show K_ang ≤ j by omega)
        have hK1 : ((K_ang - 1 : ℕ) : ℝ) = (K_ang : ℝ) - 1 := Nat.cast_sub hKa
        rw [hK1, abs_le]; constructor <;> linarith
    have hrew : Complex.arg (gToComplex u) - φ (angIdx u) = (t / Δ - ((angIdx u : ℝ) + 1 / 2)) * Δ := by
      dsimp only [t, φ]; field_simp [hΔ_pos.ne']; ring
    rw [hrew, abs_mul, abs_of_pos hΔ_pos]
    exact (mul_le_mul_of_nonneg_right hidx hΔ_pos.le).trans_eq (one_mul _)
  -- Decoupled indicator: `radIn u r` holds when bin `r` lies strictly inside `[L_fn u, R_fn u]`,
  -- and `angIn k v` holds when `wrapPi (φ k + arg v) ∈ [θ₁, θ₂]`.
  let P_true : GaussianInt → GaussianInt → Prop := fun u v =>
    (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
    (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
    θ₁ ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ θ₂
  let P_dec : GaussianInt → GaussianInt → Prop := fun u v =>
    (L_fn u : ℤ) ≤ ((radIdx v * h : ℕ) : ℤ) ∧ (((radIdx v + 1) * h - 1 : ℕ) : ℤ) ≤ (R_fn u : ℤ) ∧
    (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
    θ₁ ≤ wrapPi (φ (angIdx u) + Complex.arg (gToComplex v)) ∧
    wrapPi (φ (angIdx u) + Complex.arg (gToComplex v)) ≤ θ₂
  -- Step 1: Bound the boundary difference `‖∑ P_true - ∑ P_dec‖`!
  have hbd_diff : ‖(∑ u ∈ U, ∑ v ∈ V, if P_true u v then a u * b v * (gQuad u (star v) : ℂ) else 0) -
      (∑ u ∈ U, ∑ v ∈ V, if P_dec u v then a u * b v * (gQuad u (star v) : ℂ) else 0)‖ ≤
      40000 * ((M : ℝ) * (N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) + (M : ℝ) * sqrt (N : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hrow_diff : ∀ u ∈ U,
        ‖(∑ v ∈ V, if P_true u v then a u * b v * (gQuad u (star v) : ℂ) else 0) -
         (∑ v ∈ V, if P_dec u v then a u * b v * (gQuad u (star v) : ℂ) else 0)‖ ≤
        4000 * ((N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) + sqrt (N : ℝ)) := fun u hu => by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hne_u := gToComplex_ne_zero (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hU u hu).1))
      -- Every `v ∈ V` where `P_true u v ≠ P_dec u v` lies in EITHER 2 radial boundary annuli OR 3 angular strips!
      set A_lo := min N ((L_fn u / h) * h)
      set B_lo := min N ((L_fn u / h + 1) * h)
      set A_hi := min N ((R_fn u / h) * h)
      set B_hi := min N ((R_fn u / h + 1) * h)
      set E_rad1 := (gDisk N).filter (fun v => (A_lo : ℤ) ≤ v.norm ∧ v.norm ≤ (B_lo : ℤ))
      set E_rad2 := (gDisk N).filter (fun v => (A_hi : ℤ) ≤ v.norm ∧ v.norm ≤ (B_hi : ℤ))
      set k := angIdx u
      set E_ang1 := (gDisk N).filter (fun v => v.norm ≤ (N : ℤ) ∧ |(v.re : ℝ) * Real.sin (θ₁ - φ k) - (v.im : ℝ) * Real.cos (θ₁ - φ k)| ≤ sqrt (N : ℝ) * Δ)
      set E_ang2 := (gDisk N).filter (fun v => v.norm ≤ (N : ℤ) ∧ |(v.re : ℝ) * Real.sin (θ₂ - φ k) - (v.im : ℝ) * Real.cos (θ₂ - φ k)| ≤ sqrt (N : ℝ) * Δ)
      set E_ang3 := (gDisk N).filter (fun v => v.norm ≤ (N : ℤ) ∧ |(v.re : ℝ) * Real.sin (pi - φ k) - (v.im : ℝ) * Real.cos (pi - φ k)| ≤ sqrt (N : ℝ) * Δ)
      set E := E_rad1 ∪ E_rad2 ∪ E_ang1 ∪ E_ang2 ∪ E_ang3
      have hterm_le : ∀ v ∈ V,
          ‖(if P_true u v then a u * b v * (gQuad u (star v) : ℂ) else 0) -
           (if P_dec u v then a u * b v * (gQuad u (star v) : ℂ) else 0)‖ ≤ if v ∈ E then (1 : ℝ) else 0 := fun v hv => by
        by_cases hsame : P_true u v ↔ P_dec u v
        · simp only [hsame, sub_self, norm_zero]; split_ifs <;> norm_num
        · have hvE : v ∈ E := by
            have hvD := hV_disk v hv
            have hvn_nn : 0 ≤ v.norm := gnorm_nonneg v
            have hvn_le : v.norm ≤ (N : ℤ) := (hV v hv).2
            have hv_nat : v.norm.toNat ≤ N := by omega
            have hidx_eq : radIdx v = v.norm.toNat / h := by
              have hN_lt : N < K_rad * h := by
                have hdm := Nat.div_add_mod N K_rad
                have hlt := Nat.mod_lt N (by omega : 0 < K_rad)
                have hexp : K_rad * h = K_rad * (N / K_rad) + K_rad := by dsimp only [h]; ring
                omega
              have hlt_v : v.norm.toNat < K_rad * h := lt_of_le_of_lt hv_nat hN_lt
              exact min_eq_right (Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (by rwa [mul_comm])))
            have hv_bin : (radIdx v * h : ℤ) ≤ v.norm ∧ v.norm ≤ (((radIdx v + 1) * h - 1 : ℕ) : ℤ) := by
              rw [hidx_eq]
              have hdm := Nat.div_add_mod v.norm.toNat h
              have hlt := Nat.mod_lt v.norm.toNat (by omega : 0 < h)
              have hcast : (v.norm.toNat : ℤ) = v.norm := Int.toNat_of_nonneg hvn_nn
              have hmul1 : v.norm.toNat / h * h = h * (v.norm.toNat / h) := mul_comm _ _
              have hmul2 : (v.norm.toNat / h + 1) * h = h * (v.norm.toNat / h) + h := by ring
              have hlo_n : v.norm.toNat / h * h ≤ v.norm.toNat := by omega
              have hhi_n : v.norm.toNat ≤ (v.norm.toNat / h + 1) * h - 1 := by omega
              exact ⟨by omega, by omega⟩
            by_cases hrad_same : ((L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ)) ↔
                ((L_fn u : ℤ) ≤ ((radIdx v * h : ℕ) : ℤ) ∧ (((radIdx v + 1) * h - 1 : ℕ) : ℤ) ≤ (R_fn u : ℤ))
            · have hang_diff : (θ₁ ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ θ₂) ≠
                  (θ₁ ≤ wrapPi (φ k + Complex.arg (gToComplex v)) ∧ wrapPi (φ k + Complex.arg (gToComplex v)) ≤ θ₂) := by
                intro heq; apply hsame
                have hiff : (θ₁ ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ θ₂) ↔
                    (θ₁ ≤ wrapPi (φ k + Complex.arg (gToComplex v)) ∧ wrapPi (φ k + Complex.arg (gToComplex v)) ≤ θ₂) :=
                  iff_of_eq heq
                exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
                  ⟨(hrad_same.mp ⟨h1, h2⟩).1, (hrad_same.mp ⟨h1, h2⟩).2, h3, h4, (hiff.mp ⟨h5, h6⟩).1, (hiff.mp ⟨h5, h6⟩).2⟩,
                  fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
                  ⟨(hrad_same.mpr ⟨h1, h2⟩).1, (hrad_same.mpr ⟨h1, h2⟩).2, h3, h4, (hiff.mpr ⟨h5, h6⟩).1, (hiff.mpr ⟨h5, h6⟩).2⟩⟩
              have hne_v := gToComplex_ne_zero (ne_zero_of_odd_norm (odd_norm_of_isPrimary (hV v hv).1))
              rw [gToComplex_mul, arg_mul_eq_wrapPi hne_u hne_v] at hang_diff
              have hdist : |(Complex.arg (gToComplex u) + Complex.arg (gToComplex v)) -
                  (φ k + Complex.arg (gToComplex v))| ≤ Δ := by
                simpa [add_sub_add_right_eq_sub] using hang_dist u hu
              have hφ_range : -pi < φ k ∧ φ k ≤ pi := by
                have hk_nat : k ≤ K_ang - 1 := min_le_left _ _
                have hk_le : (k : ℝ) ≤ (K_ang : ℝ) - 1 := by
                  have hsub : ((K_ang - 1 : ℕ) : ℝ) = (K_ang : ℝ) - 1 := Nat.cast_sub hKa
                  have : (k : ℝ) ≤ ((K_ang - 1 : ℕ) : ℝ) := by exact_mod_cast hk_nat
                  linarith
                have hK_pos : (0 : ℝ) < (K_ang : ℝ) := Nat.cast_pos.mpr hKa
                dsimp only [φ]
                constructor
                · have h1 : (0 : ℝ) < ((k : ℝ) + 1 / 2) * Δ := by positivity
                  linarith
                · have h1 : ((k : ℝ) + 1 / 2) * Δ ≤ ((K_ang : ℝ) - 1 / 2) * Δ :=
                    mul_le_mul_of_nonneg_right (by linarith) hΔ_pos.le
                  have h2 : ((K_ang : ℝ) - 1 / 2) * Δ ≤ 2 * pi := by
                    dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ hK_pos]; nlinarith [Real.pi_pos]
                  linarith
              have hsin := wrapPi_mem_diff_imp_sin_le hΔ_pos.le hdist
                ⟨by linarith [Complex.neg_pi_lt_arg (gToComplex u), Complex.neg_pi_lt_arg (gToComplex v)],
                 by linarith [Complex.arg_le_pi (gToComplex u), Complex.arg_le_pi (gToComplex v)]⟩
                ⟨by linarith [hφ_range.1, Complex.neg_pi_lt_arg (gToComplex v)],
                 by linarith [hφ_range.2, Complex.arg_le_pi (gToComplex v)]⟩ hang_diff
              have hnorm_v : ‖gToComplex v‖ ≤ sqrt (N : ℝ) := by
                have hnsq : ‖gToComplex v‖ ^ 2 = (v.norm : ℝ) := by
                  rw [Complex.sq_norm, Complex.normSq_apply, gnorm_eq]; simp [gToComplex, sq]
                rw [← Real.sqrt_sq (norm_nonneg _), hnsq]; exact Real.sqrt_le_sqrt (by exact_mod_cast hvn_le)
              have hcross_le : ∀ c : ℝ, |Real.sin (φ k + Complex.arg (gToComplex v) - c)| ≤ Δ →
                  |(v.re : ℝ) * Real.sin (c - φ k) - (v.im : ℝ) * Real.cos (c - φ k)| ≤ sqrt (N : ℝ) * Δ := fun c hc => by
                rw [← sin_sub_arg_eq_cross, show Complex.arg (gToComplex v) - (c - φ k) = φ k + Complex.arg (gToComplex v) - c by ring]
                exact mul_le_mul hnorm_v hc (abs_nonneg _) (Real.sqrt_nonneg _)
              rcases hsin with h1 | h2 | h3
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hvD, hvn_le, hcross_le θ₁ h1⟩)))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hvD, hvn_le, hcross_le θ₂ h2⟩))
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hvD, hvn_le, hcross_le pi h3⟩)
            · have h1 : (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) := by
                by_contra hnot
                have h2 : ¬ ((L_fn u : ℤ) ≤ ((radIdx v * h : ℕ) : ℤ) ∧ (((radIdx v + 1) * h - 1 : ℕ) : ℤ) ≤ (R_fn u : ℤ)) :=
                  fun ⟨hl, hr⟩ => hnot ⟨by omega, by omega⟩
                exact hrad_same ⟨fun h => absurd h hnot, fun h => absurd h h2⟩
              have h2 : ¬ ((L_fn u : ℤ) ≤ ((radIdx v * h : ℕ) : ℤ) ∧ (((radIdx v + 1) * h - 1 : ℕ) : ℤ) ≤ (R_fn u : ℤ)) :=
                fun h => hrad_same ⟨fun _ => h, fun _ => h1⟩
              have hcast : (v.norm.toNat : ℤ) = v.norm := Int.toNat_of_nonneg hvn_nn
              by_cases hlo : (radIdx v * h : ℕ) < L_fn u
              · have hq_eq : v.norm.toNat / h = L_fn u / h := by
                  have hge : L_fn u / h ≤ v.norm.toNat / h := Nat.div_le_div_right (by omega)
                  have hle : v.norm.toNat / h ≤ L_fn u / h := by
                    by_contra hgt; push Not at hgt
                    have hm : (L_fn u / h + 1) * h ≤ (v.norm.toNat / h) * h := Nat.mul_le_mul_right h hgt
                    have hdm := Nat.div_add_mod (L_fn u) h; have hlt := Nat.mod_lt (L_fn u) (by omega : 0 < h)
                    have hexp : (L_fn u / h + 1) * h = h * (L_fn u / h) + h := by ring
                    rw [hidx_eq] at hlo; omega
                  omega
                have hv_in : v ∈ E_rad1 := Finset.mem_filter.mpr ⟨hvD, by
                  have hdm := Nat.div_add_mod v.norm.toNat h; have hlt := Nat.mod_lt v.norm.toNat (by omega : 0 < h)
                  rw [hq_eq] at hdm; dsimp only [A_lo, B_lo]
                  have hexp1 : (L_fn u / h) * h = h * (L_fn u / h) := mul_comm _ _
                  have hexp2 : (L_fn u / h + 1) * h = h * (L_fn u / h) + h := by ring
                  constructor
                  · have : min N ((L_fn u / h) * h) ≤ v.norm.toNat := (min_le_right _ _).trans (by omega)
                    omega
                  · have : v.norm.toNat ≤ min N ((L_fn u / h + 1) * h) := le_min hv_nat (by omega)
                    omega⟩
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv_in)))
              · have hhi : R_fn u < (radIdx v + 1) * h - 1 := by
                  push Not at hlo; by_contra hle; push Not at hle; exact h2 ⟨by exact_mod_cast hlo, by exact_mod_cast hle⟩
                have hq_eq : v.norm.toNat / h = R_fn u / h := by
                  have hle : v.norm.toNat / h ≤ R_fn u / h := Nat.div_le_div_right (by omega)
                  have hge : R_fn u / h ≤ v.norm.toNat / h := by
                    by_contra hlt; push Not at hlt
                    have hm : (v.norm.toNat / h + 1) * h ≤ (R_fn u / h) * h := Nat.mul_le_mul_right h hlt
                    have hdm := Nat.div_add_mod (R_fn u) h
                    have hexp : (R_fn u / h) * h = h * (R_fn u / h) := mul_comm _ _
                    rw [hidx_eq] at hhi; omega
                  omega
                have hv_in : v ∈ E_rad2 := Finset.mem_filter.mpr ⟨hvD, by
                  have hdm := Nat.div_add_mod v.norm.toNat h; have hlt := Nat.mod_lt v.norm.toNat (by omega : 0 < h)
                  rw [hq_eq] at hdm; dsimp only [A_hi, B_hi]
                  have hexp1 : (R_fn u / h) * h = h * (R_fn u / h) := mul_comm _ _
                  have hexp2 : (R_fn u / h + 1) * h = h * (R_fn u / h) + h := by ring
                  constructor
                  · have : min N ((R_fn u / h) * h) ≤ v.norm.toNat := (min_le_right _ _).trans (by omega)
                    omega
                  · have : v.norm.toNat ≤ min N ((R_fn u / h + 1) * h) := le_min hv_nat (by omega)
                    omega⟩
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv_in)))
          simp only [hvE, ↓reduceIte]
          have h1 : ‖a u * b v * (gQuad u (star v) : ℂ)‖ ≤ 1 := by
            rw [norm_mul, norm_mul, Complex.norm_intCast]
            exact (mul_le_mul (mul_le_mul (ha u hu) (hb v hv) (norm_nonneg _) zero_le_one |>.trans_eq (mul_one _))
              (by exact_mod_cast gQuad_abs_le_one _ _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
          by_cases ht : P_true u v <;> by_cases hd : P_dec u v <;>
            simp only [ht, hd, ↓reduceIte, sub_self, sub_zero, zero_sub, norm_neg, norm_zero, zero_le_one, h1]
      have hcard_E : (E.card : ℝ) ≤ 4000 * ((N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) + sqrt (N : ℝ)) := by
        have hAB1 : A_lo ≤ B_lo := min_le_min_left N (Nat.mul_le_mul_right h (Nat.le_succ _))
        have hAB2 : A_hi ≤ B_hi := min_le_min_left N (Nat.mul_le_mul_right h (Nat.le_succ _))
        have hsub1 : B_lo - A_lo ≤ h := by
          dsimp only [A_lo, B_lo]
          have : (L_fn u / h + 1) * h - (L_fn u / h) * h = h := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
          omega
        have hsub2 : B_hi - A_hi ≤ h := by
          dsimp only [A_hi, B_hi]
          have : (R_fn u / h + 1) * h - (R_fn u / h) * h = h := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
          omega
        have hh_le : (h : ℝ) ≤ (N : ℝ) / (K_rad : ℝ) + sqrt (N : ℝ) := by
          have h1 : ((N / K_rad : ℕ) : ℝ) ≤ (N : ℝ) / (K_rad : ℝ) := Nat.cast_div_le
          have h2 : (1 : ℝ) ≤ sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN1)
          dsimp only [h]; push_cast; linarith
        have hr1 : (E_rad1.card : ℝ) ≤ 24 * ((N : ℝ) / (K_rad : ℝ)) + 48 * sqrt (N : ℝ) := by
          have hc := card_gAnnulus_le hN1 hAB1 (min_le_left _ _)
          have hs : ((B_lo - A_lo : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hsub1
          linarith
        have hr2 : (E_rad2.card : ℝ) ≤ 24 * ((N : ℝ) / (K_rad : ℝ)) + 48 * sqrt (N : ℝ) := by
          have hc := card_gAnnulus_le hN1 hAB2 (min_le_left _ _)
          have hs : ((B_hi - A_hi : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hsub2
          linarith
        have ha1 : (E_ang1.card : ℝ) ≤ 12 * ((N : ℝ) * Δ) + 12 * sqrt (N : ℝ) := by
          simpa [E_ang1, mul_assoc] using card_gDisk_strip_le hN1 (θ₁ - φ k) Δ hΔ_pos.le
        have ha2 : (E_ang2.card : ℝ) ≤ 12 * ((N : ℝ) * Δ) + 12 * sqrt (N : ℝ) := by
          simpa [E_ang2, mul_assoc] using card_gDisk_strip_le hN1 (θ₂ - φ k) Δ hΔ_pos.le
        have ha3 : (E_ang3.card : ℝ) ≤ 12 * ((N : ℝ) * Δ) + 12 * sqrt (N : ℝ) := by
          simpa [E_ang3, mul_assoc] using card_gDisk_strip_le hN1 (pi - φ k) Δ hΔ_pos.le
        have hΔ_le : Δ ≤ 7 / (K_ang : ℝ) := by
          dsimp only [Δ]; exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) (Nat.cast_nonneg _)
        have hcu : E.card ≤ E_rad1.card + E_rad2.card + E_ang1.card + E_ang2.card + E_ang3.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _)
        have hcuR : (E.card : ℝ) ≤ (E_rad1.card : ℝ) + (E_rad2.card : ℝ) + (E_ang1.card : ℝ) + (E_ang2.card : ℝ) + (E_ang3.card : ℝ) := by
          exact_mod_cast hcu
        have hNΔ : (N : ℝ) * Δ ≤ 7 * ((N : ℝ) / (K_ang : ℝ)) :=
          (mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg (α := ℝ) N)).trans_eq (by ring)
        have hdist_N : (N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) =
            (N : ℝ) / (K_rad : ℝ) + (N : ℝ) / (K_ang : ℝ) := by ring
        have hnn1 : 0 ≤ (N : ℝ) / (K_rad : ℝ) := by positivity
        have hnn2 : 0 ≤ (N : ℝ) / (K_ang : ℝ) := by positivity
        have hnn3 : 0 ≤ sqrt (N : ℝ) := Real.sqrt_nonneg _
        linarith
      calc ∑ v ∈ V, ‖(if P_true u v then a u * b v * (gQuad u (star v) : ℂ) else 0) -
            (if P_dec u v then a u * b v * (gQuad u (star v) : ℂ) else 0)‖
          ≤ ∑ v ∈ V, if v ∈ E then (1 : ℝ) else 0 := Finset.sum_le_sum hterm_le
        _ = ((V.filter (· ∈ E)).card : ℝ) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_le_card (fun v hv => (Finset.mem_filter.mp hv).2)
        _ ≤ 4000 * ((N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) + sqrt (N : ℝ)) := hcard_E
    calc ∑ u ∈ U, ‖(∑ v ∈ V, if P_true u v then a u * b v * (gQuad u (star v) : ℂ) else 0) -
            (∑ v ∈ V, if P_dec u v then a u * b v * (gQuad u (star v) : ℂ) else 0)‖
        ≤ ∑ _u ∈ U, (4000 * ((N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) + sqrt (N : ℝ))) :=
          Finset.sum_le_sum hrow_diff
      _ = (U.card : ℝ) * (4000 * ((N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) + sqrt (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * (M : ℝ)) * (4000 * ((N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) + sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hU_card (by positivity)
      _ ≤ 40000 * ((M : ℝ) * (N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) + (M : ℝ) * sqrt (N : ℝ)) := by
          have hnn : 0 ≤ (M : ℝ) * ((N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) + sqrt (N : ℝ)) := by positivity
          linarith
  -- Step 2: Partition the decoupled sum over `(r_u, r_v) mod Q`, `r ∈ range K_rad`, `k ∈ range K_ang`!
  set Rmod := (Finset.range Q ×ˢ Finset.range Q) ×ˢ (Finset.range Q ×ˢ Finset.range Q)
  set Idx := Rmod ×ˢ (Finset.range K_rad ×ˢ Finset.range K_ang)
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hsplit_dec : (∑ u ∈ U, ∑ v ∈ V, if P_dec u v then a u * b v * (gQuad u (star v) : ℂ) else 0) =
      ∑ idx ∈ Idx,
        if (Q : ℤ) ∣ (((idx.1.1.1 : ℤ) * (idx.1.2.1 : ℤ) - (idx.1.1.2 : ℤ) * (idx.1.2.2 : ℤ)) - a₀) ∧
           (Q : ℤ) ∣ (((idx.1.1.1 : ℤ) * (idx.1.2.2 : ℤ) + (idx.1.1.2 : ℤ) * (idx.1.2.1 : ℤ)) - b₀) then
          ∑ u ∈ U.filter (fun u => u.re % (Q : ℤ) = (idx.1.1.1 : ℤ) ∧ u.im % (Q : ℤ) = (idx.1.1.2 : ℤ) ∧
              angIdx u = idx.2.2 ∧ (L_fn u : ℤ) ≤ ((idx.2.1 * h : ℕ) : ℤ) ∧ (((idx.2.1 + 1) * h - 1 : ℕ) : ℤ) ≤ (R_fn u : ℤ)),
          ∑ v ∈ V.filter (fun v => v.re % (Q : ℤ) = (idx.1.2.1 : ℤ) ∧ v.im % (Q : ℤ) = (idx.1.2.2 : ℤ) ∧
              radIdx v = idx.2.1 ∧ θ₁ ≤ wrapPi (φ idx.2.2 + Complex.arg (gToComplex v)) ∧
              wrapPi (φ idx.2.2 + Complex.arg (gToComplex v)) ≤ θ₂),
            a u * b v * (gQuad u (star v) : ℂ)
        else 0 := by
    have hrhs_rew : ∀ idx ∈ Idx,
        (if (Q : ℤ) ∣ (((idx.1.1.1 : ℤ) * (idx.1.2.1 : ℤ) - (idx.1.1.2 : ℤ) * (idx.1.2.2 : ℤ)) - a₀) ∧
           (Q : ℤ) ∣ (((idx.1.1.1 : ℤ) * (idx.1.2.2 : ℤ) + (idx.1.1.2 : ℤ) * (idx.1.2.1 : ℤ)) - b₀) then
          ∑ u ∈ U.filter (fun u => u.re % (Q : ℤ) = (idx.1.1.1 : ℤ) ∧ u.im % (Q : ℤ) = (idx.1.1.2 : ℤ) ∧
              angIdx u = idx.2.2 ∧ (L_fn u : ℤ) ≤ ((idx.2.1 * h : ℕ) : ℤ) ∧ (((idx.2.1 + 1) * h - 1 : ℕ) : ℤ) ≤ (R_fn u : ℤ)),
          ∑ v ∈ V.filter (fun v => v.re % (Q : ℤ) = (idx.1.2.1 : ℤ) ∧ v.im % (Q : ℤ) = (idx.1.2.2 : ℤ) ∧
              radIdx v = idx.2.1 ∧ θ₁ ≤ wrapPi (φ idx.2.2 + Complex.arg (gToComplex v)) ∧
              wrapPi (φ idx.2.2 + Complex.arg (gToComplex v)) ≤ θ₂),
            a u * b v * (gQuad u (star v) : ℂ)
        else 0) =
        ∑ u ∈ U, ∑ v ∈ V,
          if idx = ((((u.re % (Q : ℤ)).toNat, (u.im % (Q : ℤ)).toNat), ((v.re % (Q : ℤ)).toNat, (v.im % (Q : ℤ)).toNat)),
              (radIdx v, angIdx u)) ∧ P_dec u v then a u * b v * (gQuad u (star v) : ℂ) else 0 := fun idx _ => by
      have hcongr_mod : ∀ u v : GaussianInt,
          u.re % (Q : ℤ) = (idx.1.1.1 : ℤ) → u.im % (Q : ℤ) = (idx.1.1.2 : ℤ) →
          v.re % (Q : ℤ) = (idx.1.2.1 : ℤ) → v.im % (Q : ℤ) = (idx.1.2.2 : ℤ) →
          ((Q : ℤ) ∣ ((u * v).re - a₀) ↔ (Q : ℤ) ∣ (((idx.1.1.1 : ℤ) * (idx.1.2.1 : ℤ) - (idx.1.1.2 : ℤ) * (idx.1.2.2 : ℤ)) - a₀)) ∧
          ((Q : ℤ) ∣ ((u * v).im - b₀) ↔ (Q : ℤ) ∣ (((idx.1.1.1 : ℤ) * (idx.1.2.2 : ℤ) + (idx.1.1.2 : ℤ) * (idx.1.2.1 : ℤ)) - b₀)) :=
        fun u v h1 h2 h3 h4 => by
          have hd1 : (Q : ℤ) ∣ u.re - (idx.1.1.1 : ℤ) := ⟨u.re / (Q : ℤ), by linarith [Int.mul_ediv_add_emod u.re (Q : ℤ)]⟩
          have hd2 : (Q : ℤ) ∣ u.im - (idx.1.1.2 : ℤ) := ⟨u.im / (Q : ℤ), by linarith [Int.mul_ediv_add_emod u.im (Q : ℤ)]⟩
          have hd3 : (Q : ℤ) ∣ v.re - (idx.1.2.1 : ℤ) := ⟨v.re / (Q : ℤ), by linarith [Int.mul_ediv_add_emod v.re (Q : ℤ)]⟩
          have hd4 : (Q : ℤ) ∣ v.im - (idx.1.2.2 : ℤ) := ⟨v.im / (Q : ℤ), by linarith [Int.mul_ediv_add_emod v.im (Q : ℤ)]⟩
          have hre_d : (Q : ℤ) ∣ ((u * v).re - a₀) - (((idx.1.1.1 : ℤ) * (idx.1.2.1 : ℤ) - (idx.1.1.2 : ℤ) * (idx.1.2.2 : ℤ)) - a₀) := by
            rw [gmul_re]
            have : (u.re * v.re - u.im * v.im - a₀) - ((idx.1.1.1 : ℤ) * (idx.1.2.1 : ℤ) - (idx.1.1.2 : ℤ) * (idx.1.2.2 : ℤ) - a₀) =
                (u.re - (idx.1.1.1 : ℤ)) * v.re + (idx.1.1.1 : ℤ) * (v.re - (idx.1.2.1 : ℤ)) -
                ((u.im - (idx.1.1.2 : ℤ)) * v.im + (idx.1.1.2 : ℤ) * (v.im - (idx.1.2.2 : ℤ))) := by ring
            rw [this]; exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd3 _))
              (dvd_add (dvd_mul_of_dvd_left hd2 _) (dvd_mul_of_dvd_right hd4 _))
          have him_d : (Q : ℤ) ∣ ((u * v).im - b₀) - (((idx.1.1.1 : ℤ) * (idx.1.2.2 : ℤ) + (idx.1.1.2 : ℤ) * (idx.1.2.1 : ℤ)) - b₀) := by
            rw [gmul_im]
            have : (u.re * v.im + u.im * v.re - b₀) - ((idx.1.1.1 : ℤ) * (idx.1.2.2 : ℤ) + (idx.1.1.2 : ℤ) * (idx.1.2.1 : ℤ) - b₀) =
                (u.re - (idx.1.1.1 : ℤ)) * v.im + (idx.1.1.1 : ℤ) * (v.im - (idx.1.2.2 : ℤ)) +
                ((u.im - (idx.1.1.2 : ℤ)) * v.re + (idx.1.1.2 : ℤ) * (v.re - (idx.1.2.1 : ℤ))) := by ring
            rw [this]; exact dvd_add (dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd4 _))
              (dvd_add (dvd_mul_of_dvd_left hd2 _) (dvd_mul_of_dvd_right hd3 _))
          exact ⟨⟨fun h => by have := dvd_sub h hre_d; simpa using this, fun h => by have := dvd_add hre_d h; simpa using this⟩,
                 ⟨fun h => by have := dvd_sub h him_d; simpa using this, fun h => by have := dvd_add him_d h; simpa using this⟩⟩
      split_ifs with hQcond
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases huC : u.re % (Q : ℤ) = (idx.1.1.1 : ℤ) ∧ u.im % (Q : ℤ) = (idx.1.1.2 : ℤ) ∧
            angIdx u = idx.2.2 ∧ (L_fn u : ℤ) ≤ ((idx.2.1 * h : ℕ) : ℤ) ∧ (((idx.2.1 + 1) * h - 1 : ℕ) : ℤ) ≤ (R_fn u : ℤ)
        · rw [ite_eq_left_iff.mpr (fun h => absurd huC h), Finset.sum_filter]; refine Finset.sum_congr rfl (fun v _ => ?_)
          have hiff : (v.re % (Q : ℤ) = (idx.1.2.1 : ℤ) ∧ v.im % (Q : ℤ) = (idx.1.2.2 : ℤ) ∧
              radIdx v = idx.2.1 ∧ θ₁ ≤ wrapPi (φ idx.2.2 + Complex.arg (gToComplex v)) ∧
              wrapPi (φ idx.2.2 + Complex.arg (gToComplex v)) ≤ θ₂) ↔
              (idx = ((((u.re % (Q : ℤ)).toNat, (u.im % (Q : ℤ)).toNat), ((v.re % (Q : ℤ)).toNat, (v.im % (Q : ℤ)).toNat)),
                (radIdx v, angIdx u)) ∧ P_dec u v) := by
            constructor
            · rintro ⟨hv1, hv2, hvr, hva1, hva2⟩
              have hc := hcongr_mod u v huC.1 huC.2.1 hv1 hv2
              refine ⟨?_, ?_⟩
              · rcases idx with ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, ⟨r, k⟩⟩; dsimp only at *
                have e1 : (u.re % (Q : ℤ)).toNat = a1 := by omega
                have e2 : (u.im % (Q : ℤ)).toNat = a2 := by omega
                have e3 : (v.re % (Q : ℤ)).toNat = b1 := by omega
                have e4 : (v.im % (Q : ℤ)).toNat = b2 := by omega
                rw [e1, e2, e3, e4, hvr, huC.2.2.1]
              · exact ⟨hvr ▸ huC.2.2.2.1, hvr ▸ huC.2.2.2.2, hc.1.mpr hQcond.1, hc.2.mpr hQcond.2,
                  huC.2.2.1 ▸ hva1, huC.2.2.1 ▸ hva2⟩
            · rintro ⟨hidx_eq, hP⟩
              have hnn1 : 0 ≤ v.re % (Q : ℤ) := Int.emod_nonneg _ hQ_pos.ne'
              have hnn2 : 0 ≤ v.im % (Q : ℤ) := Int.emod_nonneg _ hQ_pos.ne'
              have hv1 : v.re % (Q : ℤ) = (idx.1.2.1 : ℤ) := by rw [hidx_eq]; exact (Int.toNat_of_nonneg hnn1).symm
              have hv2 : v.im % (Q : ℤ) = (idx.1.2.2 : ℤ) := by rw [hidx_eq]; exact (Int.toNat_of_nonneg hnn2).symm
              have hvr : radIdx v = idx.2.1 := by rw [hidx_eq]
              exact ⟨hv1, hv2, hvr, huC.2.2.1 ▸ hP.2.2.2.2.1, huC.2.2.1 ▸ hP.2.2.2.2.2⟩
          by_cases hA : v.re % (Q : ℤ) = (idx.1.2.1 : ℤ) ∧ v.im % (Q : ℤ) = (idx.1.2.2 : ℤ) ∧
              radIdx v = idx.2.1 ∧ θ₁ ≤ wrapPi (φ idx.2.2 + Complex.arg (gToComplex v)) ∧
              wrapPi (φ idx.2.2 + Complex.arg (gToComplex v)) ≤ θ₂
          · rw [ite_eq_left_iff.mpr (fun h => absurd hA h), ite_eq_left_iff.mpr (fun h => absurd (hiff.mp hA) h)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hA), ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h) hA)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h huC)]; symm; refine Finset.sum_eq_zero (fun v _ => ?_)
          have hno : ¬ (idx = ((((u.re % (Q : ℤ)).toNat, (u.im % (Q : ℤ)).toNat), ((v.re % (Q : ℤ)).toNat, (v.im % (Q : ℤ)).toNat)),
              (radIdx v, angIdx u)) ∧ P_dec u v) := fun ⟨hidx_eq, hP⟩ => huC ⟨
            by rw [hidx_eq]; exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hQ_pos.ne')).symm,
            by rw [hidx_eq]; exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hQ_pos.ne')).symm,
            by rw [hidx_eq], by rw [hidx_eq]; exact hP.1, by rw [hidx_eq]; exact hP.2.1⟩
          simp [hno]
      · symm; refine Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => ?_))
        have hno : ¬ (idx = ((((u.re % (Q : ℤ)).toNat, (u.im % (Q : ℤ)).toNat), ((v.re % (Q : ℤ)).toNat, (v.im % (Q : ℤ)).toNat)),
            (radIdx v, angIdx u)) ∧ P_dec u v) := fun ⟨hidx_eq, hP⟩ => by
          have hc := hcongr_mod u v
            (by rw [hidx_eq]; exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hQ_pos.ne')).symm)
            (by rw [hidx_eq]; exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hQ_pos.ne')).symm)
            (by rw [hidx_eq]; exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hQ_pos.ne')).symm)
            (by rw [hidx_eq]; exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hQ_pos.ne')).symm)
          exact hQcond ⟨hc.1.mp hP.2.2.1, hc.2.mp hP.2.2.2.1⟩
        simp [hno]
    rw [Finset.sum_congr rfl hrhs_rew, Finset.sum_comm (s := Idx)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_comm (s := Idx)]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    set target := ((((u.re % (Q : ℤ)).toNat, (u.im % (Q : ℤ)).toNat), ((v.re % (Q : ℤ)).toNat, (v.im % (Q : ℤ)).toNat)),
      (radIdx v, angIdx u))
    have hmem : target ∈ Idx := by
      simp only [Idx, Rmod, Finset.mem_product, Finset.mem_range, target]
      have hm := fun z : ℤ => Int.emod_lt_of_pos z hQ_pos
      have hn := fun z : ℤ => Int.emod_nonneg z hQ_pos.ne'
      refine ⟨⟨⟨by have := hm u.re; have := hn u.re; omega, by have := hm u.im; have := hn u.im; omega⟩,
               ⟨by have := hm v.re; have := hn v.re; omega, by have := hm v.im; have := hn v.im; omega⟩⟩,
              ⟨by dsimp only [radIdx]; omega, by dsimp only [angIdx]; omega⟩⟩
    rw [Finset.sum_eq_single target]
    · simp
    · intro idx _ hne; simp [hne]
    · intro habs; exact absurd hmem habs
  have hdec_bd : ‖∑ u ∈ U, ∑ v ∈ V, if P_dec u v then a u * b v * (gQuad u (star v) : ℂ) else 0‖ ≤
      C₀ * (Q : ℝ) ^ 4 * (K_rad : ℝ) * (K_ang : ℝ) * (M : ℝ) * (N : ℝ) *
        ((min M N : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2 := by
    rw [hsplit_dec]
    refine (norm_sum_le _ _).trans ?_
    have hIdx_card : (Idx.card : ℝ) = (Q : ℝ) ^ 4 * (K_rad : ℝ) * (K_ang : ℝ) := by
      simp only [Idx, Rmod, Finset.card_product, Finset.card_range]; push_cast; ring
    have hterm : ∀ idx ∈ Idx,
        ‖if (Q : ℤ) ∣ (((idx.1.1.1 : ℤ) * (idx.1.2.1 : ℤ) - (idx.1.1.2 : ℤ) * (idx.1.2.2 : ℤ)) - a₀) ∧
           (Q : ℤ) ∣ (((idx.1.1.1 : ℤ) * (idx.1.2.2 : ℤ) + (idx.1.1.2 : ℤ) * (idx.1.2.1 : ℤ)) - b₀) then
          ∑ u ∈ U.filter (fun u => u.re % (Q : ℤ) = (idx.1.1.1 : ℤ) ∧ u.im % (Q : ℤ) = (idx.1.1.2 : ℤ) ∧
              angIdx u = idx.2.2 ∧ (L_fn u : ℤ) ≤ ((idx.2.1 * h : ℕ) : ℤ) ∧ (((idx.2.1 + 1) * h - 1 : ℕ) : ℤ) ≤ (R_fn u : ℤ)),
          ∑ v ∈ V.filter (fun v => v.re % (Q : ℤ) = (idx.1.2.1 : ℤ) ∧ v.im % (Q : ℤ) = (idx.1.2.2 : ℤ) ∧
              radIdx v = idx.2.1 ∧ θ₁ ≤ wrapPi (φ idx.2.2 + Complex.arg (gToComplex v)) ∧
              wrapPi (φ idx.2.2 + Complex.arg (gToComplex v)) ≤ θ₂),
            a u * b v * (gQuad u (star v) : ℂ) else 0‖ ≤
        C₀ * (M : ℝ) * (N : ℝ) * ((min M N : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2 := fun idx _ => by
      split_ifs
      · exact hbil hM hN (fun u hu => hU u (Finset.mem_filter.mp hu).1)
          (fun v hv => hV v (Finset.mem_filter.mp hv).1) a b
          (fun u hu => ha u (Finset.mem_filter.mp hu).1) (fun v hv => hb v (Finset.mem_filter.mp hv).1)
      · rw [norm_zero]; positivity
    calc _ ≤ ∑ _idx ∈ Idx, (C₀ * (M : ℝ) * (N : ℝ) * ((min M N : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (Idx.card : ℝ) * (C₀ * (M : ℝ) * (N : ℝ) * ((min M N : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [hIdx_card]; ring
  have htri := norm_le_norm_sub_add
    (∑ u ∈ U, ∑ v ∈ V, if P_true u v then a u * b v * (gQuad u (star v) : ℂ) else 0)
    (∑ u ∈ U, ∑ v ∈ V, if P_dec u v then a u * b v * (gQuad u (star v) : ℂ) else 0)
  have hC1 : (40000 : ℝ) ≤ max C₀ 100000 := le_trans (by norm_num) (le_max_right _ _)
  have hC2 : C₀ ≤ max C₀ 100000 := le_max_left _ _
  have hnn1 : 0 ≤ (M : ℝ) * (N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) + (M : ℝ) * sqrt (N : ℝ) := by positivity
  have hnn2 : 0 ≤ (Q : ℝ) ^ 4 * (K_rad : ℝ) * (K_ang : ℝ) * (M : ℝ) * (N : ℝ) *
      ((min M N : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2 := by positivity
  nlinarith

private def pieceSignZ (su_re su_im sv_re suv_neg : Bool) : ℤ :=
  match su_re, sv_re, suv_neg with
  | false, false, false => 1
  | true, false, true => 1
  | false, true, true => 1
  | true, true, false => -1
  | false, true, false => if su_im then 1 else -1
  | _, _, _ => if su_im then -1 else 1

private lemma spinSign_eq_pieceSignZ (u v : GaussianInt) :
    spinSign u v = pieceSignZ (decide (u.re < 0)) (decide (u.im < 0)) (decide (v.re < 0)) (decide ((u * v).re < 0)) := by
  unfold spinSign pieceSignZ
  cases decide (u.re < 0) <;> cases decide (v.re < 0) <;> cases decide ((u * v).re < 0) <;>
    by_cases h4 : u.im < 0 <;> simp [h4]

set_option maxHeartbeats 800000 in
/-- **Coupled Bilinear Gaussian Spin Bound** (FI Lemma 2 + `bilinear_gQuad_congr_sector_bound`):
handles arbitrary `u`-dependent norm windows `[L_fn u, R_fn u]`, congruence `(Q, a₀, b₀)`,
and angular sector `[θ₁, θ₂]`. -/
theorem bilinear_gSpin_congr_sector_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M N Q K_rad K_ang : ℕ} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ}
        {U V : Finset GaussianInt} {L_fn R_fn : GaussianInt → ℕ} {a b : GaussianInt → ℂ},
        2 ≤ M → 2 ≤ N → 1 ≤ Q → 1 ≤ K_rad → 1 ≤ K_ang →
        (∀ u ∈ U, IsPrimary u ∧ IsPrimitive u ∧ u.norm ≤ (M : ℤ)) →
        (∀ v ∈ V, IsPrimary v ∧ IsPrimitive v ∧ v.norm ≤ (N : ℤ)) →
        (∀ u ∈ U, ‖a u‖ ≤ 1) → (∀ v ∈ V, ‖b v‖ ≤ 1) →
        ‖∑ u ∈ U, ∑ v ∈ V,
          if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
             (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
             θ₁ ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ θ₂
          then a u * b v * (gSpin (u * v) : ℂ) else 0‖ ≤
          C * ((M : ℝ) * (N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) +
               (M : ℝ) * sqrt (N : ℝ) +
               (Q : ℝ) ^ 4 * (K_rad : ℝ) * (K_ang : ℝ) * (M : ℝ) * (N : ℝ) *
                 ((min M N : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2) := by
  obtain ⟨C₀, hC₀, hquad⟩ := bilinear_gQuad_congr_sector_bound
  refine ⟨24 * C₀, by positivity, fun {M N Q K_rad K_ang a₀ b₀ θ₁ θ₂ U V L_fn R_fn a b}
      hM hN hQ hKr hKa hU hV ha hb => ?_⟩
  have hre_neg_iff : ∀ {w : GaussianInt}, IsPrimary w →
      (w.re < 0 ↔ (Complex.arg (gToComplex w) < -(pi / 2) ∨ pi / 2 < Complex.arg (gToComplex w))) := fun {w} hw => by
    have hre_odd : w.re % 2 = 1 := hw.1
    have hne0 : (w.re : ℝ) ≠ 0 := by exact_mod_cast (by omega : w.re ≠ 0)
    have hnorm_pos : 0 < ‖gToComplex w‖ := norm_pos_iff.mpr (gToComplex_ne_zero (ne_zero_of_odd_norm (odd_norm_of_isPrimary hw)))
    have hcos : (w.re : ℝ) = ‖gToComplex w‖ * Real.cos (Complex.arg (gToComplex w)) := by
      simp [gToComplex]
    have h1 := Complex.neg_pi_lt_arg (gToComplex w); have h2 := Complex.arg_le_pi (gToComplex w)
    constructor
    · intro hlt
      have hc_neg : Real.cos (Complex.arg (gToComplex w)) < 0 := by
        have hltR : (w.re : ℝ) < 0 := by exact_mod_cast hlt
        nlinarith
      by_contra hnot; push Not at hnot
      have := Real.cos_nonneg_of_mem_Icc ⟨hnot.1, hnot.2⟩; linarith
    · intro hor
      have hc_neg : Real.cos (Complex.arg (gToComplex w)) < 0 := by
        rcases hor with hl | hr
        · have := Real.cos_pos_of_mem_Ioo (x := Complex.arg (gToComplex w) + pi) ⟨by linarith, by linarith⟩
          rw [Real.cos_add_pi] at this; linarith
        · have := Real.cos_pos_of_mem_Ioo (x := Complex.arg (gToComplex w) - pi) ⟨by linarith, by linarith⟩
          rw [Real.cos_sub_pi] at this; linarith
      have hltR : (w.re : ℝ) < 0 := by nlinarith
      exact_mod_cast hltR
  let pieceSign (su_re su_im sv_re suv_neg : Bool) : ℂ := (pieceSignZ su_re su_im sv_re suv_neg : ℂ)
  let angLo : Fin 3 → ℝ := ![max θ₁ (-pi), max θ₁ (-(pi / 2)), max θ₁ (pi / 2)]
  let angHi : Fin 3 → ℝ := ![min θ₂ (-(pi / 2)), min θ₂ (pi / 2), min θ₂ pi]
  let angNeg : Fin 3 → Bool := ![true, false, true]
  have hsplit : (∑ u ∈ U, ∑ v ∈ V,
      if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
         (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
         θ₁ ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ θ₂
      then a u * b v * (gSpin (u * v) : ℂ) else 0) =
      ∑ su_re : Bool, ∑ su_im : Bool, ∑ sv_re : Bool, ∑ j : Fin 3,
        pieceSign su_re su_im sv_re (angNeg j) *
        ∑ u ∈ U.filter (fun u => decide (u.re < 0) = su_re ∧ decide (u.im < 0) = su_im),
        ∑ v ∈ V.filter (fun v => decide (v.re < 0) = sv_re),
          if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
             (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
             angLo j ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi j
          then (a u * (gSpin u : ℂ)) * (b v * (gSpin v : ℂ)) * (gQuad u (star v) : ℂ) else 0 := by
    have hrew_inner : ∀ (su_re su_im sv_re : Bool) (j : Fin 3),
        pieceSign su_re su_im sv_re (angNeg j) *
        ∑ u ∈ U.filter (fun u => decide (u.re < 0) = su_re ∧ decide (u.im < 0) = su_im),
        ∑ v ∈ V.filter (fun v => decide (v.re < 0) = sv_re),
          (if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
             (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
             angLo j ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi j
          then (a u * (gSpin u : ℂ)) * (b v * (gSpin v : ℂ)) * (gQuad u (star v) : ℂ) else 0) =
        ∑ u ∈ U, ∑ v ∈ V,
          if decide (u.re < 0) = su_re ∧ decide (u.im < 0) = su_im ∧ decide (v.re < 0) = sv_re ∧
             (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
             (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
             angLo j ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi j
          then pieceSign su_re su_im sv_re (angNeg j) * ((a u * (gSpin u : ℂ)) * (b v * (gSpin v : ℂ)) * (gQuad u (star v) : ℂ))
          else 0 := fun su_re su_im sv_re j => by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases huS : decide (u.re < 0) = su_re ∧ decide (u.im < 0) = su_im
      · simp only [huS.1, huS.2, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        by_cases hvS : decide (v.re < 0) = sv_re
        · simp only [hvS, true_and, ↓reduceIte]; split_ifs <;> simp
        · simp only [hvS, false_and, ↓reduceIte, mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h huS)]; symm
        refine Finset.sum_eq_zero (fun v _ => ?_)
        have hno : ¬ (decide (u.re < 0) = su_re ∧ decide (u.im < 0) = su_im ∧ decide (v.re < 0) = sv_re ∧
             (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
             (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
             angLo j ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi j) :=
          fun h => huS ⟨h.1, h.2.1⟩
        simp only [hno, ↓reduceIte]
    simp_rw [hrew_inner]
    trans (∑ u ∈ U, ∑ v ∈ V,
      ∑ su_re : Bool, ∑ su_im : Bool, ∑ sv_re : Bool, ∑ j : Fin 3,
        if decide (u.re < 0) = su_re ∧ decide (u.im < 0) = su_im ∧ decide (v.re < 0) = sv_re ∧
           (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
           (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
           angLo j ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi j
        then pieceSign su_re su_im sv_re (angNeg j) * ((a u * (gSpin u : ℂ)) * (b v * (gSpin v : ℂ)) * (gQuad u (star v) : ℂ))
        else 0)
    · refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv => ?_))
      rw [Finset.sum_eq_single (decide (u.re < 0)) (fun _ _ h => Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [h.symm])))) (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single (decide (u.im < 0)) (fun _ _ h => Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [h.symm]))) (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single (decide (v.re < 0)) (fun _ _ h => Finset.sum_eq_zero (fun _ _ => by simp [h.symm])) (fun h => absurd (Finset.mem_univ _) h)]
      have huv_prim := isPrimary_mul (hU u hu).1 (hV v hv).1
      have harg_ne : Complex.arg (gToComplex (u * v)) ≠ -(pi / 2) ∧ Complex.arg (gToComplex (u * v)) ≠ pi / 2 := by
        have hcos : ((u * v).re : ℝ) = ‖gToComplex (u * v)‖ * Real.cos (Complex.arg (gToComplex (u * v))) := by
          simp [gToComplex]
        have hre_ne : ((u * v).re : ℝ) ≠ 0 := by have := huv_prim.1; exact_mod_cast (by omega : (u * v).re ≠ 0)
        exact ⟨fun h => hre_ne (by rw [hcos, h, Real.cos_neg, Real.cos_pi_div_two, mul_zero]),
               fun h => hre_ne (by rw [hcos, h, Real.cos_pi_div_two, mul_zero])⟩
      have harg_bd : -pi < Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ pi :=
        ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      have hspin_eq : ∀ b_neg : Bool, decide ((u * v).re < 0) = b_neg →
          a u * b v * (gSpin (u * v) : ℂ) =
          pieceSign (decide (u.re < 0)) (decide (u.im < 0)) (decide (v.re < 0)) b_neg *
            ((a u * (gSpin u : ℂ)) * (b v * (gSpin v : ℂ)) * (gQuad u (star v) : ℂ)) := fun b_neg hbneg => by
        rw [gSpin_mul_eq_spinSign (hU u hu).1 (hV v hv).1 (hU u hu).2.1 (hV v hv).2.1]
        have hsgn : (spinSign u v : ℂ) = pieceSign (decide (u.re < 0)) (decide (u.im < 0)) (decide (v.re < 0)) b_neg := by
          rw [← hbneg, spinSign_eq_pieceSignZ]
        push_cast; rw [hsgn]; ring
      rw [Fin.sum_univ_three]
      simp only [true_and, angNeg, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2eq : (2 : Fin 3) = Fin.succ 1 := rfl
      by_cases hC : (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
          (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
          θ₁ ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ θ₂
      · rw [ite_eq_left_iff.mpr (fun h => absurd hC h)]
        by_cases h1 : Complex.arg (gToComplex (u * v)) < -(pi / 2)
        · have hb : decide ((u * v).re < 0) = true := decide_eq_true ((hre_neg_iff huv_prim).mpr (Or.inl h1))
          have hc0 : (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
              (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
              angLo 0 ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi 0 :=
            ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, max_le hC.2.2.2.2.1 harg_bd.1.le, le_min hC.2.2.2.2.2 h1.le⟩
          have hc1 : ¬ ((L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
              (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
              angLo 1 ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi 1) :=
            fun h => by have hp := h.2.2.2.2.1; change max θ₁ (-(pi / 2)) ≤ _ at hp; linarith [le_max_right θ₁ (-(pi / 2)), hp]
          have hc2 : ¬ ((L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
              (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
              angLo 2 ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi 2) :=
            fun h => by have hp := h.2.2.2.2.1; change max θ₁ (pi / 2) ≤ _ at hp; linarith [le_max_right θ₁ (pi / 2), Real.pi_pos, hp]
          rw [ite_eq_left_iff.mpr (fun h => absurd hc0 h), ite_eq_right_iff.mpr (fun h => absurd h hc1),
              ite_eq_right_iff.mpr (fun h => absurd h hc2), add_zero, add_zero]
          exact hspin_eq true hb
        · by_cases h2 : Complex.arg (gToComplex (u * v)) < pi / 2
          · have hge : -(pi / 2) < Complex.arg (gToComplex (u * v)) := lt_of_le_of_ne (le_of_not_gt h1) harg_ne.1.symm
            have hb : decide ((u * v).re < 0) = false := decide_eq_false (fun h => by
              rcases (hre_neg_iff huv_prim).mp h with hl | hr <;> linarith)
            have hc0 : ¬ ((L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
                (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
                angLo 0 ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi 0) :=
              fun h => by have hp := h.2.2.2.2.2; change _ ≤ min θ₂ (-(pi / 2)) at hp; linarith [min_le_right θ₂ (-(pi / 2)), hp]
            have hc1 : (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
                (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
                angLo 1 ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi 1 :=
              ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, max_le hC.2.2.2.2.1 hge.le, le_min hC.2.2.2.2.2 h2.le⟩
            have hc2 : ¬ ((L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
                (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
                angLo 2 ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi 2) :=
              fun h => by have hp := h.2.2.2.2.1; change max θ₁ (pi / 2) ≤ _ at hp; linarith [le_max_right θ₁ (pi / 2), hp]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hc0), ite_eq_left_iff.mpr (fun h => absurd hc1 h),
                ite_eq_right_iff.mpr (fun h => absurd h hc2), zero_add, add_zero]
            exact hspin_eq false hb
          · have hgt : pi / 2 < Complex.arg (gToComplex (u * v)) := lt_of_le_of_ne (le_of_not_gt h2) harg_ne.2.symm
            have hb : decide ((u * v).re < 0) = true := decide_eq_true ((hre_neg_iff huv_prim).mpr (Or.inr hgt))
            have hc0 : ¬ ((L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
                (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
                angLo 0 ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi 0) :=
              fun h => by have hp := h.2.2.2.2.2; change _ ≤ min θ₂ (-(pi / 2)) at hp; linarith [min_le_right θ₂ (-(pi / 2)), Real.pi_pos, hp]
            have hc1 : ¬ ((L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
                (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
                angLo 1 ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi 1) :=
              fun h => by have hp := h.2.2.2.2.2; change _ ≤ min θ₂ (pi / 2) at hp; linarith [min_le_right θ₂ (pi / 2), hp]
            have hc2 : (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
                (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
                angLo 2 ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi 2 :=
              ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, max_le hC.2.2.2.2.1 hgt.le, le_min hC.2.2.2.2.2 harg_bd.2⟩
            rw [ite_eq_right_iff.mpr (fun h => absurd h hc0), ite_eq_right_iff.mpr (fun h => absurd h hc1),
                ite_eq_left_iff.mpr (fun h => absurd hc2 h), zero_add, zero_add]
            exact hspin_eq true hb
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hC)]
        have hno : ∀ j : Fin 3, θ₁ ≤ angLo j → angHi j ≤ θ₂ →
            ¬ ((L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
              (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
              angLo j ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi j) :=
          fun j ha₁ ha₂ ⟨h1, h2, h3, h4, h5, h6⟩ => hC ⟨h1, h2, h3, h4, ha₁.trans h5, h6.trans ha₂⟩
        have h0 := hno 0 (le_max_left θ₁ (-pi)) (min_le_left θ₂ (-(pi / 2)))
        have h1 := hno 1 (le_max_left θ₁ (-(pi / 2))) (min_le_left θ₂ (pi / 2))
        have h2 := hno 2 (le_max_left θ₁ (pi / 2)) (min_le_left θ₂ pi)
        rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_right_iff.mpr (fun h => absurd h h2), add_zero, add_zero]
    · simp_rw [Finset.sum_comm (s := U), Finset.sum_comm (s := V)]
  rw [hsplit]
  set B_rhs : ℝ := (M : ℝ) * (N : ℝ) * ((1 : ℝ) / (K_rad : ℝ) + (1 : ℝ) / (K_ang : ℝ)) +
    (M : ℝ) * sqrt (N : ℝ) + (Q : ℝ) ^ 4 * (K_rad : ℝ) * (K_ang : ℝ) * (M : ℝ) * (N : ℝ) *
      ((min M N : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M : ℝ) * (N : ℝ)) + 2) ^ 2
  have hpiece : ∀ (su_re su_im sv_re : Bool) (j : Fin 3),
      ‖pieceSign su_re su_im sv_re (angNeg j) *
        ∑ u ∈ U.filter (fun u => decide (u.re < 0) = su_re ∧ decide (u.im < 0) = su_im),
        ∑ v ∈ V.filter (fun v => decide (v.re < 0) = sv_re),
          if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
             (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
             angLo j ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi j
          then (a u * (gSpin u : ℂ)) * (b v * (gSpin v : ℂ)) * (gQuad u (star v) : ℂ) else 0‖ ≤
      C₀ * B_rhs := fun su_re su_im sv_re j => by
    rw [norm_mul]
    have hps1 : ‖pieceSign su_re su_im sv_re (angNeg j)‖ ≤ 1 := by
      dsimp only [pieceSign]; unfold pieceSignZ; cases su_re <;> cases sv_re <;> cases angNeg j <;> cases su_im <;> simp
    have hgspin_le : ∀ z : GaussianInt, ‖(gSpin z : ℂ)‖ ≤ 1 := fun z => by
      rw [Complex.norm_intCast]; unfold gSpin
      rcases jacobiSym.trichotomy z.im z.re.natAbs with h | h | h <;> rw [h] <;> norm_num
    have hq : ‖∑ u ∈ U.filter (fun u => decide (u.re < 0) = su_re ∧ decide (u.im < 0) = su_im),
        ∑ v ∈ V.filter (fun v => decide (v.re < 0) = sv_re),
          if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ) ∧
             (Q : ℤ) ∣ ((u * v).re - a₀) ∧ (Q : ℤ) ∣ ((u * v).im - b₀) ∧
             angLo j ≤ Complex.arg (gToComplex (u * v)) ∧ Complex.arg (gToComplex (u * v)) ≤ angHi j
          then (a u * (gSpin u : ℂ)) * (b v * (gSpin v : ℂ)) * (gQuad u (star v) : ℂ) else 0‖ ≤ C₀ * B_rhs :=
      hquad hM hN hQ hKr hKa
        (fun u hu => ⟨(hU u (Finset.mem_filter.mp hu).1).1, (hU u (Finset.mem_filter.mp hu).1).2.2⟩)
        (fun v hv => ⟨(hV v (Finset.mem_filter.mp hv).1).1, (hV v (Finset.mem_filter.mp hv).1).2.2⟩)
        (fun u hu => by rw [norm_mul]; exact (mul_le_mul (ha u (Finset.mem_filter.mp hu).1) (hgspin_le u) (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
        (fun v hv => by rw [norm_mul]; exact (mul_le_mul (hb v (Finset.mem_filter.mp hv).1) (hgspin_le v) (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
    exact (mul_le_mul hps1 hq (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ su_re : Bool, ‖∑ su_im : Bool, ∑ sv_re : Bool, ∑ j : Fin 3, _‖
      ≤ ∑ _su_re : Bool, (12 * (C₀ * B_rhs)) := Finset.sum_le_sum (fun su_re _ =>
        (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun su_im _ =>
          (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun sv_re _ =>
            (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hpiece su_re su_im sv_re j)).trans_eq
              (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul])))).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; ring)))
    _ = 24 * C₀ * B_rhs := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; ring

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
