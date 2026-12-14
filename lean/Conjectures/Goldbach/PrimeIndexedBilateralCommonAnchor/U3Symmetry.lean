import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.U3Linear
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.U3InverseBsg

/-!
# Quantitative symmetry for locally additive U³ frequencies

Adapted from the Goldbach-Proofs community module
`Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.U3InverseSymmetry`,
which formalizes Green and Tao, arXiv:math/0503014, §9. The private local
additivity, Cauchy–Schwarz and regular-shift lemmas below are reproduced
from that module. The refinement retains its symmetry argument and replaces
the inverse-square density bound by the fixed-radius logarithmic one.
-/

namespace BilateralAnchor

open MrtTt2018
open scoped Pointwise

noncomputable section

private lemma locAdd_sub {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ} {M : ZMod P → ZMod P}
    (hadd : IsLocAdd S ρ M) (hneg : ∀ x ∈ BohrSet S ρ, M (-x) = -M x)
    {x y : ZMod P} (hx : x ∈ BohrSet S ρ) (hy : y ∈ BohrSet S ρ) (hxy : x - y ∈ BohrSet S ρ) :
    M (x - y) = M x - M y := by
  rw [sub_eq_add_neg, hadd x hx (-y) (neg_mem_bohrSet hy) (by rwa [← sub_eq_add_neg]),
    hneg y hy, ← sub_eq_add_neg]

private lemma locAdd_nsmul {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    {M : ZMod P → ZMod P} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hadd : IsLocAdd S (1 / 4) M) (hzero : M 0 = 0)
    {m : ℕ} (hm : 1 ≤ m) {u : ZMod P} (hu : u ∈ BohrSet S (ρ / (m : ℝ))) :
    ∀ k : ℕ, k ≤ m → k • u ∈ BohrSet S (((k : ℝ) / (m : ℝ)) * ρ) ∧ M (k • u) = (k : ZMod P) * M u := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  intro k; induction k with
  | zero =>
    intro _; simp only [zero_nsmul, Nat.cast_zero, zero_div, zero_mul, hzero]
    exact ⟨zero_mem_bohrSet S le_rfl, trivial⟩
  | succ j ih =>
    intro hjm
    obtain ⟨hjB, hjM⟩ := ih (Nat.le_of_succ_le hjm)
    have hstep : (j + 1) • u ∈ BohrSet S ((((j + 1 : ℕ) : ℝ) / (m : ℝ)) * ρ) := by
      rw [succ_nsmul]
      have ha := add_mem_bohrSet hjB hu
      rwa [show ((j : ℝ) / (m : ℝ)) * ρ + ρ / (m : ℝ) = (((j + 1 : ℕ) : ℝ) / (m : ℝ)) * ρ by
        push_cast; field_simp [hmR.ne']] at ha
    have hj_le : ((j : ℝ) / (m : ℝ)) * ρ ≤ 1 / 4 := by
      have h1 : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast Nat.le_of_succ_le hjm)
      nlinarith
    have h1_le : ρ / (m : ℝ) ≤ 1 / 4 := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h2 : ρ / (m : ℝ) ≤ ρ := div_le_self hρ0.le h1
      linarith
    have hj1_le : (((j + 1 : ℕ) : ℝ) / (m : ℝ)) * ρ ≤ 1 / 4 := by
      have h1 : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hjm)
      nlinarith
    refine ⟨hstep, ?_⟩
    rw [succ_nsmul, hadd (j • u) (bohrSet_mono S hj_le hjB) u (bohrSet_mono S h1_le hu)
      (bohrSet_mono S hj1_le (by rw [← succ_nsmul]; exact hstep)), hjM]
    push_cast; ring

private lemma torusDist_eq_abs_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    torusDist t = |t| := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢; exact torusDist_of_nonneg_of_le_half h ht
  · rw [abs_of_neg h] at ht ⊢
    rw [← torusDist_neg]; exact torusDist_of_nonneg_of_le_half (by linarith) ht

private lemma zmod_val_nat_mul_div_sub (P : ℕ) [NeZero P] (z : ZMod P) :
    ∀ k : ℕ, ∃ q : ℤ, (((k : ZMod P) * z).val : ℝ) / (P : ℝ) =
      (k : ℝ) * (((z.val : ℝ) / (P : ℝ)) - (round ((z.val : ℝ) / (P : ℝ)) : ℝ)) + (q : ℝ)
  | 0 => ⟨0, by simp⟩
  | j + 1 => by
    obtain ⟨q, hq⟩ := zmod_val_nat_mul_div_sub P z j
    obtain ⟨q', hq'⟩ := zmod_val_add_div_sub P ((j : ZMod P) * z) z
    refine ⟨q + q' + round ((z.val : ℝ) / (P : ℝ)), ?_⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hq', hq]
    push_cast; ring

private lemma torusDist_nsmul_shrink {P : ℕ} [NeZero P] {z : ZMod P} {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hk : ∀ k : ℕ, 1 ≤ k → k ≤ m → torusDist ((((k : ZMod P) * z).val : ℝ) / (P : ℝ)) ≤ ε) :
    torusDist ((z.val : ℝ) / (P : ℝ)) ≤ ε / (m : ℝ) := by
  set t : ℝ := (z.val : ℝ) / (P : ℝ) - (round ((z.val : ℝ) / (P : ℝ)) : ℝ)
  have ht_eq : |t| = torusDist ((z.val : ℝ) / (P : ℝ)) := rfl
  have ht1 : |t| ≤ ε := by
    have h1 := hk 1 le_rfl hm; simpa [ht_eq] using h1
  have hind : ∀ k : ℕ, k ≤ m → (k : ℝ) * |t| ≤ ε := by
    intro k; induction k with
    | zero => intro _; simp [hε0.le]
    | succ j ih =>
      intro hjm
      have hj := ih (Nat.le_of_succ_le hjm)
      have hle_half : |(((j + 1 : ℕ) : ℝ) * t)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
      obtain ⟨q, hq⟩ := zmod_val_nat_mul_div_sub P z (j + 1)
      have htd : torusDist ((((j + 1 : ℕ) : ℝ) * t)) ≤ ε := by
        have h := hk (j + 1) (Nat.succ_pos j) hjm
        rwa [hq, torusDist_add_int] at h
      rw [torusDist_eq_abs_of_abs_le_half hle_half, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at htd
      exact htd
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [← ht_eq, le_div_iff₀ hmR, mul_comm]
  exact hind m le_rfl

private lemma symm_cs_step1 {P : ℕ} [NeZero P] {S₂ : Finset (ZMod P)} {ρ₁ : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ 1 / 64) {M : ZMod P → ZMod P}
    (hM_add : IsLocAdd S₂ (1 / 4) M) (hM_neg : ∀ x ∈ BohrSet S₂ (1 / 4), M (-x) = -M x)
    {f : ZMod P → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (((BohrSet S₂ ρ₁).card : ℝ)⁻¹ *
        ∑ h ∈ BohrSet S₂ ρ₁, ‖dft P (diffOp h f) (M h)‖ ^ 2) ^ 2 ≤
      ((BohrSet S₂ ρ₁).card : ℝ)⁻¹ ^ 2 *
        ‖∑ a₁ ∈ BohrSet S₂ ρ₁, ∑ a₂ ∈ BohrSet S₂ ρ₁,
          starRingEnd ℂ (dft P (diffOp a₁ f) (M a₁)) *
          dft P (diffOp a₂ f) (M a₂) *
          starRingEnd ℂ (dft P (diffOp (a₂ - a₁) f) (M (a₂ - a₁))) *
          eP P (-M (a₂ - a₁) * a₁)‖ := by
  set B₁ : Finset (ZMod P) := BohrSet S₂ ρ₁
  let c : ZMod P → ℂ := fun h => dft P (diffOp h f) (M h)
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hB₁ : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S₂ hρ₁0.le)
  set S : ℝ := (B₁.card : ℝ)⁻¹ * ∑ h ∈ B₁, ‖c h‖ ^ 2
  have hS0 : 0 ≤ S := mul_nonneg (inv_nonneg.mpr hB₁.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let G : ZMod P → ℂ := fun x =>
    (B₁.card : ℂ)⁻¹ * ∑ h ∈ B₁, starRingEnd ℂ (c h) * starRingEnd ℂ (f (x + h)) * eP P (-M h * x)
  have hSC : (S : ℂ) = (P : ℂ)⁻¹ * ∑ x : ZMod P, f x * G x := by
    dsimp only [S]
    push_cast
    simp_rw [← Complex.ofReal_pow]
    have hnorm : ∀ h : ZMod P, ((‖c h‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (c h) * c h := fun h => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hnorm]
    have hexp : ∑ h ∈ B₁, starRingEnd ℂ (c h) * c h =
        (P : ℂ)⁻¹ * ∑ x : ZMod P, ∑ h ∈ B₁,
          f x * (starRingEnd ℂ (c h) * starRingEnd ℂ (f (x + h)) * eP P (-M h * x)) := by
      have h1 : ∑ h ∈ B₁, starRingEnd ℂ (c h) * c h =
          (P : ℂ)⁻¹ * ∑ h ∈ B₁, ∑ x : ZMod P,
            f x * (starRingEnd ℂ (c h) * starRingEnd ℂ (f (x + h)) * eP P (-M h * x)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
        dsimp only [c, dft, diffOp]
        rw [← mul_assoc, mul_comm (starRingEnd ℂ _), mul_assoc, Finset.mul_sum]
        refine congrArg ((P : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => by ring)
      rw [h1, Finset.sum_comm]
    rw [hexp, ← mul_assoc, mul_comm ((B₁.card : ℂ)⁻¹), mul_assoc]
    refine congrArg ((P : ℂ)⁻¹ * ·) ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [G]; rw [← mul_assoc, mul_comm (f x), mul_assoc, ← Finset.mul_sum]
  have hS_le : S ≤ (P : ℝ)⁻¹ * ∑ x : ZMod P, ‖G x‖ := by
    have h1 : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0]
    rw [h1, hSC, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hP.le)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hf x)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod P))
    (fun _ => (1 : ℝ)) (fun x => ‖G x‖)
  have hS2 : S ^ 2 ≤ (P : ℝ)⁻¹ * ∑ x : ZMod P, ‖G x‖ ^ 2 := by
    have hPcard : ∑ _x : ZMod P, (1 : ℝ) ^ 2 = (P : ℝ) := by simp [ZMod.card P]
    rw [hPcard] at hcs
    calc S ^ 2 ≤ ((P : ℝ)⁻¹ * ∑ x : ZMod P, ‖G x‖) ^ 2 := pow_le_pow_left₀ hS0 hS_le 2
      _ = (P : ℝ)⁻¹ ^ 2 * (∑ x : ZMod P, ‖G x‖) ^ 2 := by ring
      _ ≤ (P : ℝ)⁻¹ ^ 2 * ((P : ℝ) * ∑ x : ZMod P, ‖G x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by simpa using hcs) (by positivity)
      _ = (P : ℝ)⁻¹ * ∑ x : ZMod P, ‖G x‖ ^ 2 := by field_simp [hP.ne']
  have hexpand : (((P : ℝ)⁻¹ * ∑ x : ZMod P, ‖G x‖ ^ 2 : ℝ) : ℂ) =
      (B₁.card : ℂ)⁻¹ ^ 2 * ∑ a₁ ∈ B₁, ∑ a₂ ∈ B₁,
        starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (c (a₂ - a₁)) * eP P (-M (a₂ - a₁) * a₁) := by
    push_cast; simp_rw [← Complex.ofReal_pow]
    have hGx : ∀ x : ZMod P, ((‖G x‖ ^ 2 : ℝ) : ℂ) =
        (B₁.card : ℂ)⁻¹ ^ 2 * ∑ a₁ ∈ B₁, ∑ a₂ ∈ B₁,
          starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (f (x + a₁)) * f (x + a₂) *
            eP P ((M a₂ - M a₁) * x) := fun x => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp only [G]
      rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      have hfac :
          ((B₁.card : ℂ)⁻¹ * ∑ a₁ ∈ B₁, starRingEnd ℂ (c a₁) * starRingEnd ℂ (f (x + a₁)) * eP P (-M a₁ * x)) *
          ((B₁.card : ℂ)⁻¹ * ∑ a₂ ∈ B₁, starRingEnd ℂ (starRingEnd ℂ (c a₂) * starRingEnd ℂ (f (x + a₂)) * eP P (-M a₂ * x))) =
          (B₁.card : ℂ)⁻¹ ^ 2 *
            ((∑ a₁ ∈ B₁, starRingEnd ℂ (c a₁) * starRingEnd ℂ (f (x + a₁)) * eP P (-M a₁ * x)) *
             (∑ a₂ ∈ B₁, c a₂ * f (x + a₂) * eP P (M a₂ * x))) := by
        have hst : ∀ a₂ : ZMod P,
            starRingEnd ℂ (starRingEnd ℂ (c a₂) * starRingEnd ℂ (f (x + a₂)) * eP P (-M a₂ * x)) =
            c a₂ * f (x + a₂) * eP P (M a₂ * x) := fun a₂ => by
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, star_eP, neg_mul, neg_neg]
        simp_rw [hst]; ring
      rw [hfac]; refine congrArg ((B₁.card : ℂ)⁻¹ ^ 2 * ·) ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
      have he : eP P (-M a₁ * x) * eP P (M a₂ * x) = eP P ((M a₂ - M a₁) * x) := by
        rw [← eP_add]; exact congrArg (eP P) (by ring)
      linear_combination starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (f (x + a₁)) * f (x + a₂) * he
    simp_rw [hGx]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((P : ℂ)⁻¹), mul_assoc]
    refine congrArg ((B₁.card : ℂ)⁻¹ ^ 2 * ·) ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
    have ha1 : a₁ ∈ BohrSet S₂ (1 / 4) := bohrSet_mono S₂ (by linarith) ha₁
    have ha2 : a₂ ∈ BohrSet S₂ (1 / 4) := bohrSet_mono S₂ (by linarith) ha₂
    have ha12 : a₂ - a₁ ∈ BohrSet S₂ (1 / 4) :=
      bohrSet_mono S₂ (by linarith) (sub_mem_bohrSet ha₂ ha₁)
    have hMsub : M a₂ - M a₁ = M (a₂ - a₁) := (locAdd_sub hM_add hM_neg ha2 ha1 ha12).symm
    rw [hMsub, ← sum_sub_right_zmod (fun x =>
      starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (f (x + a₁)) * f (x + a₂) * eP P (M (a₂ - a₁) * x)) a₁]
    have hpull : ∑ y : ZMod P, starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (f (y - a₁ + a₁)) *
          f (y - a₁ + a₂) * eP P (M (a₂ - a₁) * (y - a₁)) =
        starRingEnd ℂ (c a₁) * c a₂ * eP P (-M (a₂ - a₁) * a₁) *
          ∑ y : ZMod P, starRingEnd ℂ (diffOp (a₂ - a₁) f y) * eP P (M (a₂ - a₁) * y) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      unfold diffOp
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, sub_add_cancel]
      have he : eP P (M (a₂ - a₁) * (y - a₁)) = eP P (-M (a₂ - a₁) * a₁) * eP P (M (a₂ - a₁) * y) := by
        rw [← eP_add]; exact congrArg (eP P) (by ring)
      rw [show y - a₁ + a₂ = y + (a₂ - a₁) by ring]
      linear_combination starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (f y) * f (y + (a₂ - a₁)) * he
    rw [hpull]
    have hst : starRingEnd ℂ (c (a₂ - a₁)) =
        (P : ℂ)⁻¹ * ∑ y : ZMod P, starRingEnd ℂ (diffOp (a₂ - a₁) f y) * eP P (M (a₂ - a₁) * y) :=
      star_dft P (diffOp (a₂ - a₁) f) (M (a₂ - a₁))
    rw [hst]; ring
  have hnorm_eq : (P : ℝ)⁻¹ * ∑ x : ZMod P, ‖G x‖ ^ 2 =
      ((B₁.card : ℝ)⁻¹ ^ 2) * ‖∑ a₁ ∈ B₁, ∑ a₂ ∈ B₁,
        starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (c (a₂ - a₁)) * eP P (-M (a₂ - a₁) * a₁)‖ := by
    have hnn : 0 ≤ (P : ℝ)⁻¹ * ∑ x : ZMod P, ‖G x‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hP.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc (P : ℝ)⁻¹ * ∑ x : ZMod P, ‖G x‖ ^ 2
        = ‖(((P : ℝ)⁻¹ * ∑ x : ZMod P, ‖G x‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = _ := by rw [hexpand, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  exact hS2.trans_eq hnorm_eq

private lemma symm_cs_step2_and_3 {P : ℕ} [NeZero P] {S₂ : Finset (ZMod P)} {ρ₁ : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ 1 / 64) {M : ZMod P → ZMod P}
    (hM_add : IsLocAdd S₂ (1 / 4) M) (hM_neg : ∀ x ∈ BohrSet S₂ (1 / 4), M (-x) = -M x)
    (c : ZMod P → ℂ) (hc : ∀ h, ‖c h‖ ≤ 1) :
    ‖∑ a₁ ∈ BohrSet S₂ ρ₁, ∑ a₂ ∈ BohrSet S₂ ρ₁,
        starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (c (a₂ - a₁)) *
          eP P (-M (a₂ - a₁) * a₁)‖ ^ 4 ≤
      ((BohrSet S₂ (2 * ρ₁)).card : ℝ) ^ 4 * ((BohrSet S₂ ρ₁).card : ℝ) *
        ∑ w ∈ BohrSet S₂ ρ₁, ∑ w' ∈ BohrSet S₂ ρ₁,
          ‖∑ u ∈ BohrSet S₂ ρ₁, eP P (M (w - w') * u - M u * (w - w'))‖ := by
  classical
  set B₁ : Finset (ZMod P) := BohrSet S₂ ρ₁
  set B₂ : Finset (ZMod P) := BohrSet S₂ (2 * ρ₁)
  set T : ℝ := ‖∑ a₁ ∈ B₁, ∑ a₂ ∈ B₁,
    starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (c (a₂ - a₁)) * eP P (-M (a₂ - a₁) * a₁)‖
  let K : ZMod P → ℂ := fun h =>
    ∑ a₁ ∈ B₁.filter (fun a => a + h ∈ B₁), starRingEnd ℂ (c a₁) * c (a₁ + h) * eP P (-M h * a₁)
  have hT_rew : ∑ a₁ ∈ B₁, ∑ a₂ ∈ B₁,
        starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (c (a₂ - a₁)) * eP P (-M (a₂ - a₁) * a₁) =
      ∑ h ∈ B₂, starRingEnd ℂ (c h) * K h := by
    have hfib : ∀ a₁ ∈ B₁,
        ∑ a₂ ∈ B₁, starRingEnd ℂ (c a₁) * c a₂ * starRingEnd ℂ (c (a₂ - a₁)) * eP P (-M (a₂ - a₁) * a₁) =
        ∑ h ∈ B₂, if a₁ + h ∈ B₁ then
          starRingEnd ℂ (c h) * (starRingEnd ℂ (c a₁) * c (a₁ + h) * eP P (-M h * a₁)) else 0 := fun a₁ ha₁ => by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun a₂ => a₂ - a₁) ?_ (fun _ _ _ _ h => sub_left_inj.mp h) ?_ ?_
      · intro a₂ ha₂
        have hmem : a₂ - a₁ ∈ B₂ := by
          have := sub_mem_bohrSet (Finset.mem_coe.mp ha₂) ha₁; rwa [show ρ₁ + ρ₁ = 2 * ρ₁ by ring] at this
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem, by simpa using Finset.mem_coe.mp ha₂⟩)
      · intro h hh
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hh)
        exact ⟨a₁ + h, Finset.mem_coe.mpr h1.2, by ring⟩
      · intro a₂ _; rw [add_sub_cancel]; ring
    rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    dsimp only [K]; rw [Finset.mul_sum, Finset.sum_filter]
  have hT_le : T ≤ ∑ h ∈ B₂, ‖K h‖ := by
    dsimp only [T]; rw [hT_rew]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    rw [norm_mul, starRingEnd_apply, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc h)
  have hT2 : T ^ 2 ≤ (B₂.card : ℝ) * ∑ h ∈ B₂, ‖K h‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq B₂ (fun _ => (1 : ℝ)) (fun h => ‖K h‖)
    calc T ^ 2 ≤ (∑ h ∈ B₂, ‖K h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hT_le 2
      _ ≤ (B₂.card : ℝ) * ∑ h ∈ B₂, ‖K h‖ ^ 2 := by simpa using hcs
  let As : ZMod P → ZMod P → ℂ := fun s u =>
    if s - u ∈ B₁ then starRingEnd ℂ (c u) * starRingEnd ℂ (c (s - u)) * eP P (M u * u - M s * u) else 0
  let Cs : ZMod P → ZMod P → ℂ := fun s w =>
    if s - w ∈ B₁ then c w * c (s - w) * eP P (M s * w - M w * w) else 0
  have hAs_le : ∀ s u, ‖As s u‖ ≤ 1 := fun s u => by
    dsimp only [As]; split_ifs
    · rw [norm_mul, norm_mul, norm_eP, mul_one, starRingEnd_apply, norm_star, starRingEnd_apply, norm_star]
      nlinarith [hc u, hc (s - u), norm_nonneg (c u), norm_nonneg (c (s - u))]
    · simp
  have hCs_le : ∀ s w, ‖Cs s w‖ ≤ 1 := fun s w => by
    dsimp only [Cs]; split_ifs
    · rw [norm_mul, norm_mul, norm_eP, mul_one]
      nlinarith [hc w, hc (s - w), norm_nonneg (c w), norm_nonneg (c (s - w))]
    · simp
  have hK_reind : ((∑ h ∈ B₂, ‖K h‖ ^ 2 : ℝ) : ℂ) =
      ∑ s ∈ B₂, ∑ u ∈ B₁, As s u * ∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w) := by
    push_cast; simp_rw [← Complex.ofReal_pow]
    set Q1 : Finset (ZMod P × ZMod P × ZMod P) :=
      (B₂ ×ˢ (B₁ ×ˢ B₁)).filter fun t => t.2.1 + t.1 ∈ B₁ ∧ t.2.2 + t.1 ∈ B₁
    set Q2 : Finset (ZMod P × ZMod P × ZMod P) :=
      (B₂ ×ˢ (B₁ ×ˢ B₁)).filter fun t => t.1 - t.2.1 ∈ B₁ ∧ t.1 - t.2.2 ∈ B₁
    have hL : ∑ h ∈ B₂, ((‖K h‖ ^ 2 : ℝ) : ℂ) =
        ∑ t ∈ Q1, starRingEnd ℂ (c t.2.1) * c (t.2.1 + t.1) * c t.2.2 *
          starRingEnd ℂ (c (t.2.2 + t.1)) * eP P (M t.1 * (t.2.2 - t.2.1)) := by
      have h1 : ∀ h ∈ B₂, ((‖K h‖ ^ 2 : ℝ) : ℂ) =
          ∑ a₁ ∈ B₁, ∑ a₂ ∈ B₁, if a₁ + h ∈ B₁ ∧ a₂ + h ∈ B₁ then
            starRingEnd ℂ (c a₁) * c (a₁ + h) * c a₂ * starRingEnd ℂ (c (a₂ + h)) *
              eP P (M h * (a₂ - a₁)) else 0 := fun h _ => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        dsimp only [K]; rw [map_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        by_cases h1' : a₁ + h ∈ B₁
        · simp only [h1', true_and, ↓reduceIte]
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          by_cases h2' : a₂ + h ∈ B₁
          · simp only [h2', ↓reduceIte, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, star_eP]
            have he : eP P (-M h * a₁) * eP P (-(-M h * a₂)) = eP P (M h * (a₂ - a₁)) := by
              rw [← eP_add]; exact congrArg (eP P) (by ring)
            linear_combination starRingEnd ℂ (c a₁) * c (a₁ + h) * c a₂ * starRingEnd ℂ (c (a₂ + h)) * he
          · simp only [h2', ↓reduceIte]
        · simp only [h1', false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl h1]
      dsimp only [Q1]
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_congr rfl fun _ _ => Finset.sum_product _ _ _]
    have hR : ∑ s ∈ B₂, ∑ u ∈ B₁, As s u * ∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w) =
        ∑ t ∈ Q2, starRingEnd ℂ (c t.2.1) * starRingEnd ℂ (c (t.1 - t.2.1)) *
          c t.2.2 * c (t.1 - t.2.2) *
          eP P ((M t.2.1 * t.2.1 - M t.1 * t.2.1) + (M t.1 * t.2.2 - M t.2.2 * t.2.2) +
            (M t.2.2 * t.2.1 - M t.2.1 * t.2.2)) := by
      dsimp only [Q2]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [As, Cs]
      by_cases hsu : s - u ∈ B₁ <;> by_cases hsw : s - w ∈ B₁ <;>
        simp only [hsu, hsw, and_self, and_false, false_and, ↓reduceIte, zero_mul, mul_zero]
      have he : eP P (M u * u - M s * u) * (eP P (M s * w - M w * w) * eP P (M w * u - M u * w)) =
          eP P ((M u * u - M s * u) + (M s * w - M w * w) + (M w * u - M u * w)) := by
        rw [← eP_add, ← eP_add]; exact congrArg (eP P) (by ring)
      linear_combination starRingEnd ℂ (c u) * starRingEnd ℂ (c (s - u)) * c w * c (s - w) * he
    rw [hL, hR]
    refine Finset.sum_nbij (fun t => (t.2.1 + t.2.2 + t.1, t.2.1, t.2.2)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Q1, Q2, Finset.mem_filter, Finset.mem_product] at ht ⊢
      have hs : t.2.1 + t.2.2 + t.1 ∈ B₂ := by
        have := add_mem_bohrSet ht.1.2.1 ht.2.2
        rwa [show ρ₁ + ρ₁ = 2 * ρ₁ by ring, show t.2.1 + (t.2.2 + t.1) = t.2.1 + t.2.2 + t.1 by ring] at this
      exact ⟨⟨hs, ht.1.2.1, ht.1.2.2⟩,
        by rw [show t.2.1 + t.2.2 + t.1 - t.2.1 = t.2.2 + t.1 by ring]; exact ht.2.2,
        by rw [show t.2.1 + t.2.2 + t.1 - t.2.2 = t.2.1 + t.1 by ring]; exact ht.2.1⟩
    · intro t₁ _ t₂ _ h
      rcases t₁ with ⟨h1, u1, w1⟩; rcases t₂ with ⟨h2, u2, w2⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hs, rfl, rfl⟩
      have hh : h1 = h2 := by linear_combination hs
      rw [hh]
    · intro t ht
      simp only [Finset.mem_coe, Q2, Finset.mem_filter, Finset.mem_product] at ht
      refine ⟨(t.1 - t.2.1 - t.2.2, t.2.1, t.2.2), ?_, Prod.ext (by dsimp; ring) (Prod.ext rfl rfl)⟩
      simp only [Finset.mem_coe, Q1, Finset.mem_filter, Finset.mem_product]
      have hh : t.1 - t.2.1 - t.2.2 ∈ B₂ := by
        have := sub_mem_bohrSet ht.2.2 ht.1.2.1
        rwa [show ρ₁ + ρ₁ = 2 * ρ₁ by ring, show t.1 - t.2.2 - t.2.1 = t.1 - t.2.1 - t.2.2 by ring] at this
      exact ⟨⟨hh, ht.1.2.1, ht.1.2.2⟩,
        by rw [show t.2.1 + (t.1 - t.2.1 - t.2.2) = t.1 - t.2.2 by ring]; exact ht.2.2,
        by rw [show t.2.2 + (t.1 - t.2.1 - t.2.2) = t.1 - t.2.1 by ring]; exact ht.2.1⟩
    · intro t ht
      simp only [Q1, Finset.mem_filter, Finset.mem_product] at ht
      rcases t with ⟨h, u, w⟩; dsimp only at ht ⊢
      set s : ZMod P := u + w + h
      have hu4 : u ∈ BohrSet S₂ (1 / 4) := bohrSet_mono S₂ (by linarith) ht.1.2.1
      have hw4 : w ∈ BohrSet S₂ (1 / 4) := bohrSet_mono S₂ (by linarith) ht.1.2.2
      have hwh4 : w + h ∈ BohrSet S₂ (1 / 4) := bohrSet_mono S₂ (by linarith) ht.2.2
      have hs4 : s ∈ BohrSet S₂ (1 / 4) := bohrSet_mono S₂ (by linarith : ρ₁ + ρ₁ ≤ 1 / 4) (by
        have := add_mem_bohrSet ht.1.2.1 ht.2.2
        rwa [show u + (w + h) = s by dsimp [s]; ring] at this)
      have hh4 : h ∈ BohrSet S₂ (1 / 4) := bohrSet_mono S₂ (by linarith) ht.1.1
      have hMs : M s = M u + M w + M h := by
        have h1 : M s = M u + M (w + h) := by
          rw [show s = u + (w + h) by dsimp [s]; ring]
          exact hM_add u hu4 (w + h) hwh4 (by rwa [← show s = u + (w + h) by dsimp [s]; ring])
        have h2 : M (w + h) = M w + M h := hM_add w hw4 h hh4 hwh4
        rw [h1, h2]; ring
      have he : M h * (w - u) = (M u * u - M s * u) + (M s * w - M w * w) + (M w * u - M u * w) := by
        rw [hMs]; ring
      rw [show s - u = w + h by dsimp [s]; ring, show s - w = u + h by dsimp [s]; ring, he]
      ring
  have hK_le : ∑ h ∈ B₂, ‖K h‖ ^ 2 ≤
      ∑ s ∈ B₂, ∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖ := by
    have hnn : 0 ≤ ∑ h ∈ B₂, ‖K h‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [show ∑ h ∈ B₂, ‖K h‖ ^ 2 = ‖((∑ h ∈ B₂, ‖K h‖ ^ 2 : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn], hK_reind]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun u _ => ?_))
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hAs_le s u)
  have hcs3 :
      (∑ s ∈ B₂, ∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖) ^ 2 ≤
      ((B₂.card : ℝ) * (B₁.card : ℝ)) *
        ∑ s ∈ B₂, ∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (B₂ ×ˢ B₁) (fun _ => (1 : ℝ))
      (fun p => ‖∑ w ∈ B₁, Cs p.1 w * eP P (M w * p.2 - M p.2 * w)‖)
    simp only [one_pow, Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one,
      Nat.cast_mul, one_mul, Finset.sum_product] at h
    exact h
  have hinner : ∀ s ∈ B₂,
      ∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖ ^ 2 ≤
      ∑ w ∈ B₁, ∑ w' ∈ B₁, ‖∑ u ∈ B₁, eP P (M (w - w') * u - M u * (w - w'))‖ := fun s _ => by
    have hC : ((∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖ ^ 2 : ℝ) : ℂ) =
        ∑ w ∈ B₁, ∑ w' ∈ B₁, Cs s w * starRingEnd ℂ (Cs s w') *
          ∑ u ∈ B₁, eP P (M (w - w') * u - M u * (w - w')) := by
      push_cast; simp_rw [← Complex.ofReal_pow]
      have hterm : ∀ u ∈ B₁, ((‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖ ^ 2 : ℝ) : ℂ) =
          ∑ w ∈ B₁, ∑ w' ∈ B₁, Cs s w * starRingEnd ℂ (Cs s w') *
            eP P (M (w - w') * u - M u * (w - w')) := fun u _ => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' hw' => ?_
        rw [map_mul, star_eP]
        have hw4 := bohrSet_mono S₂ (by linarith : ρ₁ ≤ 1 / 4) hw
        have hw'4 := bohrSet_mono S₂ (by linarith : ρ₁ ≤ 1 / 4) hw'
        have hww'4 := bohrSet_mono S₂ (by linarith : ρ₁ + ρ₁ ≤ 1 / 4) (sub_mem_bohrSet hw hw')
        have hMsub := locAdd_sub hM_add hM_neg hw4 hw'4 hww'4
        have he : eP P (M w * u - M u * w) * eP P (-(M w' * u - M u * w')) =
            eP P (M (w - w') * u - M u * (w - w')) := by
          rw [← eP_add, hMsub]; exact congrArg (eP P) (by ring)
        linear_combination Cs s w * starRingEnd ℂ (Cs s w') * he
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [Finset.mul_sum]
    have hnn : 0 ≤ ∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [show ∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖ ^ 2 =
        ‖((∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖ ^ 2 : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn], hC]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun w' _ => ?_))
    rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
    have h1 : ‖Cs s w‖ * ‖Cs s w'‖ ≤ 1 := by
      nlinarith [hCs_le s w, hCs_le s w', norm_nonneg (Cs s w), norm_nonneg (Cs s w')]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  calc T ^ 4 = (T ^ 2) ^ 2 := by ring
    _ ≤ ((B₂.card : ℝ) * ∑ s ∈ B₂, ∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg T) (hT2.trans (mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg _))) 2
    _ = (B₂.card : ℝ) ^ 2 * (∑ s ∈ B₂, ∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖) ^ 2 := by ring
    _ ≤ (B₂.card : ℝ) ^ 2 * (((B₂.card : ℝ) * (B₁.card : ℝ)) *
          ∑ s ∈ B₂, ∑ u ∈ B₁, ‖∑ w ∈ B₁, Cs s w * eP P (M w * u - M u * w)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs3 (sq_nonneg _)
    _ ≤ (B₂.card : ℝ) ^ 2 * (((B₂.card : ℝ) * (B₁.card : ℝ)) *
          ((B₂.card : ℝ) * ∑ w ∈ B₁, ∑ w' ∈ B₁, ‖∑ u ∈ B₁, eP P (M (w - w') * u - M u * (w - w'))‖)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg _)
        exact (Finset.sum_le_sum fun s hs => hinner s hs).trans_eq (by simp)
    _ = (B₂.card : ℝ) ^ 4 * (B₁.card : ℝ) *
          ∑ w ∈ B₁, ∑ w' ∈ B₁, ‖∑ u ∈ B₁, eP P (M (w - w') * u - M u * (w - w'))‖ := by ring

private lemma regular_bohr_shift_torusDist {P : ℕ} [NeZero P] {S₂ : Finset (ZMod P)} {ρ₁ κ₁ c₆ : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ 1 / 64) (hreg : IsRegularBohr S₂ ρ₁)
    (hκ₁0 : 0 < κ₁) (hκ₁_half : κ₁ ≤ 1 / 2) (hκ₁_1 : 100 * (S₂.card : ℝ) * κ₁ ≤ 1)
    (hc₆ : 0 < c₆) (hκ₁_c : 100 * (S₂.card : ℝ) * κ₁ ≤ c₆ / 320)
    {M : ZMod P → ZMod P} (hM_add : IsLocAdd S₂ (1 / 4) M)
    {v : ZMod P} (_hv : v ∈ BohrSet S₂ (2 * ρ₁))
    (hv_large : c₆ / 2 ≤ ((BohrSet S₂ ρ₁).card : ℝ)⁻¹ *
      ‖∑ u ∈ BohrSet S₂ ρ₁, eP P (M v * u - M u * v)‖)
    {a : ZMod P} (ha : a ∈ BohrSet S₂ (κ₁ * ρ₁)) :
    torusDist (((M v * a - M a * v).val : ℝ) / (P : ℝ)) ≤ 1 / 320 := by
  classical
  set B₁ : Finset (ZMod P) := BohrSet S₂ ρ₁
  set Bin : Finset (ZMod P) := BohrSet S₂ (ρ₁ * (1 - κ₁))
  set Bsh : Finset (ZMod P) := B₁.image (· + a)
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S₂ hρ₁0.le)
  have hBin_sub1 : Bin ⊆ B₁ := bohrSet_mono S₂ (by nlinarith)
  have hBin_sub2 : Bin ⊆ Bsh := fun z hz => Finset.mem_image.mpr ⟨z - a, by
    have hs := sub_mem_bohrSet hz ha
    rwa [show ρ₁ * (1 - κ₁) + κ₁ * ρ₁ = ρ₁ by ring] at hs, sub_add_cancel z a⟩
  let g : ZMod P → ℂ := fun u => eP P (M v * u - M u * v)
  have hshift_eq : ∑ u ∈ B₁, g (u + a) = eP P (M v * a - M a * v) * ∑ u ∈ B₁, g u := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
    have ha1 : a ∈ BohrSet S₂ (1 / 4) := bohrSet_mono S₂ (by nlinarith) ha
    have hu1 : u ∈ BohrSet S₂ (1 / 4) := bohrSet_mono S₂ (by linarith) hu
    have hua1 : u + a ∈ BohrSet S₂ (1 / 4) := bohrSet_mono S₂ (by nlinarith) (add_mem_bohrSet hu ha)
    dsimp only [g]
    rw [hM_add u hu1 a ha1 hua1, ← eP_add]
    exact congrArg (eP P) (by ring)
  have hsum_img : ∑ u ∈ B₁, g (u + a) = ∑ z ∈ Bsh, g z :=
    (Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)).symm
  have hdiff_le : ‖(eP P (M v * a - M a * v) - 1) * ∑ u ∈ B₁, g u‖ ≤
      2 * ((B₁.card : ℝ) - (Bin.card : ℝ)) := by
    rw [sub_mul, one_mul, ← hshift_eq, hsum_img]
    have hsp : ∀ {U : Finset (ZMod P)}, Bin ⊆ U → ∑ z ∈ U, g z = ∑ z ∈ Bin, g z + ∑ z ∈ U \ Bin, g z := fun hU => by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hU]
    rw [hsp hBin_sub2, hsp hBin_sub1, add_sub_add_left_eq_sub]
    have hbnd : ∀ T : Finset (ZMod P), ‖∑ z ∈ T, g z‖ ≤ (T.card : ℝ) := fun T =>
      (norm_sum_le _ _).trans_eq (by simp [g, norm_eP])
    have hBsh_card : Bsh.card = B₁.card := Finset.card_image_of_injective B₁ (fun _ _ h => add_right_cancel h)
    have hc1 : ((Bsh \ Bin).card : ℝ) = (B₁.card : ℝ) - (Bin.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hBin_sub2, hBsh_card, Nat.cast_sub (Finset.card_le_card hBin_sub1)]
    have hc2 : ((B₁ \ Bin).card : ℝ) = (B₁.card : ℝ) - (Bin.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hBin_sub1, Nat.cast_sub (Finset.card_le_card hBin_sub1)]
    linarith [norm_sub_le (∑ z ∈ Bsh \ Bin, g z) (∑ z ∈ B₁ \ Bin, g z), hbnd (Bsh \ Bin), hbnd (B₁ \ Bin)]
  have hreg_b := hreg.2 (-κ₁) (by rwa [abs_neg, abs_of_pos hκ₁0]) (by rwa [abs_neg, abs_of_pos hκ₁0])
  rw [abs_neg, abs_of_pos hκ₁0, show ρ₁ * (1 + -κ₁) = ρ₁ * (1 - κ₁) by ring] at hreg_b
  have hsub_le : (B₁.card : ℝ) - (Bin.card : ℝ) ≤ (c₆ / 320) * (B₁.card : ℝ) := by
    have h1 : (B₁.card : ℝ) - (Bin.card : ℝ) ≤ 100 * (S₂.card : ℝ) * κ₁ * (B₁.card : ℝ) := by
      linarith [(abs_le.mp hreg_b).1]
    exact h1.trans (mul_le_mul_of_nonneg_right hκ₁_c hB₁_pos.le)
  have hsum_lb : (c₆ / 2) * (B₁.card : ℝ) ≤ ‖∑ u ∈ B₁, g u‖ := by
    have h := mul_le_mul_of_nonneg_right hv_large hB₁_pos.le
    rwa [mul_comm ((B₁.card : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hB₁_pos.ne', mul_one] at h
  rw [norm_mul] at hdiff_le
  have he_le : ‖eP P (M v * a - M a * v) - 1‖ ≤ 1 / 80 := by
    have hmul : ‖eP P (M v * a - M a * v) - 1‖ * ((c₆ / 2) * (B₁.card : ℝ)) ≤
        (1 / 80) * ((c₆ / 2) * (B₁.card : ℝ)) := by
      calc ‖eP P (M v * a - M a * v) - 1‖ * ((c₆ / 2) * (B₁.card : ℝ))
          ≤ ‖eP P (M v * a - M a * v) - 1‖ * ‖∑ u ∈ B₁, g u‖ :=
            mul_le_mul_of_nonneg_left hsum_lb (norm_nonneg _)
        _ ≤ 2 * ((B₁.card : ℝ) - (Bin.card : ℝ)) := hdiff_le
        _ ≤ 2 * ((c₆ / 320) * (B₁.card : ℝ)) := by linarith
        _ = (1 / 80) * ((c₆ / 2) * (B₁.card : ℝ)) := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  have h4 := four_mul_torusDist_le_norm_eR_sub_one (((M v * a - M a * v).val : ℝ) / (P : ℝ))
  change 4 * torusDist (((M v * a - M a * v).val : ℝ) / (P : ℝ)) ≤ ‖eP P (M v * a - M a * v) - 1‖ at h4
  linarith

/-- The density parameter in the symmetry step remains exponentially large in R. -/
private lemma symmetry_scales (R c : ℝ) (d : ℕ) (hR : 1 ≤ R) (hd : (d : ℝ) ≤ R)
    (hc : Real.exp (-R) ≤ c) :
    let q := ((c / (4 : ℝ) ^ d)^8 / (4 : ℝ)^(4*d)) / (4 : ℝ)^d
    let α := (q / 2) * (1 / 128 : ℝ)^d
    let κ := min (1 / (400 * ((d : ℝ) + 1))) (q / (32000 * ((d : ℝ) + 1)))
    1 + Real.log (1 / α) ≤ 100 * R ∧
      Real.exp (-(200 * R)) ≤ min (κ * (1 / 128)) (1 / 4) := by
  let q := ((c / (4 : ℝ)^d)^8 / (4 : ℝ)^(4*d)) / (4 : ℝ)^d
  have hc' := (Real.exp_pos _).trans_le hc
  have hq : 0 < q := by unfold q; positivity
  have hcLog : -R ≤ Real.log c := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hc
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h4 : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h128 : Real.log 128 ≤ 7 := by
    rw [show (128 : ℝ) = 2^7 by norm_num, Real.log_pow]
    push_cast
    linarith
  have h400 : Real.log 400 ≤ 9 := by
    refine (Real.log_le_log (by norm_num) (by norm_num : (400 : ℝ) ≤ 2^9)).trans ?_
    rw [Real.log_pow]
    push_cast
    linarith
  have h32000 : Real.log 32000 ≤ 15 := by
    refine (Real.log_le_log (by norm_num) (by norm_num : (32000 : ℝ) ≤ 2^15)).trans ?_
    rw [Real.log_pow]
    push_cast
    linarith
  have hdlog : Real.log ((d : ℝ) + 1) ≤ d := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (d : ℝ) + 1)]
  have hqlog : -(50 * R) ≤ Real.log q := by
    unfold q
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) d)]
  constructor
  · change 1 + Real.log (1 / (q / 2 * (1 / 128 : ℝ)^d)) ≤ 100 * R
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by norm_num), Real.log_pow, one_div, Real.log_inv]
    linarith [mul_le_mul_of_nonneg_left h128 (Nat.cast_nonneg (α := ℝ) d)]
  · change Real.exp (-(200 * R)) ≤ min
      (min (1 / (400 * ((d : ℝ) + 1))) (q / (32000 * ((d : ℝ) + 1))) * (1 / 128)) (1 / 4)
    rw [min_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 128)]
    refine le_min (le_min ?_ ?_) ?_
    · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_exp, Real.log_mul (by positivity) (by norm_num), one_div, Real.log_inv,
        Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv]
      linarith
    · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_exp, Real.log_mul (by positivity) (by norm_num),
        Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        one_div, Real.log_inv]
      linarith
    · apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
      rw [Real.log_exp, one_div, Real.log_inv]
      linarith

private lemma symmetry_bohr {P : ℕ} [NeZero P] (V : Finset (ZMod P))
    (α R : ℝ) (hα : 0 < α) (hV : α * P ≤ (V.card : ℝ)) (hR : 1 ≤ R)
    (hlog : 1 + Real.log (1 / α) ≤ 100 * R) :
    ∃ S : Finset (ZMod P), (S.card : ℝ) ≤ 10 ^ 47 * R ^ 5 ∧
      BohrSet S (1 / 4) ⊆ 2 • V - 2 • V := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hVp : (0 : ℝ) < V.card := (by positivity : 0 < α * P).trans_le hV
  obtain ⟨S, hs, hsub⟩ := quantitative_bogolyubov V
    (Finset.card_pos.mp (Nat.cast_pos.mp hVp))
  refine ⟨S, hs.trans ?_, hsub⟩
  let β := (V.card : ℝ) / P
  have hαβ : α ≤ β := (le_div_iff₀ hP).mpr hV
  have hβ : 0 < β := hα.trans_le hαβ
  have hβ1 : β ≤ 1 := by
    apply (div_le_one hP).mpr
    exact_mod_cast (show V.card ≤ P by simpa only [ZMod.card] using Finset.card_le_univ V)
  have hl : 1 + Real.log (1 / β) ≤ 100 * R :=
    (add_le_add le_rfl (Real.log_le_log (by positivity)
      (one_div_le_one_div_of_le hα hαβ))).trans hlog
  have hl' := Real.log_nonneg ((one_le_div hβ).mpr hβ1)
  have hr : 0 < R := by linarith
  calc
    _ ≤ 10 ^ 33 * (100 * R)^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by change 0 ≤ 1 + Real.log (1 / β); linarith) hl 5)
        (by positivity)
    _ ≤ _ := by nlinarith [pow_nonneg hr.le 5]

private lemma symmetry_extend {P : ℕ} [NeZero P] {S₂ V : Finset (ZMod P)} {ρ₁ : ℝ}
    (hρ₁_hi : ρ₁ ≤ 1 / 64) {M : ZMod P → ZMod P} (hM_add : IsLocAdd S₂ (1 / 4) M)
    (hM_neg : ∀ x ∈ BohrSet S₂ (1 / 4), M (-x) = -M x)
    (hvB : ∀ v ∈ V, v ∈ BohrSet S₂ (2 * ρ₁))
    {a v' : ZMod P}
    (htd_v : ∀ v ∈ V, torusDist (((M v * a - M a * v).val : ℝ) / (P : ℝ)) ≤ 1 / 320)
    (hv' : v' ∈ 2 • V - 2 • V) :
    torusDist (((M v' * a - M a * v').val : ℝ) / (P : ℝ)) ≤ 1 / 80 := by
  rcases Finset.mem_sub.mp hv' with ⟨p, hp, q, hq, rfl⟩
  rw [two_nsmul] at hp hq
  rcases Finset.mem_add.mp hp with ⟨v1, hv1, v2, hv2, rfl⟩
  rcases Finset.mem_add.mp hq with ⟨v3, hv3, v4, hv4, rfl⟩
  have hm4 : ∀ {r : ℝ} {z : ZMod P}, r ≤ 1 / 4 → z ∈ BohrSet S₂ r → z ∈ BohrSet S₂ (1 / 4) :=
    fun hr hz => bohrSet_mono S₂ hr hz
  have h12 : v1 + v2 ∈ BohrSet S₂ (4 * ρ₁) := by
    have := add_mem_bohrSet (hvB v1 hv1) (hvB v2 hv2); rwa [show 2 * ρ₁ + 2 * ρ₁ = 4 * ρ₁ by ring] at this
  have h34 : v3 + v4 ∈ BohrSet S₂ (4 * ρ₁) := by
    have := add_mem_bohrSet (hvB v3 hv3) (hvB v4 hv4); rwa [show 2 * ρ₁ + 2 * ρ₁ = 4 * ρ₁ by ring] at this
  have hall : v1 + v2 - (v3 + v4) ∈ BohrSet S₂ (8 * ρ₁) := by
    have := sub_mem_bohrSet h12 h34; rwa [show 4 * ρ₁ + 4 * ρ₁ = 8 * ρ₁ by ring] at this
  have hMlin : M (v1 + v2 - (v3 + v4)) = M v1 + M v2 - M v3 - M v4 := by
    rw [locAdd_sub hM_add hM_neg (hm4 (by linarith) h12) (hm4 (by linarith) h34) (hm4 (by linarith) hall),
      hM_add v1 (hm4 (by linarith) (hvB v1 hv1)) v2 (hm4 (by linarith) (hvB v2 hv2)) (hm4 (by linarith) h12),
      hM_add v3 (hm4 (by linarith) (hvB v3 hv3)) v4 (hm4 (by linarith) (hvB v4 hv4)) (hm4 (by linarith) h34)]
    ring
  have hEq : M (v1 + v2 - (v3 + v4)) * a - M a * (v1 + v2 - (v3 + v4)) =
      (M v1 * a - M a * v1) + (M v2 * a - M a * v2) +
      (-(M v3 * a - M a * v3)) + (-(M v4 * a - M a * v4)) := by
    rw [hMlin]; ring
  rw [hEq]
  calc torusDist ((((M v1 * a - M a * v1) + (M v2 * a - M a * v2) +
          -(M v3 * a - M a * v3) + -(M v4 * a - M a * v4)).val : ℝ) / (P : ℝ))
      ≤ torusDist (((M v1 * a - M a * v1).val : ℝ) / (P : ℝ)) +
        torusDist (((M v2 * a - M a * v2).val : ℝ) / (P : ℝ)) +
        torusDist (((-(M v3 * a - M a * v3)).val : ℝ) / (P : ℝ)) +
        torusDist (((-(M v4 * a - M a * v4)).val : ℝ) / (P : ℝ)) := by
        have t1 := torusDist_zmod_add_le P
          ((M v1 * a - M a * v1) + (M v2 * a - M a * v2) + -(M v3 * a - M a * v3))
          (-(M v4 * a - M a * v4))
        have t2 := torusDist_zmod_add_le P
          ((M v1 * a - M a * v1) + (M v2 * a - M a * v2)) (-(M v3 * a - M a * v3))
        have t3 := torusDist_zmod_add_le P (M v1 * a - M a * v1) (M v2 * a - M a * v2)
        linarith
    _ ≤ 1 / 320 + 1 / 320 + 1 / 320 + 1 / 320 := by
        rw [torusDist_zmod_neg, torusDist_zmod_neg]
        linarith [htd_v v1 hv1, htd_v v2 hv2, htd_v v3 hv3, htd_v v4 hv4]
    _ = 1 / 80 := by norm_num

private lemma symmetry_many {P : ℕ} [NeZero P] (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S₂ : Finset (ZMod P)) (M : ZMod P → ZMod P)
    (hM_add : IsLocAdd S₂ (1 / 4) M) (hM_neg : ∀ x ∈ BohrSet S₂ (1 / 4), M (-x) = -M x)
    (c_lin : ℝ) (hc_lin : 0 < c_lin) (ρ₁ : ℝ) (hρ₁_lo : 1 / 128 ≤ ρ₁) (hρ₁_hi : ρ₁ ≤ 1 / 64)
    (hcorr : c_lin / (4 : ℝ)^S₂.card ≤ ((BohrSet S₂ ρ₁).card : ℝ)⁻¹ *
      ∑ z ∈ BohrSet S₂ ρ₁, ‖dft P (diffOp z f) (M z)‖ ^ 2) :
    let q := ((c_lin / (4 : ℝ)^S₂.card)^8 / (4 : ℝ)^(4*S₂.card)) / (4 : ℝ)^S₂.card
    let V := (BohrSet S₂ (2 * ρ₁)).filter fun v =>
      q / 2 ≤ ((BohrSet S₂ ρ₁).card : ℝ)⁻¹ *
        ‖∑ u ∈ BohrSet S₂ ρ₁, eP P (M v * u - M u * v)‖
    ((q / 2) * (1 / 128 : ℝ)^S₂.card) * (P : ℝ) ≤ (V.card : ℝ) := by
  classical
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hρ₁0 : 0 < ρ₁ := by linarith
  let d₂ := S₂.card
  have hS₂_card : S₂.card ≤ d₂ := le_rfl
  set c₄ : ℝ := c_lin / (4 : ℝ) ^ d₂
  have hc₄ : 0 < c₄ := by positivity
  set c₅ : ℝ := c₄ ^ 8 / (4 : ℝ) ^ (4 * d₂)
  have hc₅ : 0 < c₅ := by positivity
  set c₆ : ℝ := c₅ / (4 : ℝ) ^ d₂
  have hc₆ : 0 < c₆ := by positivity
  set α₄ : ℝ := (c₆ / 2) * (1 / 128 : ℝ) ^ d₂
  have hα₄ : 0 < α₄ := by positivity
  set B₁ : Finset (ZMod P) := BohrSet S₂ ρ₁
  set B₂ : Finset (ZMod P) := BohrSet S₂ (2 * ρ₁)
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S₂ hρ₁0.le)
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S₂ (by linarith))
  have hc₄_le : c₄ ≤ (B₁.card : ℝ)⁻¹ * ∑ h ∈ B₁, ‖dft P (diffOp h f) (M h)‖ ^ 2 := by
    have h1 := hcorr
    have hpow : (4 : ℝ) ^ S₂.card ≤ (4 : ℝ) ^ d₂ := pow_le_pow_right₀ (by norm_num) hS₂_card
    exact (div_le_div_of_nonneg_left hc_lin.le (by positivity) hpow).trans h1
  let c : ZMod P → ℂ := fun h => dft P (diffOp h f) (M h)
  have hc_le : ∀ h, ‖c h‖ ≤ 1 := fun h => by
    have hsq := norm_dft_diffOp_sq_le_one hf h (M h)
    nlinarith [norm_nonneg (c h)]
  have hcs1 := symm_cs_step1 hρ₁0 hρ₁_hi hM_add hM_neg hf
  have hcs23 := symm_cs_step2_and_3 hρ₁0 hρ₁_hi hM_add hM_neg c hc_le
  have hdbl : (B₂.card : ℝ) ≤ (4 : ℝ) ^ d₂ * (B₁.card : ℝ) :=
    (bohrSet_card_double S₂ hρ₁0).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS₂_card) (Nat.cast_nonneg _))
  set Bsum : ℝ := ∑ w ∈ B₁, ∑ w' ∈ B₁, ‖∑ u ∈ B₁, eP P (M (w - w') * u - M u * (w - w'))‖
  have hBsum_lb : c₅ * (B₁.card : ℝ) ^ 3 ≤ Bsum := by
    have h8 : c₄ ^ 8 ≤ ((B₁.card : ℝ)⁻¹ ^ 8) * ((B₂.card : ℝ) ^ 4 * (B₁.card : ℝ) * Bsum) := by
      calc c₄ ^ 8 = (c₄ ^ 2) ^ 4 := by ring
        _ ≤ (((B₁.card : ℝ)⁻¹ * ∑ h ∈ B₁, ‖c h‖ ^ 2) ^ 2) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hc₄.le hc₄_le 2) 4
        _ ≤ (((B₁.card : ℝ)⁻¹ ^ 2) *
              ‖∑ a₁ ∈ B₁, ∑ a₂ ∈ B₁, starRingEnd ℂ (c a₁) * c a₂ *
                starRingEnd ℂ (c (a₂ - a₁)) * eP P (-M (a₂ - a₁) * a₁)‖) ^ 4 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs1 4
        _ = (B₁.card : ℝ)⁻¹ ^ 8 * ‖∑ a₁ ∈ B₁, ∑ a₂ ∈ B₁, starRingEnd ℂ (c a₁) * c a₂ *
              starRingEnd ℂ (c (a₂ - a₁)) * eP P (-M (a₂ - a₁) * a₁)‖ ^ 4 := by ring
        _ ≤ (B₁.card : ℝ)⁻¹ ^ 8 * ((B₂.card : ℝ) ^ 4 * (B₁.card : ℝ) * Bsum) :=
            mul_le_mul_of_nonneg_left hcs23 (by positivity)
    have hB2_pow : (B₂.card : ℝ) ^ 4 ≤ (4 : ℝ) ^ (4 * d₂) * (B₁.card : ℝ) ^ 4 := by
      calc (B₂.card : ℝ) ^ 4 ≤ ((4 : ℝ) ^ d₂ * (B₁.card : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdbl 4
        _ = (4 : ℝ) ^ (4 * d₂) * (B₁.card : ℝ) ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm d₂ 4]
    have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h8' : c₄ ^ 8 ≤ (4 : ℝ) ^ (4 * d₂) * (B₁.card : ℝ)⁻¹ ^ 3 * Bsum := by
      calc c₄ ^ 8 ≤ (B₁.card : ℝ)⁻¹ ^ 8 * ((B₂.card : ℝ) ^ 4 * (B₁.card : ℝ) * Bsum) := h8
        _ ≤ (B₁.card : ℝ)⁻¹ ^ 8 * (((4 : ℝ) ^ (4 * d₂) * (B₁.card : ℝ) ^ 4) * (B₁.card : ℝ) * Bsum) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hB2_pow hB₁_pos.le) hBsum_nn) (by positivity)
        _ = (4 : ℝ) ^ (4 * d₂) * (B₁.card : ℝ)⁻¹ ^ 3 * Bsum := by field_simp [hB₁_pos.ne']
    have hdiv : c₅ ≤ (B₁.card : ℝ)⁻¹ ^ 3 * Bsum := by
      dsimp only [c₅]; rw [div_le_iff₀' (by positivity)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hB₁_pos.le 3)
    rwa [mul_comm ((B₁.card : ℝ)⁻¹ ^ 3), mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 hB₁_pos.ne'), mul_one] at hmul
  have hBsum_le_v : Bsum ≤ (B₁.card : ℝ) * ∑ v ∈ B₂, ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖ := by
    dsimp only [Bsum]
    have hswap : ∑ w ∈ B₁, ∑ w' ∈ B₁, ‖∑ u ∈ B₁, eP P (M (w - w') * u - M u * (w - w'))‖ ≤
        ∑ w' ∈ B₁, ∑ v ∈ B₂, ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun w' hw' => ?_
      have himg : B₁.image (· - w') ⊆ B₂ := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
        have := sub_mem_bohrSet hw hw'; rwa [show ρ₁ + ρ₁ = 2 * ρ₁ by ring] at this
      calc ∑ w ∈ B₁, ‖∑ u ∈ B₁, eP P (M (w - w') * u - M u * (w - w'))‖
          = ∑ v ∈ B₁.image (· - w'), ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖ :=
            (Finset.sum_image (f := fun v => ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖)
              (fun _ _ _ _ h => sub_left_inj.mp h)).symm
        _ ≤ ∑ v ∈ B₂, ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => norm_nonneg _
    exact hswap.trans_eq (by simp)
  have havg_v : c₆ ≤ (B₂.card : ℝ)⁻¹ * ∑ v ∈ B₂,
      ((B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖) := by
    have h1 : c₅ * (B₁.card : ℝ) ^ 2 ≤ ∑ v ∈ B₂, ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖ :=
      le_of_mul_le_mul_left (by nlinarith [hBsum_lb.trans hBsum_le_v] :
        (B₁.card : ℝ) * (c₅ * (B₁.card : ℝ) ^ 2) ≤ (B₁.card : ℝ) * _) hB₁_pos
    have h2 : c₆ * (B₂.card : ℝ) * (B₁.card : ℝ) ≤ ∑ v ∈ B₂, ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖ := by
      calc c₆ * (B₂.card : ℝ) * (B₁.card : ℝ)
          ≤ c₆ * ((4 : ℝ) ^ d₂ * (B₁.card : ℝ)) * (B₁.card : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdbl hc₆.le) hB₁_pos.le
        _ = c₅ * (B₁.card : ℝ) ^ 2 := by dsimp only [c₆]; field_simp
        _ ≤ _ := h1
    rw [← Finset.mul_sum, ← mul_assoc]
    have hpos : 0 < (B₂.card : ℝ) * (B₁.card : ℝ) := mul_pos hB₂_pos hB₁_pos
    have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
    have hL : ((B₂.card : ℝ) * (B₁.card : ℝ))⁻¹ * (c₆ * (B₂.card : ℝ) * (B₁.card : ℝ)) = c₆ := by
      field_simp [hB₁_pos.ne', hB₂_pos.ne']
    rw [hL, mul_inv] at hmul
    exact hmul
  set V : Finset (ZMod P) := B₂.filter fun v =>
    c₆ / 2 ≤ (B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖
  have hV_card_B₂ : (c₆ / 2) * (B₂.card : ℝ) ≤ (V.card : ℝ) := by
    have hsplit : ∑ v ∈ B₂, ((B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖) =
        (∑ v ∈ V, ((B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖)) +
        (∑ v ∈ B₂.filter (fun v => ¬ c₆ / 2 ≤ (B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖),
          ((B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖)) :=
      (Finset.sum_filter_add_sum_filter_not B₂ _ _).symm
    have htop : ∑ v ∈ V, ((B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖) ≤ (V.card : ℝ) := by
      calc _ ≤ ∑ _v ∈ V, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
            have hnorm : ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖ ≤ (B₁.card : ℝ) :=
              (norm_sum_le _ _).trans_eq (by simp [norm_eP])
            calc (B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖
                ≤ (B₁.card : ℝ)⁻¹ * (B₁.card : ℝ) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hB₁_pos.le)
              _ = 1 := inv_mul_cancel₀ hB₁_pos.ne'
        _ = (V.card : ℝ) := by simp
    have hbot : ∑ v ∈ B₂.filter (fun v => ¬ c₆ / 2 ≤ (B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖),
          ((B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖) ≤ (c₆ / 2) * (B₂.card : ℝ) := by
      calc _ ≤ ∑ _v ∈ B₂.filter (fun v => ¬ c₆ / 2 ≤ (B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖),
            (c₆ / 2) := Finset.sum_le_sum fun v hv => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hv).2)
        _ ≤ ∑ _v ∈ B₂, (c₆ / 2) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
        _ = (c₆ / 2) * (B₂.card : ℝ) := by simp [mul_comm]
    have htot := mul_le_mul_of_nonneg_right havg_v hB₂_pos.le
    rw [mul_comm ((B₂.card : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hB₂_pos.ne', mul_one, hsplit] at htot
    linarith
  have hV_card_P : α₄ * (P : ℝ) ≤ (V.card : ℝ) := by
    have hB₂_lb : (1 / 128 : ℝ) ^ d₂ * (P : ℝ) ≤ (B₂.card : ℝ) := by
      have h1 := bohrSet_card_lower_bound S₂ (ρ := 2 * ρ₁) (by linarith) (by linarith)
      have h2 : (1 / 128 : ℝ) ^ d₂ ≤ ((2 * ρ₁) / 2) ^ S₂.card :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hS₂_card).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) S₂.card)
      exact (mul_le_mul_of_nonneg_right h2 hPR.le).trans h1
    dsimp only [α₄]
    calc (c₆ / 2) * (1 / 128 : ℝ) ^ d₂ * (P : ℝ) = (c₆ / 2) * ((1 / 128 : ℝ) ^ d₂ * (P : ℝ)) := by ring
      _ ≤ (c₆ / 2) * (B₂.card : ℝ) := mul_le_mul_of_nonneg_left hB₂_lb (by positivity)
      _ ≤ (V.card : ℝ) := hV_card_B₂
  exact hV_card_P

/-- Quantitative form of the symmetry step (Green and Tao, §9). Both the rank
and the negative logarithm of the guaranteed radius grow polynomially in
the input bound on rank and negative logarithmic correlation. -/
theorem u3_symmetry_refinement {P : ℕ} [NeZero P]
    (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (R c_lin : ℝ) (hR : 1 ≤ R) (hc : Real.exp (-R) ≤ c_lin)
    (S₂ : Finset (ZMod P)) (M : ZMod P → ZMod P)
    (hs : (S₂.card : ℝ) ≤ R) (hM_add : IsLocAdd S₂ (1 / 4) M) (hM_zero : M 0 = 0)
    (hM_neg : ∀ x ∈ BohrSet S₂ (1 / 4), M (-x) = -M x)
    (hM_corr : ∀ (S' : Finset (ZMod P)) (ρ' : ℝ), S₂ ⊆ S' → 0 < ρ' → ρ' ≤ 1 / 8 →
      c_lin / (4 : ℝ) ^ S'.card ≤ ((BohrSet S' ρ').card : ℝ)⁻¹ *
        ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2) :
    ∃ (S₄ : Finset (ZMod P)) (ρ₄ : ℝ),
      (S₄.card : ℝ) ≤ 10 ^ 48 * R ^ 5 ∧ Real.exp (-(200 * R)) ≤ ρ₄ ∧ ρ₄ ≤ 1 / 4 ∧
      IsLocAdd S₄ (1 / 4) M ∧
      M 0 = 0 ∧
      (∀ x ∈ BohrSet S₄ (1 / 4), M (-x) = -M x) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ u ∈ BohrSet S₄ (ρ₄ / (m : ℝ)), ∀ v ∈ BohrSet S₄ (ρ₄ / (m : ℝ)),
        torusDist (((M v * u - M u * v).val : ℝ) / (P : ℝ)) ≤ 1 / (80 * (m : ℝ))) ∧
      (∀ (S' : Finset (ZMod P)) (ρ' : ℝ), S₄ ⊆ S' → 0 < ρ' → ρ' ≤ 1 / 8 →
        c_lin / (4 : ℝ) ^ S'.card ≤
          ((BohrSet S' ρ').card : ℝ)⁻¹ *
            ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2) := by
  classical
  have hc_lin : 0 < c_lin := (Real.exp_pos _).trans_le hc
  let d₂ := S₂.card
  have hS₂_card : S₂.card ≤ d₂ := le_rfl
  set c₄ : ℝ := c_lin / (4 : ℝ) ^ d₂
  have hc₄ : 0 < c₄ := by positivity
  set c₅ : ℝ := c₄ ^ 8 / (4 : ℝ) ^ (4 * d₂)
  have hc₅ : 0 < c₅ := by positivity
  set c₆ : ℝ := c₅ / (4 : ℝ) ^ d₂
  have hc₆ : 0 < c₆ := by positivity
  set α₄ : ℝ := (c₆ / 2) * (1 / 128 : ℝ) ^ d₂
  have hα₄ : 0 < α₄ := by positivity
  set κ₁ : ℝ := min (1 / (400 * ((d₂ : ℝ) + 1))) (c₆ / (32000 * ((d₂ : ℝ) + 1)))
  have hκ₁0 : 0 < κ₁ := lt_min (by positivity) (by positivity)
  set ρ₄_min : ℝ := min (κ₁ * (1 / 128)) (1 / 4)
  have hscale := symmetry_scales R c_lin d₂ hR hs hc
  have hlog : 1 + Real.log (1 / α₄) ≤ 100 * R := hscale.1
  have hrmin : Real.exp (-(200 * R)) ≤ ρ₄_min := hscale.2
  obtain ⟨ρ₁, hρ₁_mem, hreg⟩ := exists_regular_bohr S₂ (ρ₀ := 1 / 64) (by norm_num)
  have hρ₁_lo : 1 / 128 ≤ ρ₁ := by linarith [hρ₁_mem.1]
  have hρ₁_hi : ρ₁ ≤ 1 / 64 := hρ₁_mem.2
  have hρ₁0 : 0 < ρ₁ := by linarith
  set B₁ : Finset (ZMod P) := BohrSet S₂ ρ₁
  set B₂ : Finset (ZMod P) := BohrSet S₂ (2 * ρ₁)
  set V : Finset (ZMod P) := B₂.filter fun v =>
    c₆ / 2 ≤ (B₁.card : ℝ)⁻¹ * ‖∑ u ∈ B₁, eP P (M v * u - M u * v)‖
  have hV_card_P : α₄ * (P : ℝ) ≤ (V.card : ℝ) :=
    symmetry_many f hf S₂ M hM_add hM_neg c_lin hc_lin ρ₁ hρ₁_lo hρ₁_hi
      (hM_corr S₂ ρ₁ Finset.Subset.rfl hρ₁0 (by linarith))
  obtain ⟨S₃, hS₃_card, hS₃_cov⟩ := symmetry_bohr V α₄ R hα₄ hV_card_P hR hlog
  set S₄ : Finset (ZMod P) := S₂ ∪ S₃
  set ρ₄ : ℝ := min (κ₁ * ρ₁) (1 / 4)
  have hS₂_sub_S₄ : S₂ ⊆ S₄ := Finset.subset_union_left
  have hS₃_sub_S₄ : S₃ ⊆ S₄ := Finset.subset_union_right
  have hκ₁_half : κ₁ ≤ 1 / 2 := (min_le_left _ _).trans (by
    rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) d₂])
  have hS₂_le_d₂ : (S₂.card : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hS₂_card
  have hκ₁_1 : 100 * (S₂.card : ℝ) * κ₁ ≤ 1 := by
    have h1 := min_le_left (1 / (400 * ((d₂ : ℝ) + 1))) (c₆ / (32000 * ((d₂ : ℝ) + 1)))
    have h2 : 100 * (S₂.card : ℝ) * (1 / (400 * ((d₂ : ℝ) + 1))) ≤ 1 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  have hκ₁_c : 100 * (S₂.card : ℝ) * κ₁ ≤ c₆ / 320 := by
    have h1 := min_le_right (1 / (400 * ((d₂ : ℝ) + 1))) (c₆ / (32000 * ((d₂ : ℝ) + 1)))
    have h2 : 100 * (S₂.card : ℝ) * (c₆ / (32000 * ((d₂ : ℝ) + 1))) ≤ c₆ / 320 := by
      have hpos : (0 : ℝ) < 32000 * ((d₂ : ℝ) + 1) := by positivity
      rw [show 100 * (S₂.card : ℝ) * (c₆ / (32000 * ((d₂ : ℝ) + 1))) =
          (c₆ / 320) * ((S₂.card : ℝ) / ((d₂ : ℝ) + 1)) by field_simp [hpos.ne']; ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  have hbase : ∀ a ∈ BohrSet S₄ ρ₄, ∀ v' ∈ BohrSet S₄ ρ₄,
      torusDist (((M v' * a - M a * v').val : ℝ) / (P : ℝ)) ≤ 1 / 80 := by
    intro a ha v' hv'
    have ha' : a ∈ BohrSet S₂ (κ₁ * ρ₁) :=
      bohrSet_mono S₂ (min_le_left _ _) (bohrSet_subset_of_subset hS₂_sub_S₄ ha)
    have hv'3 : v' ∈ BohrSet S₃ (1 / 4) :=
      bohrSet_mono S₃ (min_le_right _ _) (bohrSet_subset_of_subset hS₃_sub_S₄ hv')
    have hvB : ∀ v ∈ V, v ∈ B₂ := fun _ hv => (Finset.mem_filter.mp hv).1
    have htd_v : ∀ v ∈ V, torusDist (((M v * a - M a * v).val : ℝ) / (P : ℝ)) ≤ 1 / 320 :=
      fun v hv => regular_bohr_shift_torusDist hρ₁0 hρ₁_hi hreg hκ₁0 hκ₁_half hκ₁_1 hc₆ hκ₁_c
        hM_add (hvB v hv) (Finset.mem_filter.mp hv).2 ha'
    exact symmetry_extend hρ₁_hi hM_add hM_neg hvB htd_v (hS₃_cov hv'3)
  have hM_add4 : IsLocAdd S₄ (1 / 4) M := fun x hx y hy hxy =>
    hM_add x (bohrSet_subset_of_subset hS₂_sub_S₄ hx) y (bohrSet_subset_of_subset hS₂_sub_S₄ hy)
      (bohrSet_subset_of_subset hS₂_sub_S₄ hxy)
  have hM_neg4 : ∀ x ∈ BohrSet S₄ (1 / 4), M (-x) = -M x := fun x hx =>
    hM_neg x (bohrSet_subset_of_subset hS₂_sub_S₄ hx)
  have hρ₄_lo : ρ₄_min ≤ ρ₄ := min_le_min (mul_le_mul_of_nonneg_left hρ₁_lo hκ₁0.le) le_rfl
  have hρ₄_hi : ρ₄ ≤ 1 / 4 := min_le_right _ _
  have hρ₄0 : 0 < ρ₄ := (Real.exp_pos _).trans_le (hrmin.trans hρ₄_lo)
  have hrank : (S₄.card : ℝ) ≤ 10 ^ 48 * R ^ 5 := by
    have hsize : (S₄.card : ℝ) ≤ S₂.card + (S₃.card : ℝ) := by
      exact_mod_cast Finset.card_union_le S₂ S₃
    have hpow : R ≤ R^5 := le_self_pow₀ hR (by norm_num : 5 ≠ 0)
    linarith only [hsize, hs, hS₃_card, hpow, hR]
  refine ⟨S₄, ρ₄, hrank, hrmin.trans hρ₄_lo, hρ₄_hi, hM_add4, hM_zero, hM_neg4, ?_, ?_⟩
  · intro m hm u hu v hv
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hv4 : v ∈ BohrSet S₄ ρ₄ := bohrSet_mono S₄ (div_le_self hρ₄0.le (by exact_mod_cast hm)) hv
    have hshrink := torusDist_nsmul_shrink (P := P) (z := M v * u - M u * v) hm (ε := 1 / 80)
      (by norm_num) (by norm_num) (fun k hk1 hkm => by
        obtain ⟨hku, hMku⟩ := locAdd_nsmul hρ₄0 hρ₄_hi hM_add4 hM_zero hm hu k hkm
        have hku4 : k • u ∈ BohrSet S₄ ρ₄ :=
          bohrSet_mono S₄ (mul_le_of_le_one_left hρ₄0.le ((div_le_one hmR).mpr (by exact_mod_cast hkm))) hku
        have hEq : (k : ZMod P) * (M v * u - M u * v) = M v * (k • u) - M (k • u) * v := by
          rw [hMku, nsmul_eq_mul]; ring
        rw [hEq]
        exact hbase (k • u) hku4 v hv4)
    exact hshrink.trans_eq (by ring)
  · intro S' ρ' hS₄S' hρ'0 hρ'1
    exact hM_corr S' ρ' (hS₂_sub_S₄.trans hS₄S') hρ'0 hρ'1

end

end BilateralAnchor
