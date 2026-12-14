import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionLattice

/-!
# Convolution-Linearization Reduction to Linear Exponential Sums (Theorem A)
-/

namespace MrtTt2018

open Finset

noncomputable section
/-! ## Convolution-Linearization Reduction to Linear Exponential Sums (Theorem A) -/

private lemma fourierL1_conv_phase_le {P : ℕ} [NeZero P] (B₁ B₂ : Finset (ZMod P))
    (hB₂ : B₂.Nonempty) (θ : ZMod P → ℝ) (x₀ : ZMod P) :
    fourierL1 P (fun w : ZMod P =>
      eR (θ x₀) * ((B₂.card : ℂ)⁻¹ *
        ∑ y ∈ B₂, (if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (θ (w + y)) *
          starRingEnd ℂ (eR (θ (x₀ + y))))) ≤
      Real.sqrt ((B₁.card : ℝ) / (B₂.card : ℝ)) := by
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hB₂pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hB₂ne : (B₂.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB₂.card_pos.ne'
  let f₁ : ZMod P → ℂ := fun v => (if v ∈ B₁ then (1 : ℂ) else 0) * eR (θ (x₀ + v))
  let f₂ : ZMod P → ℂ := fun v => (if v ∈ B₂ then (1 : ℂ) else 0) * eR (θ (x₀ + v))
  let Φ : ZMod P → ℂ := fun w =>
    eR (θ x₀) * ((B₂.card : ℂ)⁻¹ *
      ∑ y ∈ B₂, (if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (θ (w + y)) *
        starRingEnd ℂ (eR (θ (x₀ + y))))
  have hdft_eq : ∀ ξ : ZMod P, dft P Φ ξ =
      eR (θ x₀) * eP P (-ξ * x₀) * ((P : ℂ) / (B₂.card : ℂ)) *
        dft P f₁ ξ * starRingEnd ℂ (dft P f₂ ξ) := by
    intro ξ
    have hs₂ : starRingEnd ℂ (dft P f₂ ξ) = (P : ℂ)⁻¹ * ∑ y ∈ B₂, starRingEnd ℂ (eR (θ (x₀ + y))) * eP P (ξ * y) := by
      unfold dft; rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      refine congrArg ((P : ℂ)⁻¹ * ·) ?_
      have hf : Finset.univ.filter (fun y : ZMod P => y ∈ B₂) = B₂ := by ext y; simp
      calc ∑ y : ZMod P, starRingEnd ℂ (f₂ y * eP P (-ξ * y))
          = ∑ y : ZMod P, if y ∈ B₂ then starRingEnd ℂ (eR (θ (x₀ + y))) * eP P (ξ * y) else 0 :=
            Finset.sum_congr rfl fun y _ => by
              dsimp only [f₂]; split_ifs <;> simp [map_mul, star_eP]
        _ = ∑ y ∈ B₂, starRingEnd ℂ (eR (θ (x₀ + y))) * eP P (ξ * y) := by rw [← Finset.sum_filter, hf]
    have hd₁ : dft P f₁ ξ = (P : ℂ)⁻¹ * ∑ z ∈ B₁, eR (θ (x₀ + z)) * eP P (-ξ * z) := by
      unfold dft; refine congrArg ((P : ℂ)⁻¹ * ·) ?_
      have hf : Finset.univ.filter (fun z : ZMod P => z ∈ B₁) = B₁ := by ext z; simp
      calc ∑ z : ZMod P, f₁ z * eP P (-ξ * z)
          = ∑ z : ZMod P, if z ∈ B₁ then eR (θ (x₀ + z)) * eP P (-ξ * z) else 0 :=
            Finset.sum_congr rfl fun z _ => by dsimp only [f₁]; split_ifs <;> simp
        _ = ∑ z ∈ B₁, eR (θ (x₀ + z)) * eP P (-ξ * z) := by rw [← Finset.sum_filter, hf]
    rw [hd₁, hs₂]; unfold dft
    have hswap : ∑ w : ZMod P, Φ w * eP P (-ξ * w) =
        eR (θ x₀) * eP P (-ξ * x₀) * (B₂.card : ℂ)⁻¹ *
          ((∑ z ∈ B₁, eR (θ (x₀ + z)) * eP P (-ξ * z)) *
           (∑ y ∈ B₂, starRingEnd ℂ (eR (θ (x₀ + y))) * eP P (ξ * y))) := by
      dsimp only [Φ]
      have hpull : ∑ w : ZMod P,
            (eR (θ x₀) * ((B₂.card : ℂ)⁻¹ * ∑ y ∈ B₂,
              (if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (θ (w + y)) *
                starRingEnd ℂ (eR (θ (x₀ + y))))) * eP P (-ξ * w) =
          eR (θ x₀) * (B₂.card : ℂ)⁻¹ * ∑ y ∈ B₂,
            starRingEnd ℂ (eR (θ (x₀ + y))) *
              ∑ w : ZMod P, (if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (θ (w + y)) * eP P (-ξ * w) := by
        calc ∑ w : ZMod P,
              (eR (θ x₀) * ((B₂.card : ℂ)⁻¹ * ∑ y ∈ B₂,
                (if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (θ (w + y)) *
                  starRingEnd ℂ (eR (θ (x₀ + y))))) * eP P (-ξ * w)
            = ∑ w : ZMod P, ∑ y ∈ B₂,
                eR (θ x₀) * (B₂.card : ℂ)⁻¹ * starRingEnd ℂ (eR (θ (x₀ + y))) *
                  ((if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (θ (w + y)) * eP P (-ξ * w)) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by ring
          _ = ∑ y ∈ B₂, ∑ w : ZMod P,
                eR (θ x₀) * (B₂.card : ℂ)⁻¹ * starRingEnd ℂ (eR (θ (x₀ + y))) *
                  ((if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (θ (w + y)) * eP P (-ξ * w)) := Finset.sum_comm
          _ = eR (θ x₀) * (B₂.card : ℂ)⁻¹ * ∑ y ∈ B₂,
                starRingEnd ℂ (eR (θ (x₀ + y))) *
                  ∑ w : ZMod P, (if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (θ (w + y)) * eP P (-ξ * w) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← Finset.mul_sum]; ring
      rw [hpull]
      have hinner : ∀ y ∈ B₂,
          ∑ w : ZMod P, (if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (θ (w + y)) * eP P (-ξ * w) =
            eP P (-ξ * x₀) * eP P (ξ * y) * ∑ z ∈ B₁, eR (θ (x₀ + z)) * eP P (-ξ * z) := by
        intro y _
        have hcomp : ∑ w : ZMod P, (if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (θ (w + y)) * eP P (-ξ * w) =
            ∑ z : ZMod P, (if z ∈ B₁ then (1 : ℂ) else 0) * eR (θ (x₀ + z)) * eP P (-ξ * (z + x₀ - y)) := by
          rw [← sum_add_right_zmod (fun z => (if z ∈ B₁ then (1 : ℂ) else 0) * eR (θ (x₀ + z)) *
            eP P (-ξ * (z + x₀ - y))) (y - x₀)]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [show w + (y - x₀) = w - x₀ + y by ring, show x₀ + (w - x₀ + y) = w + y by ring,
            show w - x₀ + y + x₀ - y = w by ring]
        rw [hcomp, Finset.mul_sum]
        have hf : Finset.univ.filter (fun z : ZMod P => z ∈ B₁) = B₁ := by ext z; simp
        calc ∑ z : ZMod P, (if z ∈ B₁ then (1 : ℂ) else 0) * eR (θ (x₀ + z)) * eP P (-ξ * (z + x₀ - y))
            = ∑ z : ZMod P, if z ∈ B₁ then eP P (-ξ * x₀) * eP P (ξ * y) *
                (eR (θ (x₀ + z)) * eP P (-ξ * z)) else 0 := Finset.sum_congr rfl fun z _ => by
              split_ifs
              · rw [one_mul]; have he : eP P (-ξ * (z + x₀ - y)) =
                    eP P (-ξ * x₀) * eP P (ξ * y) * eP P (-ξ * z) := by
                  rw [← eP_add, ← eP_add]; congr 1; ring
                rw [he]; ring
              · simp
          _ = ∑ z ∈ B₁, eP P (-ξ * x₀) * eP P (ξ * y) * (eR (θ (x₀ + z)) * eP P (-ξ * z)) := by
              rw [← Finset.sum_filter, hf]
      rw [Finset.sum_congr rfl fun y hy => by rw [hinner y hy]]
      have hfac : ∑ y ∈ B₂, starRingEnd ℂ (eR (θ (x₀ + y))) *
            (eP P (-ξ * x₀) * eP P (ξ * y) * ∑ z ∈ B₁, eR (θ (x₀ + z)) * eP P (-ξ * z)) =
          eP P (-ξ * x₀) * (∑ z ∈ B₁, eR (θ (x₀ + z)) * eP P (-ξ * z)) *
            ∑ y ∈ B₂, starRingEnd ℂ (eR (θ (x₀ + y))) * eP P (ξ * y) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hfac]; ring
    rw [hswap]; field_simp [hPne, hB₂ne]
  have hparse : ∀ (B : Finset (ZMod P)) (f : ZMod P → ℂ),
      (∀ v, f v = (if v ∈ B then (1 : ℂ) else 0) * eR (θ (x₀ + v))) →
      ∑ ξ : ZMod P, ‖dft P f ξ‖ ^ 2 = (P : ℝ)⁻¹ * (B.card : ℝ) := by
    intro B f hf
    rw [parseval]; refine congrArg ((P : ℝ)⁻¹ * ·) ?_
    have hfilt : Finset.univ.filter (fun v : ZMod P => v ∈ B) = B := by ext v; simp
    calc ∑ v : ZMod P, ‖f v‖ ^ 2
        = ∑ v : ZMod P, if v ∈ B then (1 : ℝ) else 0 := Finset.sum_congr rfl fun v _ => by
          rw [hf v, norm_mul, norm_eR, mul_one]; split_ifs <;> simp
      _ = (B.card : ℝ) := by rw [← Finset.sum_filter, hfilt]; simp
  have hL1 : fourierL1 P Φ = ((P : ℝ) / (B₂.card : ℝ)) * ∑ ξ : ZMod P, ‖dft P f₁ ξ‖ * ‖dft P f₂ ξ‖ := by
    unfold fourierL1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hdft_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_eR, norm_eP, norm_div,
      Complex.norm_natCast, Complex.norm_natCast, starRingEnd_apply, norm_star]
    ring
  refine Real.le_sqrt_of_sq_le ?_; rw [hL1, mul_pow]
  calc ((P : ℝ) / (B₂.card : ℝ)) ^ 2 * (∑ ξ : ZMod P, ‖dft P f₁ ξ‖ * ‖dft P f₂ ξ‖) ^ 2
      ≤ ((P : ℝ) / (B₂.card : ℝ)) ^ 2 * ((∑ ξ : ZMod P, ‖dft P f₁ ξ‖ ^ 2) * ∑ ξ : ZMod P, ‖dft P f₂ ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _) (sq_nonneg _)
    _ = (B₁.card : ℝ) / (B₂.card : ℝ) := by
        rw [hparse B₁ f₁ (fun _ => rfl), hparse B₂ f₂ (fun _ => rfl)]
        field_simp [hPpos.ne', hB₂pos.ne']

set_option maxHeartbeats 600000 in
/-- Theorem A (Convolution Linearization Reduction): if `Q_* * quadBracket φ` is `≤ ε` on
`B(S', 2 r₅) × B(S', r₅ / Q_*)` (`S' = insert 1 S`), then any correlation of `f` against
`bohrCutoff S ρ_c κ (n - h) * eR (φ (n - h))` is bounded by `2π ε (L¹ avg of f)` plus
`(2 / r₅)^|S'| * (3 Q_*)^|S'| * (3 / κ)^|S| * sup_α |linear exp sum of f|`. -/
theorem locQuad_corr_le_of_bilinear_small {P N : ℕ} [NeZero P] (hPp : P.Prime) (hN : 1 ≤ N)
    (S : Finset (ZMod P)) {ρ ρ_c κ : ℝ} (hρ : 0 < ρ) (hρc : 0 < ρ_c) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hρ_supp : ρ_c * (1 + κ) ≤ 2 * ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) (h : ZMod P)
    {Q_star : ℕ} (hQ1 : 1 ≤ Q_star) (hQP : Q_star < P)
    {r₅ ε : ℝ} (hr₅ : 0 < r₅) (hr₅_ρ : r₅ ≤ ρ) (hr₅_2 : r₅ ≤ 2) (hε : 0 ≤ ε)
    (hsmall : ∀ u ∈ BohrSet (insert (1 : ZMod P) S) (2 * r₅),
      ∀ z ∈ BohrSet (insert (1 : ZMod P) S) (r₅ / (Q_star : ℝ)),
        torusDist ((Q_star : ℝ) * quadBracket φ u z) ≤ ε)
    (f : ℕ → ℝ) {E_exp : ℝ} (hE_nn : 0 ≤ E_exp)
    (hExp : ∀ α : ℝ, ‖((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Icc 1 N, (f n : ℂ) * eR (α * (n : ℝ))‖ ≤ E_exp) :
    ‖((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Icc 1 N,
        (f n : ℂ) * (bohrCutoff S ρ_c κ ((n : ZMod P) - h) : ℂ) * eR (φ ((n : ZMod P) - h))‖ ≤
      2 * Real.pi * ε * ((N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, |f n|) +
      (2 / r₅) ^ (insert (1 : ZMod P) S).card * (3 * (Q_star : ℝ)) ^ (insert (1 : ZMod P) S).card *
        (3 / κ) ^ S.card * E_exp := by
  classical
  have : Fact P.Prime := ⟨hPp⟩
  set S' : Finset (ZMod P) := insert (1 : ZMod P) S
  have hQ_Rpos : (0 : ℝ) < (Q_star : ℝ) := Nat.cast_pos.mpr hQ1
  have hQ_Rge1 : (1 : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast hQ1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hsub_S : ∀ t : ℝ, BohrSet S' t ⊆ BohrSet S t := fun t x hx =>
    mem_bohrSet.mpr fun ξ hξ => mem_bohrSet.mp hx ξ (Finset.mem_insert_of_mem hξ)
  set B₁ : Finset (ZMod P) := BohrSet S' r₅
  set B₂_pre : Finset (ZMod P) := BohrSet S' (r₅ / (Q_star : ℝ))
  set B₂ : Finset (ZMod P) := B₂_pre.image ((Q_star : ZMod P) * ·)
  have hQ_ne0 : (Q_star : ZMod P) ≠ 0 := by
    intro h0
    have hdvd : P ∣ Q_star := (ZMod.natCast_eq_zero_iff Q_star P).mp h0
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hmul_inj : Function.Injective (fun z : ZMod P => (Q_star : ZMod P) * z) :=
    fun _ _ hEq => mul_left_cancel₀ hQ_ne0 hEq
  have hB₂_card : B₂.card = B₂_pre.card := Finset.card_image_of_injective B₂_pre hmul_inj
  have hB₁_pos : 0 < B₁.card := bohrSet_card_pos S' hr₅.le
  have hB₂_pos : 0 < B₂.card := by rw [hB₂_card]; exact bohrSet_card_pos S' (by positivity)
  have hB₂_sub : B₂ ⊆ B₁ := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    have hm := nat_mul_mem_bohrSet (by positivity : 0 ≤ r₅ / (Q_star : ℝ)) hz Q_star
    rwa [mul_div_cancel₀ r₅ hQ_Rpos.ne'] at hm
  let χ : ZMod P → ℝ := fun w => (B₂.card : ℝ)⁻¹ * ∑ y ∈ B₂, if w + y ∈ B₁ then (1 : ℝ) else 0
  have hχ_nn : ∀ w, 0 ≤ χ w := fun w =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hχ_part : ∀ w : ZMod P, (B₁.card : ℝ)⁻¹ * ∑ x₀ : ZMod P, χ (w - x₀) = 1 := by
    intro w
    simp only [χ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ y ∈ B₂, ∑ x₀ : ZMod P, (if w - x₀ + y ∈ B₁ then (1 : ℝ) else 0) = (B₁.card : ℝ) := by
      intro y _
      have heq : ∑ x₀ : ZMod P, (if w - x₀ + y ∈ B₁ then (1 : ℝ) else 0) =
          ∑ u : ZMod P, (if u ∈ B₁ then (1 : ℝ) else 0) :=
        Fintype.sum_equiv (Equiv.subLeft (w + y)) _ _ fun x₀ => by
          rw [Equiv.subLeft_apply, show w - x₀ + y = w + y - x₀ by ring]
      rw [heq, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun u : ZMod P => u ∈ B₁) = B₁ := by ext u; simp
      rw [hf]; simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have h1 : (B₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB₁_pos.ne'
    have h2 : (B₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB₂_pos.ne'
    field_simp [h1, h2]
  have hχ_supp : ∀ w x₀ : ZMod P, χ (w - x₀) ≠ 0 → w - x₀ ∈ BohrSet S' (2 * r₅) := by
    intro w x₀ hne
    have hsum_ne : ∑ y ∈ B₂, (if w - x₀ + y ∈ B₁ then (1 : ℝ) else 0) ≠ 0 := fun h0 => by
      apply hne; simp only [χ, h0, mul_zero]
    obtain ⟨y, hyB₂, hy1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hwy : w - x₀ + y ∈ B₁ := by by_contra hnot; exact hy1 (ite_eq_right hnot)
    have hsub := sub_mem_bohrSet hwy (hB₂_sub hyB₂)
    rwa [add_sub_cancel_right, show r₅ + r₅ = 2 * r₅ by ring] at hsub
  have hχ_part4 : ∀ w ∈ BohrSet S (2 * ρ),
      (B₁.card : ℝ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ), χ (w - x₀) = 1 := by
    intro w hw
    rw [← hχ_part w]; congr 1
    refine Finset.sum_subset (Finset.subset_univ _) fun x₀ _ hx₀ => ?_
    by_contra hne
    have hwx := hsub_S (2 * r₅) (hχ_supp w x₀ hne)
    have hwx' : w - x₀ ∈ BohrSet S (2 * ρ) := bohrSet_mono S (by linarith) hwx
    have hx := sub_mem_bohrSet hw hwx'
    rw [sub_sub_cancel, show 2 * ρ + 2 * ρ = 4 * ρ by ring] at hx
    exact hx₀ hx
  let Φ : ZMod P → ZMod P → ℂ := fun x₀ w =>
    eR (φ x₀) * ((B₂.card : ℂ)⁻¹ *
      ∑ y ∈ B₂, (if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) * eR (φ (w + y)) *
        starRingEnd ℂ (eR (φ (x₀ + y))))
  have happrox : ∀ x₀ ∈ BohrSet S (4 * ρ), ∀ w : ZMod P,
      ‖(χ (w - x₀) : ℂ) * eR (φ w) - Φ x₀ w‖ ≤ 2 * Real.pi * ε * χ (w - x₀) := by
    intro x₀ hx₀ w
    by_cases hχ0 : χ (w - x₀) = 0
    · have hall0 : ∀ y ∈ B₂, w - x₀ + y ∉ B₁ := by
        intro y hy hmem
        have hle1 : (1 : ℝ) ≤ ∑ y' ∈ B₂, (if w - x₀ + y' ∈ B₁ then (1 : ℝ) else 0) := by
          have hs := Finset.single_le_sum
            (f := fun y' : ZMod P => if w - x₀ + y' ∈ B₁ then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hy
          rwa [ite_eq_left hmem] at hs
        have hχp : 0 < χ (w - x₀) := mul_pos (by positivity) (by linarith)
        linarith
      have hΦ0 : Φ x₀ w = 0 := by
        dsimp only [Φ]; rw [Finset.sum_eq_zero fun y hy => by rw [ite_eq_right (hall0 y hy)]; simp]; simp
      rw [hχ0, hΦ0]; simp
    · have hu_S' : w - x₀ ∈ BohrSet S' (2 * r₅) := hχ_supp w x₀ hχ0
      have hu_20 : w - x₀ ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) (hsub_S _ hu_S')
      have hx₀_20 : x₀ ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) hx₀
      have hdiff_eq : (χ (w - x₀) : ℂ) * eR (φ w) - Φ x₀ w =
          (B₂.card : ℂ)⁻¹ * ∑ y ∈ B₂,
            (if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) *
              (eR (φ w) - eR (φ x₀) * eR (φ (w + y)) * starRingEnd ℂ (eR (φ (x₀ + y)))) := by
        simp only [χ, Φ, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
        rw [mul_assoc, mul_left_comm (eR (φ x₀)), ← mul_sub, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hc : w - x₀ + y ∈ B₁
        · simp only [hc, ↓reduceIte, Complex.ofReal_one, one_mul]; ring
        · simp only [hc, ↓reduceIte, Complex.ofReal_zero, zero_mul, mul_zero, sub_self]
      rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_natCast]
      have hterm : ∀ y ∈ B₂,
          ‖(if w - x₀ + y ∈ B₁ then (1 : ℂ) else 0) *
            (eR (φ w) - eR (φ x₀) * eR (φ (w + y)) * starRingEnd ℂ (eR (φ (x₀ + y))))‖ ≤
          (if w - x₀ + y ∈ B₁ then (1 : ℝ) else 0) * (2 * Real.pi * ε) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        have hy_20 : (Q_star : ZMod P) * z ∈ BohrSet S (20 * ρ) :=
          bohrSet_mono S (by linarith) (hsub_S _ (hB₂_sub hy))
        have hsd := eR_second_diff_eq_quadBracket hρ hφ hx₀_20 hu_20 hy_20
        have hrew : x₀ + (w - x₀) = w := add_sub_cancel x₀ w
        rw [hrew] at hsd
        have hphase : eR (φ x₀) * eR (φ (w + (Q_star : ZMod P) * z)) *
            starRingEnd ℂ (eR (φ (x₀ + (Q_star : ZMod P) * z))) =
            eR (φ w) * eR (quadBracket φ (w - x₀) ((Q_star : ZMod P) * z)) := by
          rw [star_eR, ← hsd]
          rw [← eR_add, ← eR_add, ← eR_add]; congr 1; ring
        have hQ_stay : ∀ j : ℕ, j ≤ Q_star → (j : ZMod P) * z ∈ BohrSet S (20 * ρ) := by
          intro j hj
          have hm := nat_mul_mem_bohrSet (by positivity : 0 ≤ r₅ / (Q_star : ℝ)) hz j
          have hle : (j : ℝ) * (r₅ / (Q_star : ℝ)) ≤ 20 * ρ := by
            have hjQ : (j : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast hj
            calc (j : ℝ) * (r₅ / (Q_star : ℝ)) ≤ (Q_star : ℝ) * (r₅ / (Q_star : ℝ)) :=
                  mul_le_mul_of_nonneg_right hjQ (by positivity)
              _ = r₅ := mul_div_cancel₀ r₅ hQ_Rpos.ne'
              _ ≤ 20 * ρ := by linarith
          exact bohrSet_mono S hle (hsub_S _ hm)
        have hqmul := eR_quadBracket_nat_mul_right hρ hφ hu_20 Q_star hQ_stay
        rw [hphase, hqmul, show eR (φ w) - eR (φ w) * eR ((Q_star : ℝ) * quadBracket φ (w - x₀) z) =
            -(eR (φ w) * (eR ((Q_star : ℝ) * quadBracket φ (w - x₀) z) - 1)) by ring,
          norm_mul, norm_neg, norm_mul, norm_eR, one_mul]
        split_ifs
        · simp only [norm_one, one_mul]
          exact (norm_eR_sub_one_le _).trans
            (mul_le_mul_of_nonneg_left (hsmall (w - x₀) hu_S' z hz) (by positivity))
        · simp
      calc (B₂.card : ℝ)⁻¹ * ‖∑ y ∈ B₂, _‖
          ≤ (B₂.card : ℝ)⁻¹ * ∑ y ∈ B₂, ((if w - x₀ + y ∈ B₁ then (1 : ℝ) else 0) * (2 * Real.pi * ε)) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (by positivity)
        _ = 2 * Real.pi * ε * χ (w - x₀) := by rw [← Finset.sum_mul]; dsimp only [χ]; ring
  -- Split the target sum via the exact partition of unity on `BohrSet S (4 * ρ)`
  let ψ : ZMod P → ℝ := bohrCutoff S ρ_c κ
  have hdecomp :
      ∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * eR (φ ((n : ZMod P) - h)) =
      ((B₁.card : ℂ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ),
        ∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) *
          ((χ ((n : ZMod P) - h - x₀) : ℂ) * eR (φ ((n : ZMod P) - h)) - Φ x₀ ((n : ZMod P) - h))) +
      ((B₁.card : ℂ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ),
        ∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * Φ x₀ ((n : ZMod P) - h)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hmerge : ∀ x₀ ∈ BohrSet S (4 * ρ),
        (∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) *
          ((χ ((n : ZMod P) - h - x₀) : ℂ) * eR (φ ((n : ZMod P) - h)) - Φ x₀ ((n : ZMod P) - h))) +
        (∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * Φ x₀ ((n : ZMod P) - h)) =
        ∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) *
          (χ ((n : ZMod P) - h - x₀) : ℂ) * eR (φ ((n : ZMod P) - h)) := fun x₀ _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl hmerge, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hw : (n : ZMod P) - h ∈ BohrSet S (2 * ρ)
    · have hp : ((B₁.card : ℂ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ), (χ ((n : ZMod P) - h - x₀) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          hχ_part4 ((n : ZMod P) - h) hw, Complex.ofReal_one]
      calc (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * eR (φ ((n : ZMod P) - h))
          = ((B₁.card : ℂ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ), (χ ((n : ZMod P) - h - x₀) : ℂ)) *
              ((f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * eR (φ ((n : ZMod P) - h))) := by rw [hp, one_mul]
        _ = (B₁.card : ℂ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ),
              (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * (χ ((n : ZMod P) - h - x₀) : ℂ) *
                eR (φ ((n : ZMod P) - h)) := by
            rw [mul_assoc, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    · have hψ0 : ψ ((n : ZMod P) - h) = 0 :=
        bohrCutoff_eq_zero_of_not_mem S fun hm => hw (bohrSet_mono S hρ_supp hm)
      simp [hψ0]
  -- Bound the error part using `happrox` and `hχ_part4`
  have herr_bd :
      ‖((N : ℝ) : ℂ)⁻¹ * ((B₁.card : ℂ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ),
        ∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) *
          ((χ ((n : ZMod P) - h - x₀) : ℂ) * eR (φ ((n : ZMod P) - h)) - Φ x₀ ((n : ZMod P) - h)))‖ ≤
      2 * Real.pi * ε * ((N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, |f n|) := by
    rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hNpos, Complex.norm_natCast]
    have hinner :
        ‖∑ x₀ ∈ BohrSet S (4 * ρ), ∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) *
          ((χ ((n : ZMod P) - h - x₀) : ℂ) * eR (φ ((n : ZMod P) - h)) - Φ x₀ ((n : ZMod P) - h))‖ ≤
        ∑ x₀ ∈ BohrSet S (4 * ρ), ∑ n ∈ Icc 1 N,
          |f n| * (2 * Real.pi * ε * χ ((n : ZMod P) - h - x₀)) := by
      calc _ ≤ ∑ x₀ ∈ BohrSet S (4 * ρ), ∑ n ∈ Icc 1 N,
              ‖(f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) *
                ((χ ((n : ZMod P) - h - x₀) : ℂ) * eR (φ ((n : ZMod P) - h)) - Φ x₀ ((n : ZMod P) - h))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ _ := Finset.sum_le_sum fun x₀ hx₀ => Finset.sum_le_sum fun n _ => by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            have hψ1 : |ψ ((n : ZMod P) - h)| ≤ 1 := by
              rw [abs_of_nonneg (bohrCutoff_nonneg S ρ_c κ _)]
              exact bohrCutoff_le_one S (mul_pos hρc hκ0).le _
            calc |f n| * |ψ ((n : ZMod P) - h)| * _
                ≤ (|f n| * 1) * (2 * Real.pi * ε * χ ((n : ZMod P) - h - x₀)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hψ1 (abs_nonneg _))
                    (happrox x₀ hx₀ ((n : ZMod P) - h)) (norm_nonneg _) (by positivity)
              _ = _ := by rw [mul_one]
    have hswap_bd : (B₁.card : ℝ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ), ∑ n ∈ Icc 1 N,
          |f n| * (2 * Real.pi * ε * χ ((n : ZMod P) - h - x₀)) ≤
        2 * Real.pi * ε * ∑ n ∈ Icc 1 N, |f n| := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have h1 : (B₁.card : ℝ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ), χ ((n : ZMod P) - h - x₀) ≤ 1 := by
        rw [← hχ_part ((n : ZMod P) - h)]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hχ_nn _)
          (by positivity)
      calc (B₁.card : ℝ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ),
              |f n| * (2 * Real.pi * ε * χ ((n : ZMod P) - h - x₀))
          = (2 * Real.pi * ε * |f n|) *
              ((B₁.card : ℝ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ), χ ((n : ZMod P) - h - x₀)) := by
            rw [← Finset.mul_sum]; simp_rw [← mul_assoc]; rw [← Finset.mul_sum]; ring
        _ ≤ (2 * Real.pi * ε * |f n|) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * Real.pi * ε * |f n| := mul_one _
    calc (N : ℝ)⁻¹ * ((B₁.card : ℝ)⁻¹ * ‖_‖)
        ≤ (N : ℝ)⁻¹ * ((B₁.card : ℝ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ), ∑ n ∈ Icc 1 N,
            |f n| * (2 * Real.pi * ε * χ ((n : ZMod P) - h - x₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by positivity)) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * (2 * Real.pi * ε * ∑ n ∈ Icc 1 N, |f n|) :=
          mul_le_mul_of_nonneg_left hswap_bd (by positivity)
      _ = 2 * Real.pi * ε * ((N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, |f n|) := by ring
  -- Bound the main part via Fourier L1 inversion + `hExp`
  have hmain_each : ∀ x₀ : ZMod P,
      ‖((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Icc 1 N,
        (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * Φ x₀ ((n : ZMod P) - h)‖ ≤
      (3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card * E_exp := by
    intro x₀
    let G : ZMod P → ℂ := fun x => (ψ (x - h) : ℂ) * Φ x₀ (x - h)
    have hGL1 : fourierL1 P G ≤ (3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card := by
      have hψ_L1 : fourierL1 P (fun x : ZMod P => (ψ (x - h) : ℂ)) ≤ (3 / κ) ^ S.card := by
        have h1 : (fun x : ZMod P => (ψ (x - h) : ℂ)) = (fun x : ZMod P => (ψ (-h + 1 * x) : ℂ)) := by
          ext x; congr 1; ring
        rw [h1]
        exact (fourierL1_comp_affine_le P (fun x => (ψ x : ℂ)) (-h) 1).trans
          (fourierL1_bohrCutoff_le S hρc hκ0 hκ1)
      have hΦ_L1 : fourierL1 P (fun x : ZMod P => Φ x₀ (x - h)) ≤ (3 * (Q_star : ℝ)) ^ S'.card := by
        have h1 : (fun x : ZMod P => Φ x₀ (x - h)) = (fun x : ZMod P => Φ x₀ (-h + 1 * x)) := by
          ext x; congr 1; ring
        rw [h1]
        have hsqrt := (fourierL1_comp_affine_le P (Φ x₀) (-h) 1).trans
          (fourierL1_conv_phase_le B₁ B₂ (Finset.card_pos.mp hB₂_pos) φ x₀)
        have hratio : (B₁.card : ℝ) / (B₂.card : ℝ) ≤ (3 * (Q_star : ℝ)) ^ S'.card := by
          rw [hB₂_card, div_le_iff₀ (Nat.cast_pos.mpr (bohrSet_card_pos S' (by positivity)))]
          have hsc := bohrSet_card_scale_inv S' hr₅ (inv_pos.mpr hQ_Rpos) (inv_le_one_of_one_le₀ hQ_Rge1)
          rw [show 3 / (Q_star : ℝ)⁻¹ = 3 * (Q_star : ℝ) by field_simp [hQ_Rpos.ne'],
            show r₅ * (Q_star : ℝ)⁻¹ = r₅ / (Q_star : ℝ) by ring] at hsc
          exact hsc
        have hpow1 : (1 : ℝ) ≤ (3 * (Q_star : ℝ)) ^ S'.card := one_le_pow₀ (by linarith)
        exact hsqrt.trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
      have hmul := fourierL1_mul_le P (fun x => (ψ (x - h) : ℂ)) (fun x => Φ x₀ (x - h))
      calc fourierL1 P G ≤ fourierL1 P (fun x => (ψ (x - h) : ℂ)) * fourierL1 P (fun x => Φ x₀ (x - h)) := hmul
        _ ≤ (3 / κ) ^ S.card * (3 * (Q_star : ℝ)) ^ S'.card :=
            mul_le_mul hψ_L1 hΦ_L1 (fourierL1_nonneg _ _) (by positivity)
        _ = (3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card := mul_comm _ _
    have hexp_eq : ((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * Φ x₀ ((n : ZMod P) - h) =
        ∑ ξ : ZMod P, dft P G ξ *
          (((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Icc 1 N, (f n : ℂ) * eR (((ξ.val : ℝ) / (P : ℝ)) * (n : ℝ))) := by
      have h1 : ∀ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * Φ x₀ ((n : ZMod P) - h) =
          ∑ ξ : ZMod P, dft P G ξ * ((f n : ℂ) * eR (((ξ.val : ℝ) / (P : ℝ)) * (n : ℝ))) := by
        intro n _
        have hg : (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * Φ x₀ ((n : ZMod P) - h) =
            (f n : ℂ) * G (n : ZMod P) := by dsimp only [G]; ring
        rw [hg, fourier_inversion P G (n : ZMod P), Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [eP_nat_mul_eq_eR]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hexp_eq]
    calc ‖∑ ξ : ZMod P, dft P G ξ *
            (((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Icc 1 N, (f n : ℂ) * eR (((ξ.val : ℝ) / (P : ℝ)) * (n : ℝ)))‖
        ≤ ∑ ξ : ZMod P, ‖dft P G ξ‖ * E_exp :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hExp _) (norm_nonneg _))
      _ = fourierL1 P G * E_exp := by rw [← Finset.sum_mul]; rfl
      _ ≤ (3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card * E_exp :=
          mul_le_mul_of_nonneg_right hGL1 hE_nn
  have hB_ratio : ((BohrSet S (4 * ρ)).card : ℝ) / (B₁.card : ℝ) ≤ (2 / r₅) ^ S'.card := by
    have hlb := bohrSet_card_lower_bound S' hr₅ hr₅_2
    have hB4_le : ((BohrSet S (4 * ρ)).card : ℝ) ≤ (P : ℝ) := by
      have : (BohrSet S (4 * ρ)).card ≤ (Finset.univ : Finset (ZMod P)).card := Finset.card_le_univ _
      rw [Finset.card_univ, ZMod.card] at this; exact_mod_cast this
    rw [div_le_iff₀ (Nat.cast_pos.mpr hB₁_pos)]
    have hmul : (2 / r₅) ^ S'.card * ((r₅ / 2) ^ S'.card * (P : ℝ)) = (P : ℝ) := by
      rw [← mul_assoc, ← mul_pow, show (2 / r₅) * (r₅ / 2) = 1 by field_simp [hr₅.ne'], one_pow, one_mul]
    calc ((BohrSet S (4 * ρ)).card : ℝ) ≤ (P : ℝ) := hB4_le
      _ = (2 / r₅) ^ S'.card * ((r₅ / 2) ^ S'.card * (P : ℝ)) := hmul.symm
      _ ≤ (2 / r₅) ^ S'.card * (B₁.card : ℝ) := mul_le_mul_of_nonneg_left hlb (by positivity)
  have hmain_bd :
      ‖((N : ℝ) : ℂ)⁻¹ * ((B₁.card : ℂ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ),
        ∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * Φ x₀ ((n : ZMod P) - h))‖ ≤
      (2 / r₅) ^ S'.card * (3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card * E_exp := by
    have hrew : ((N : ℝ) : ℂ)⁻¹ * ((B₁.card : ℂ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ),
          ∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * Φ x₀ ((n : ZMod P) - h)) =
        (B₁.card : ℂ)⁻¹ * ∑ x₀ ∈ BohrSet S (4 * ρ),
          ((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Icc 1 N, (f n : ℂ) * (ψ ((n : ZMod P) - h) : ℂ) * Φ x₀ ((n : ZMod P) - h) := by
      rw [← Finset.mul_sum]; ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    calc (B₁.card : ℝ)⁻¹ * ‖∑ x₀ ∈ BohrSet S (4 * ρ), _‖
        ≤ (B₁.card : ℝ)⁻¹ * ∑ _x₀ ∈ BohrSet S (4 * ρ),
            ((3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card * E_exp) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun x₀ _ => hmain_each x₀)) (by positivity)
      _ = (((BohrSet S (4 * ρ)).card : ℝ) / (B₁.card : ℝ)) *
            ((3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card * E_exp) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]; ring
      _ ≤ (2 / r₅) ^ S'.card * ((3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card * E_exp) :=
          mul_le_mul_of_nonneg_right hB_ratio (by positivity)
      _ = (2 / r₅) ^ S'.card * (3 * (Q_star : ℝ)) ^ S'.card * (3 / κ) ^ S.card * E_exp := by ring
  rw [hdecomp, mul_add]
  exact (norm_add_le _ _).trans (add_le_add herr_bd hmain_bd)

end

end MrtTt2018
