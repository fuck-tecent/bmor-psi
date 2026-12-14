import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.U3InverseBsg
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.U3Linear
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.U3Symmetry

/-!
# Quantitative integration of a locally symmetric bracket into a locally quadratic phase

Adapted from the Goldbach-Proofs community module
`Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.U3InverseBohr`,
which formalizes the inverse theorem of Green and Tao (arXiv:math/0503014).
The private lemmas on halving, autocorrelation, the cutoff and phase approximation
below are reproduced from that module. The final argument uses the symmetry
hypothesis for every prime at least three and exposes the rank, radius and
correlation in terms of its parameters.
-/

namespace BilateralAnchor

open MrtTt2018

noncomputable section

def qRank (d₄ : ℕ) : ℕ := 2 * d₄

def qAvg (d : ℕ) (c : ℝ) : ℝ := c / (4 : ℝ) ^ d

def qM (d : ℕ) (c : ℝ) : ℕ := max 1 ⌈Real.sqrt (4 / qAvg d c)⌉₊

def qRadius (d : ℕ) (r c : ℝ) : ℝ := min (1 / 512) (r / (4 * (qM d c : ℝ))) / 2

def qEta (d : ℕ) : ℝ := 1 / (400 * ((d : ℝ) + 1))

def qCorr (d : ℕ) (ρ₀ c : ℝ) : ℝ :=
  Real.sqrt ((qAvg d c / 64) * (1 / 4 : ℝ) ^ d * (ρ₀ / 2) ^ d * (qEta d * ρ₀ / 2) ^ d)

private lemma norm_eR_sub_one_le (t : ℝ) : ‖eR t - 1‖ ≤ 2 * Real.pi * torusDist t := by
  set u : ℝ := t - (round t : ℝ)
  have he : eR t = eR u := by rw [show t = u + (round t : ℝ) by dsimp [u]; ring, eR_add_int]
  rw [he, norm_eR_sub_one_eq]
  have hsin : |Real.sin (Real.pi * u)| ≤ Real.pi * |u| := by
    calc |Real.sin (Real.pi * u)| ≤ |Real.pi * u| := Real.abs_sin_le_abs
      _ = Real.pi * |u| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  change 2 * |Real.sin (Real.pi * u)| ≤ 2 * Real.pi * |u|
  linarith

private lemma two_ne_zero_zmod {P : ℕ} [NeZero P] (hP3 : 3 ≤ P) :
    (2 : ZMod P) ≠ 0 := by
  intro h
  have hdvd : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp h
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

private lemma half_mem_bohrSet {P : ℕ} [NeZero P] (S₄ : Finset (ZMod P)) {r : ℝ} {x : ZMod P}
    (hx : x ∈ BohrSet (S₄ ∪ S₄.image fun s => (2 : ZMod P)⁻¹ * s) r) :
    (2 : ZMod P)⁻¹ * x ∈ BohrSet S₄ r :=
  mem_bohrSet.mpr fun s hs => by
    have hmem : (2 : ZMod P)⁻¹ * s ∈ S₄ ∪ S₄.image fun s => (2 : ZMod P)⁻¹ * s :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
    have htd := mem_bohrSet.mp hx _ hmem
    rwa [show s * ((2 : ZMod P)⁻¹ * x) = ((2 : ZMod P)⁻¹ * s) * x by ring]

private lemma isLocQuad_half_M_sub_lin {P : ℕ} [NeZero P]
    (S₄ : Finset (ZMod P)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 512)
    {M : ZMod P → ZMod P} (hM_add : IsLocAdd S₄ (1 / 4) M)
    (_hM_neg : ∀ x ∈ BohrSet S₄ (1 / 4), M (-x) = -M x) (ξ : ZMod P) :
    IsLocQuad (S₄ ∪ S₄.image fun s => (2 : ZMod P)⁻¹ * s) ρ
      (fun y => ((M ((2 : ZMod P)⁻¹ * y) * y).val : ℝ) / (P : ℝ) - ((ξ * y).val : ℝ) / (P : ℝ)) := by
  set S₅ := S₄ ∪ S₄.image fun s => (2 : ZMod P)⁻¹ * s
  let φ : ZMod P → ℝ := fun y =>
    ((M ((2 : ZMod P)⁻¹ * y) * y).val : ℝ) / (P : ℝ) - ((ξ * y).val : ℝ) / (P : ℝ)
  let q : ZMod P → ZMod P := fun y => M ((2 : ZMod P)⁻¹ * y) * y - ξ * y
  have heR_q : ∀ y : ZMod P, eR (φ y) = eP P (q y) := fun y => by
    dsimp only [φ, q]
    rw [sub_eq_add_neg, eR_add, eR_neg]
    change eP P (M ((2 : ZMod P)⁻¹ * y) * y) * (eP P (ξ * y))⁻¹ = _
    rw [← eP_neg, ← eP_add, ← sub_eq_add_neg]
  intro x h₁ h₂ h₃ hcube
  have hv : ∀ ω₁ ω₂ ω₃ : Bool,
      (2 : ZMod P)⁻¹ * (x + (if ω₁ then h₁ else 0) + (if ω₂ then h₂ else 0) + (if ω₃ then h₃ else 0)) ∈
        BohrSet S₄ (64 * ρ) := fun ω₁ ω₂ ω₃ => half_mem_bohrSet S₄ (hcube ω₁ ω₂ ω₃)
  set u := (2 : ZMod P)⁻¹ * x
  set u₁ := (2 : ZMod P)⁻¹ * h₁
  set u₂ := (2 : ZMod P)⁻¹ * h₂
  set u₃ := (2 : ZMod P)⁻¹ * h₃
  have hm4 : ∀ {r : ℝ} {z : ZMod P}, r ≤ 1 / 4 → z ∈ BohrSet S₄ r → z ∈ BohrSet S₄ (1 / 4) :=
    fun hr hz => bohrSet_mono S₄ hr hz
  have hu : u ∈ BohrSet S₄ (64 * ρ) := by simpa [u] using hv false false false
  have hu01 : u + u₁ ∈ BohrSet S₄ (64 * ρ) := by
    have := hv true false false; simp only [↓reduceIte, Bool.false_eq_true, add_zero] at this
    rwa [mul_add] at this
  have hu02 : u + u₂ ∈ BohrSet S₄ (64 * ρ) := by
    have := hv false true false; simp only [↓reduceIte, Bool.false_eq_true, add_zero] at this
    rwa [mul_add] at this
  have hu03 : u + u₃ ∈ BohrSet S₄ (64 * ρ) := by
    have := hv false false true; simp only [↓reduceIte, Bool.false_eq_true, add_zero] at this
    rwa [mul_add] at this
  have hu12 : u + u₁ + u₂ ∈ BohrSet S₄ (64 * ρ) := by
    have := hv true true false; simp only [↓reduceIte, Bool.false_eq_true, add_zero] at this
    rwa [mul_add, mul_add] at this
  have hu13 : u + u₁ + u₃ ∈ BohrSet S₄ (64 * ρ) := by
    have := hv true false true; simp only [↓reduceIte, Bool.false_eq_true, add_zero] at this
    rwa [mul_add, mul_add] at this
  have hu23 : u + u₂ + u₃ ∈ BohrSet S₄ (64 * ρ) := by
    have := hv false true true; simp only [↓reduceIte, Bool.false_eq_true, add_zero] at this
    rwa [mul_add, mul_add] at this
  have hu123 : u + u₁ + u₂ + u₃ ∈ BohrSet S₄ (64 * ρ) := by
    have := hv true true true; simp only [↓reduceIte] at this
    rwa [mul_add, mul_add, mul_add] at this
  have h1m : u₁ ∈ BohrSet S₄ (1 / 4) := hm4 (by linarith : 64 * ρ + 64 * ρ ≤ 1 / 4) (by
    have := sub_mem_bohrSet hu01 hu; rwa [add_sub_cancel_left] at this)
  have h2m : u₂ ∈ BohrSet S₄ (1 / 4) := hm4 (by linarith : 64 * ρ + 64 * ρ ≤ 1 / 4) (by
    have := sub_mem_bohrSet hu02 hu; rwa [add_sub_cancel_left] at this)
  have h3m : u₃ ∈ BohrSet S₄ (1 / 4) := hm4 (by linarith : 64 * ρ + 64 * ρ ≤ 1 / 4) (by
    have := sub_mem_bohrSet hu03 hu; rwa [add_sub_cancel_left] at this)
  have hM01 : M (u + u₁) = M u + M u₁ := hM_add u (hm4 (by linarith) hu) u₁ h1m (hm4 (by linarith) hu01)
  have hM02 : M (u + u₂) = M u + M u₂ := hM_add u (hm4 (by linarith) hu) u₂ h2m (hm4 (by linarith) hu02)
  have hM03 : M (u + u₃) = M u + M u₃ := hM_add u (hm4 (by linarith) hu) u₃ h3m (hm4 (by linarith) hu03)
  have hM12 : M (u + u₁ + u₂) = M u + M u₁ + M u₂ := by
    rw [hM_add (u + u₁) (hm4 (by linarith) hu01) u₂ h2m (hm4 (by linarith) hu12), hM01]
  have hM13 : M (u + u₁ + u₃) = M u + M u₁ + M u₃ := by
    rw [hM_add (u + u₁) (hm4 (by linarith) hu01) u₃ h3m (hm4 (by linarith) hu13), hM01]
  have hM23 : M (u + u₂ + u₃) = M u + M u₂ + M u₃ := by
    rw [hM_add (u + u₂) (hm4 (by linarith) hu02) u₃ h3m (hm4 (by linarith) hu23), hM02]
  have hM123 : M (u + u₁ + u₂ + u₃) = M u + M u₁ + M u₂ + M u₃ := by
    rw [hM_add (u + u₁ + u₂) (hm4 (by linarith) hu12) u₃ h3m (hm4 (by linarith) hu123), hM12]
  have hq_zero :
      q (x + h₁ + h₂ + h₃) - q (x + h₁ + h₂) - q (x + h₁ + h₃) - q (x + h₂ + h₃) +
        q (x + h₁) + q (x + h₂) + q (x + h₃) - q x = 0 := by
    dsimp only [q]
    rw [show (2 : ZMod P)⁻¹ * (x + h₁ + h₂ + h₃) = u + u₁ + u₂ + u₃ by dsimp [u, u₁, u₂, u₃]; ring,
      show (2 : ZMod P)⁻¹ * (x + h₁ + h₂) = u + u₁ + u₂ by dsimp [u, u₁, u₂]; ring,
      show (2 : ZMod P)⁻¹ * (x + h₁ + h₃) = u + u₁ + u₃ by dsimp [u, u₁, u₃]; ring,
      show (2 : ZMod P)⁻¹ * (x + h₂ + h₃) = u + u₂ + u₃ by dsimp [u, u₂, u₃]; ring,
      show (2 : ZMod P)⁻¹ * (x + h₁) = u + u₁ by dsimp [u, u₁]; ring,
      show (2 : ZMod P)⁻¹ * (x + h₂) = u + u₂ by dsimp [u, u₂]; ring,
      show (2 : ZMod P)⁻¹ * (x + h₃) = u + u₃ by dsimp [u, u₃]; ring,
      show (2 : ZMod P)⁻¹ * x = u from rfl,
      hM123, hM12, hM13, hM23, hM01, hM02, hM03]
    ring
  have heR_cube : eR (cubeDiff3 φ x h₁ h₂ h₃) =
      eP P (q (x + h₁ + h₂ + h₃) - q (x + h₁ + h₂) - q (x + h₁ + h₃) - q (x + h₂ + h₃) +
        q (x + h₁) + q (x + h₂) + q (x + h₃) - q x) := by
    unfold cubeDiff3
    simp only [sub_eq_add_neg, eR_add, eR_neg, heR_q, eP_add, eP_neg]
  rw [heR_cube, hq_zero, eP_zero]

private lemma autocorr_sq_sum_eq_dft_pow4 {P : ℕ} [NeZero P] (g : ZMod P → ℂ) :
    ∑ h : ZMod P, ‖∑ y : ZMod P, g y * starRingEnd ℂ (g (y + h))‖ ^ 2 =
      (P : ℝ) ^ 3 * ∑ ξ : ZMod P, ‖dft P g ξ‖ ^ 4 := by
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  rw [← u2NormPow4_eq_sum_dft_pow4, u2NormPow4]
  have hcancel : (P : ℝ) ^ 3 * ((P : ℝ)⁻¹ ^ 3 *
      (∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P,
        g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂)).re) =
      (∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P,
        g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂)).re := by
    field_simp [hP.ne']
  rw [hcancel]
  have hC : ((∑ h : ZMod P, ‖∑ y : ZMod P, g y * starRingEnd ℂ (g (y + h))‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P,
        g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂) := by
    push_cast; simp_rw [← Complex.ofReal_pow]
    have h1 : ∀ h : ZMod P, ((‖∑ y : ZMod P, g y * starRingEnd ℂ (g (y + h))‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : ZMod P, ∑ h₂ : ZMod P,
          g x * starRingEnd ℂ (g (x + h)) * starRingEnd ℂ (g (x + h₂)) * g (x + h + h₂) := fun h => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← sum_add_right_zmod (fun z =>
        g x * starRingEnd ℂ (g (x + h)) * starRingEnd ℂ (g z * starRingEnd ℂ (g (z + h)))) x]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [show h₂ + x = x + h₂ by ring, show x + h₂ + h = x + h + h₂ by ring]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
  have hre := congrArg Complex.re hC
  simpa only [Complex.ofReal_re] using hre

private lemma lhs_corr_pointwise_lb {P : ℕ} [NeZero P] {S₅ : Finset (ZMod P)} {ρ κ ηS εm : ℝ}
    (hρ0 : 0 < ρ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hηS0 : 0 < ηS) (hηS1 : ηS ≤ 1 / 400)
    (hkn_le : 100 * (S₅.card : ℝ) * (κ + ηS) ≤ 3 / 4)
    (hreg : IsRegularBohr S₅ ρ) {f : ZMod P → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {M : ZMod P → ZMod P} {φ₀ : ZMod P → ℝ} (_hεm0 : 0 < εm)
    (hphase_approx : ∀ y ∈ BohrSet S₅ (2 * ρ), ∀ h ∈ BohrSet S₅ (ηS * ρ),
      ‖eR (φ₀ y - φ₀ (y + h)) - eP P (-M h * y - M h * ((2 : ZMod P)⁻¹ * h))‖ ≤ εm)
    {h : ZMod P} (hh : h ∈ BohrSet S₅ (ηS * ρ)) :
    ((1 / 16 : ℝ) * ((BohrSet S₅ ρ).card : ℝ) ^ 2) *
      (‖dft P (diffOp h f) (M h)‖ ^ 2 / 2 - εm ^ 2) ≤
      ‖(P : ℂ)⁻¹ * ∑ t : ZMod P, eP P (-M h * t + M h * ((2 : ZMod P)⁻¹ * h)) *
        ∑ y : ZMod P, (f (y + t) * (bohrCutoff S₅ ρ κ y : ℂ) * eR (φ₀ y)) *
          starRingEnd ℂ (f (y + h + t) * (bohrCutoff S₅ ρ κ (y + h) : ℂ) * eR (φ₀ (y + h)))‖ ^ 2 := by
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hBρ_pos : (0 : ℝ) < ((BohrSet S₅ ρ).card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S₅ hρ0.le)
  let ψ : ZMod P → ℝ := bohrCutoff S₅ ρ κ
  let g : ZMod P → ZMod P → ℂ := fun t y => f (y + t) * (ψ y : ℂ) * eR (φ₀ y)
  let LHS : ℂ := (P : ℂ)⁻¹ * ∑ t : ZMod P, eP P (-M h * t + M h * ((2 : ZMod P)⁻¹ * h)) *
    ∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))
  let W : ℝ := ∑ y : ZMod P, ψ y * ψ (y + h)
  change ((1 / 16 : ℝ) * ((BohrSet S₅ ρ).card : ℝ) ^ 2) *
    (‖dft P (diffOp h f) (M h)‖ ^ 2 / 2 - εm ^ 2) ≤ ‖LHS‖ ^ 2
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (bohrCutoff_nonneg _ _ _ _) (bohrCutoff_nonneg _ _ _ _)
  have hW_lb : (1 / 4 : ℝ) * ((BohrSet S₅ ρ).card : ℝ) ≤ W := by
    set Bsub := BohrSet S₅ (ρ * (1 - (κ + ηS)))
    have hterm1 : ∀ y ∈ Bsub, ψ y * ψ (y + h) = 1 := fun y hy => by
      have hy1 : y ∈ BohrSet S₅ (ρ * (1 - κ)) := bohrSet_mono S₅ (by nlinarith) hy
      have hyh : y + h ∈ BohrSet S₅ (ρ * (1 - κ)) := by
        have ha := add_mem_bohrSet hy hh
        rwa [show ρ * (1 - (κ + ηS)) + ηS * ρ = ρ * (1 - κ) by ring] at ha
      dsimp only [ψ]
      rw [bohrCutoff_eq_one_of_mem S₅ (mul_nonneg hρ0.le hκ0.le) hy1,
        bohrCutoff_eq_one_of_mem S₅ (mul_nonneg hρ0.le hκ0.le) hyh, mul_one]
    have hW_ge : (Bsub.card : ℝ) ≤ W := by
      calc (Bsub.card : ℝ) = ∑ y ∈ Bsub, ψ y * ψ (y + h) := by
            rw [Finset.sum_congr rfl hterm1]; simp
        _ ≤ ∑ y : ZMod P, ψ y * ψ (y + h) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              mul_nonneg (bohrCutoff_nonneg _ _ _ _) (bohrCutoff_nonneg _ _ _ _)
    have habs : |-(κ + ηS)| = κ + ηS := by rw [abs_neg, abs_of_pos (by linarith)]
    have hreg_b := hreg.2 (-(κ + ηS)) (by rw [habs]; linarith) (by rw [habs]; linarith)
    rw [habs, show ρ * (1 + -(κ + ηS)) = ρ * (1 - (κ + ηS)) by ring] at hreg_b
    have hdiff : ((BohrSet S₅ ρ).card : ℝ) - (Bsub.card : ℝ) ≤ (3 / 4) * ((BohrSet S₅ ρ).card : ℝ) := by
      have h1 : ((BohrSet S₅ ρ).card : ℝ) - (Bsub.card : ℝ) ≤
          100 * (S₅.card : ℝ) * (κ + ηS) * ((BohrSet S₅ ρ).card : ℝ) := by linarith [(abs_le.mp hreg_b).1]
      exact h1.trans (mul_le_mul_of_nonneg_right hkn_le hBρ_pos.le)
    linarith
  have hmain_eq : ((W : ℝ) : ℂ) * dft P (diffOp h f) (M h) =
      (P : ℂ)⁻¹ * ∑ t : ZMod P, ∑ y : ZMod P,
        diffOp h f (y + t) * ((ψ y * ψ (y + h) : ℝ) : ℂ) * eP P (-M h * (y + t)) := by
    dsimp only [W, dft]; rw [Complex.ofReal_sum, ← mul_assoc, mul_comm _ ((P : ℂ)⁻¹), mul_assoc]
    refine congrArg ((P : ℂ)⁻¹ * ·) ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, ← sum_add_right_zmod (fun x =>
      ((ψ y * ψ (y + h) : ℝ) : ℂ) * (diffOp h f x * eP P (-M h * x))) y]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show t + y = y + t by ring]; push_cast; ring
  have hLHS_eq : LHS =
      (P : ℂ)⁻¹ * ∑ t : ZMod P, ∑ y : ZMod P,
        diffOp h f (y + t) * ((ψ y * ψ (y + h) : ℝ) : ℂ) *
          (eP P (-M h * t + M h * ((2 : ZMod P)⁻¹ * h)) * eR (φ₀ y - φ₀ (y + h))) := by
    dsimp only [LHS]; refine congrArg ((P : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [g, diffOp]
    simp only [map_mul, Complex.conj_ofReal, star_eR]
    rw [show y + h + t = y + t + h by ring, sub_eq_add_neg, eR_add, Complex.ofReal_mul]
    ring
  have hdiff_norm : ‖LHS - ((W : ℝ) : ℂ) * dft P (diffOp h f) (M h)‖ ≤ W * εm := by
    rw [hLHS_eq, hmain_eq, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    have hsub : ∑ t : ZMod P, ∑ y : ZMod P,
          diffOp h f (y + t) * ((ψ y * ψ (y + h) : ℝ) : ℂ) *
            (eP P (-M h * t + M h * ((2 : ZMod P)⁻¹ * h)) * eR (φ₀ y - φ₀ (y + h))) -
        ∑ t : ZMod P, ∑ y : ZMod P,
          diffOp h f (y + t) * ((ψ y * ψ (y + h) : ℝ) : ℂ) * eP P (-M h * (y + t)) =
        ∑ t : ZMod P, ∑ y : ZMod P,
          diffOp h f (y + t) * ((ψ y * ψ (y + h) : ℝ) : ℂ) *
            eP P (-M h * t + M h * ((2 : ZMod P)⁻¹ * h)) *
            (eR (φ₀ y - φ₀ (y + h)) - eP P (-M h * y - M h * ((2 : ZMod P)⁻¹ * h))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
      have he : eP P (-M h * t + M h * ((2 : ZMod P)⁻¹ * h)) *
          eP P (-M h * y - M h * ((2 : ZMod P)⁻¹ * h)) = eP P (-M h * (y + t)) := by
        rw [← eP_add]; exact congrArg (eP P) (by ring)
      linear_combination diffOp h f (y + t) * ((ψ y * ψ (y + h) : ℝ) : ℂ) * he
    rw [hsub]
    have hsum_le : ‖∑ t : ZMod P, ∑ y : ZMod P,
        diffOp h f (y + t) * ((ψ y * ψ (y + h) : ℝ) : ℂ) *
          eP P (-M h * t + M h * ((2 : ZMod P)⁻¹ * h)) *
          (eR (φ₀ y - φ₀ (y + h)) - eP P (-M h * y - M h * ((2 : ZMod P)⁻¹ * h)))‖ ≤
        (P : ℝ) * (W * εm) := by
      calc _ ≤ ∑ t : ZMod P, ∑ y : ZMod P, ψ y * ψ (y + h) * εm := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
            by_cases hy : y ∈ BohrSet S₅ (2 * ρ)
            · rw [norm_mul, norm_mul, norm_mul, norm_eP, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (bohrCutoff_nonneg _ _ _ _) (bohrCutoff_nonneg _ _ _ _))]
              have h1 : ‖diffOp h f (y + t)‖ * (ψ y * ψ (y + h)) ≤ ψ y * ψ (y + h) :=
                mul_le_of_le_one_left (mul_nonneg (bohrCutoff_nonneg _ _ _ _) (bohrCutoff_nonneg _ _ _ _))
                  (norm_diffOp_le_one hf h (y + t))
              exact mul_le_mul h1 (hphase_approx y hy h hh) (norm_nonneg _)
                (mul_nonneg (bohrCutoff_nonneg _ _ _ _) (bohrCutoff_nonneg _ _ _ _))
            · have hψ0 : ψ y = 0 := bohrCutoff_eq_zero_of_not_mem S₅ fun hmem =>
                hy (bohrSet_mono S₅ (by nlinarith) hmem)
              simp [hψ0]
        _ = (P : ℝ) * (W * εm) := by
            simp_rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, ZMod.card P, nsmul_eq_mul]
            dsimp only [W]; ring
    calc (P : ℝ)⁻¹ * _ ≤ (P : ℝ)⁻¹ * ((P : ℝ) * (W * εm)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hPR.le)
      _ = W * εm := by field_simp [hPR.ne']
  have hLHS_W : W ^ 2 * (‖dft P (diffOp h f) (M h)‖ ^ 2 / 2 - εm ^ 2) ≤ ‖LHS‖ ^ 2 := by
    have hrev : W * ‖dft P (diffOp h f) (M h)‖ - W * εm ≤ ‖LHS‖ := by
      have htri := norm_sub_norm_le (((W : ℝ) : ℂ) * dft P (diffOp h f) (M h)) LHS
      rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW_nn] at htri
      linarith
    rcases le_or_gt (‖dft P (diffOp h f) (M h)‖) εm with hle | hgt
    · have hneg : ‖dft P (diffOp h f) (M h)‖ ^ 2 / 2 - εm ^ 2 ≤ 0 := by
        nlinarith [norm_nonneg (dft P (diffOp h f) (M h))]
      exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg).trans (sq_nonneg _)
    · have hnn : 0 ≤ W * (‖dft P (diffOp h f) (M h)‖ - εm) := mul_nonneg hW_nn (by linarith)
      have hsq := pow_le_pow_left₀ hnn (by linarith : W * (‖dft P (diffOp h f) (M h)‖ - εm) ≤ ‖LHS‖) 2
      nlinarith [sq_nonneg (‖dft P (diffOp h f) (M h)‖ - 2 * εm), sq_nonneg W]
  have hW2 : (1 / 16 : ℝ) * ((BohrSet S₅ ρ).card : ℝ) ^ 2 ≤ W ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hW_lb 2; linarith
  rcases le_or_gt (‖dft P (diffOp h f) (M h)‖ ^ 2 / 2 - εm ^ 2) 0 with hnp | hp
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp).trans (sq_nonneg _)
  · exact (mul_le_mul_of_nonneg_right hW2 hp.le).trans hLHS_W

private lemma lhs_sum_upper_bound {P : ℕ} [NeZero P] {S₅ : Finset (ZMod P)} {ρ κ ηS : ℝ}
    (hρ0 : 0 < ρ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 200) {f : ZMod P → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (M : ZMod P → ZMod P) (φ₀ : ZMod P → ℝ) {Mmax : ℝ}
    (hMmax : ∀ t ξ : ZMod P, ‖dft P (fun y => f (y + t) * (bohrCutoff S₅ ρ κ y : ℂ) * eR (φ₀ y)) ξ‖ ≤ Mmax) :
    ∑ h ∈ BohrSet S₅ (ηS * ρ),
      ‖(P : ℂ)⁻¹ * ∑ t : ZMod P, eP P (-M h * t + M h * ((2 : ZMod P)⁻¹ * h)) *
        ∑ y : ZMod P, (f (y + t) * (bohrCutoff S₅ ρ κ y : ℂ) * eR (φ₀ y)) *
          starRingEnd ℂ (f (y + h + t) * (bohrCutoff S₅ ρ κ (y + h) : ℂ) * eR (φ₀ (y + h)))‖ ^ 2 ≤
      (P : ℝ) ^ 2 * Mmax ^ 2 * ((BohrSet S₅ (2 * ρ)).card : ℝ) := by
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  let ψ : ZMod P → ℝ := bohrCutoff S₅ ρ κ
  let g : ZMod P → ZMod P → ℂ := fun t y => f (y + t) * (ψ y : ℂ) * eR (φ₀ y)
  let LHS : ZMod P → ℂ := fun h =>
    (P : ℂ)⁻¹ * ∑ t : ZMod P, eP P (-M h * t + M h * ((2 : ZMod P)⁻¹ * h)) *
      ∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))
  change ∑ h ∈ BohrSet S₅ (ηS * ρ), ‖LHS h‖ ^ 2 ≤
    (P : ℝ) ^ 2 * Mmax ^ 2 * ((BohrSet S₅ (2 * ρ)).card : ℝ)
  have hLHS_cs : ∀ h : ZMod P, ‖LHS h‖ ^ 2 ≤
      (P : ℝ)⁻¹ * ∑ t : ZMod P, ‖∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))‖ ^ 2 := fun h => by
    have h1 : ‖LHS h‖ ≤ (P : ℝ)⁻¹ * ∑ t : ZMod P, ‖∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))‖ := by
      dsimp only [LHS]; rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_))
        (inv_nonneg.mpr hPR.le)
      rw [norm_mul, norm_eP, one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod P))
      (fun _ => (1 : ℝ)) (fun t => ‖∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))‖)
    have hPc : ∑ _t : ZMod P, (1 : ℝ) ^ 2 = (P : ℝ) := by simp [ZMod.card P]
    rw [hPc] at hcs
    calc ‖LHS h‖ ^ 2 ≤ ((P : ℝ)⁻¹ * ∑ t : ZMod P, ‖∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (P : ℝ)⁻¹ ^ 2 * (∑ t : ZMod P, ‖∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))‖) ^ 2 := by ring
      _ ≤ (P : ℝ)⁻¹ ^ 2 * ((P : ℝ) * ∑ t : ZMod P, ‖∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by simpa using hcs) (by positivity)
      _ = (P : ℝ)⁻¹ * ∑ t : ZMod P, ‖∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))‖ ^ 2 := by
          field_simp [hPR.ne']
  have hg_L2 : ∀ t : ZMod P, ∑ ξ : ZMod P, ‖dft P (g t) ξ‖ ^ 2 ≤
      (P : ℝ)⁻¹ * ((BohrSet S₅ (2 * ρ)).card : ℝ) := fun t => by
    rw [parseval]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hPR.le)
    calc ∑ y : ZMod P, ‖g t y‖ ^ 2
        = ∑ y ∈ BohrSet S₅ (2 * ρ), ‖g t y‖ ^ 2 := (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
            have hψ0 : ψ y = 0 := bohrCutoff_eq_zero_of_not_mem S₅ fun hmem =>
              hy (bohrSet_mono S₅ (by nlinarith) hmem)
            simp [g, hψ0]).symm
      _ ≤ ∑ _y ∈ BohrSet S₅ (2 * ρ), (1 : ℝ) := Finset.sum_le_sum fun y _ => by
            dsimp only [g]; rw [norm_mul, norm_mul, norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (bohrCutoff_nonneg _ _ _ _)]
            have hψ1 : ψ y ≤ 1 := bohrCutoff_le_one S₅ (mul_nonneg hρ0.le hκ0.le) y
            have hfy : ‖f (y + t)‖ * ψ y ≤ 1 := by
              nlinarith [hf (y + t), hψ1, norm_nonneg (f (y + t)), bohrCutoff_nonneg S₅ ρ κ y]
            nlinarith [mul_nonneg (norm_nonneg (f (y + t))) (bohrCutoff_nonneg S₅ ρ κ y)]
      _ = ((BohrSet S₅ (2 * ρ)).card : ℝ) := by simp
  calc ∑ h ∈ BohrSet S₅ (ηS * ρ), ‖LHS h‖ ^ 2
      ≤ ∑ h : ZMod P, ‖LHS h‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ ∑ h : ZMod P, (P : ℝ)⁻¹ * ∑ t : ZMod P, ‖∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))‖ ^ 2 :=
        Finset.sum_le_sum fun h _ => hLHS_cs h
    _ = (P : ℝ)⁻¹ * ∑ t : ZMod P, ∑ h : ZMod P, ‖∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (P : ℝ)⁻¹ * ∑ t : ZMod P, (P : ℝ) ^ 3 * ∑ ξ : ZMod P, ‖dft P (g t) ξ‖ ^ 4 := by
        refine congrArg ((P : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ => autocorr_sq_sum_eq_dft_pow4 (g t))
    _ ≤ (P : ℝ)⁻¹ * ∑ t : ZMod P, (P : ℝ) ^ 3 * (Mmax ^ 2 * ((P : ℝ)⁻¹ * ((BohrSet S₅ (2 * ρ)).card : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left ?_ (by positivity)) (inv_nonneg.mpr hPR.le)
        calc ∑ ξ : ZMod P, ‖dft P (g t) ξ‖ ^ 4
            = ∑ ξ : ZMod P, ‖dft P (g t) ξ‖ ^ 2 * ‖dft P (g t) ξ‖ ^ 2 :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ ξ : ZMod P, Mmax ^ 2 * ‖dft P (g t) ξ‖ ^ 2 := Finset.sum_le_sum fun ξ _ =>
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMmax t ξ) 2) (sq_nonneg _)
          _ = Mmax ^ 2 * ∑ ξ : ZMod P, ‖dft P (g t) ξ‖ ^ 2 := by rw [← Finset.mul_sum]
          _ ≤ Mmax ^ 2 * ((P : ℝ)⁻¹ * ((BohrSet S₅ (2 * ρ)).card : ℝ)) :=
              mul_le_mul_of_nonneg_left (hg_L2 t) (sq_nonneg _)
    _ = (P : ℝ) ^ 2 * Mmax ^ 2 * ((BohrSet S₅ (2 * ρ)).card : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card P, nsmul_eq_mul]
        field_simp [hPR.ne']

private lemma mmax_ge_c1_of_sum_bounds {P d : ℕ} [NeZero P] {S₅ : Finset (ZMod P)}
    {ρ ρ₀ η ηS c_avg Mmax : ℝ} (hS₅_card : S₅.card ≤ d)
    (hρ₀ : 0 < ρ₀) (hρ_lo : ρ₀ ≤ ρ) (hρ_512 : ρ ≤ 1 / 512)
    (hη : 0 < η) (hη1 : η ≤ 1) (hηS_ge : η ≤ ηS) (hηS_le : ηS ≤ 1 / 400)
    (hc_avg : 0 < c_avg) (hMmax_nn : 0 ≤ Mmax)
    (hcomb : (c_avg / 64) * ((BohrSet S₅ ρ).card : ℝ) ^ 2 * ((BohrSet S₅ (ηS * ρ)).card : ℝ) ≤
      (P : ℝ) ^ 2 * Mmax ^ 2 * ((BohrSet S₅ (2 * ρ)).card : ℝ)) :
    Real.sqrt ((c_avg / 64) * (1 / 4 : ℝ) ^ d * (ρ₀ / 2) ^ d * (η * ρ₀ / 2) ^ d) ≤ Mmax := by
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hρ0 : 0 < ρ := lt_of_lt_of_le hρ₀ hρ_lo
  have hηS0 : 0 < ηS := lt_of_lt_of_le hη hηS_ge
  have hρ₀_le1 : ρ₀ ≤ 1 := by linarith
  have hdbl : ((BohrSet S₅ (2 * ρ)).card : ℝ) ≤ (4 : ℝ) ^ d * ((BohrSet S₅ ρ).card : ℝ) :=
    (bohrSet_card_double S₅ hρ0).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS₅_card) (Nat.cast_nonneg _))
  have hBρ_lb : (ρ₀ / 2) ^ d * (P : ℝ) ≤ ((BohrSet S₅ ρ).card : ℝ) := by
    have h1 := bohrSet_card_lower_bound S₅ hρ0 (by linarith)
    have h2 : (ρ₀ / 2) ^ d ≤ (ρ / 2) ^ S₅.card :=
      (pow_le_pow_of_le_one (by positivity) (by linarith) hS₅_card).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) S₅.card)
    exact (mul_le_mul_of_nonneg_right h2 hPR.le).trans h1
  have hBin_lb : (η * ρ₀ / 2) ^ d * (P : ℝ) ≤ ((BohrSet S₅ (ηS * ρ)).card : ℝ) := by
    have h1 := bohrSet_card_lower_bound S₅ (ρ := ηS * ρ) (by positivity) (by nlinarith)
    have h2 : (η * ρ₀ / 2) ^ d ≤ (ηS * ρ / 2) ^ S₅.card :=
      (pow_le_pow_of_le_one (by positivity) (by nlinarith) hS₅_card).trans
        (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul hηS_ge hρ_lo hρ₀.le hηS0.le]) S₅.card)
    exact (mul_le_mul_of_nonneg_right h2 hPR.le).trans h1
  have hB2_pos : (0 : ℝ) < ((BohrSet S₅ (2 * ρ)).card : ℝ) :=
    Nat.cast_pos.mpr (bohrSet_card_pos S₅ (by linarith))
  have h41 : (1 / 4 : ℝ) ^ d * (4 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
  have hmul : (c_avg / 64) * (1 / 4 : ℝ) ^ d * (ρ₀ / 2) ^ d * (η * ρ₀ / 2) ^ d *
      ((P : ℝ) ^ 2 * ((BohrSet S₅ (2 * ρ)).card : ℝ)) ≤
      Mmax ^ 2 * ((P : ℝ) ^ 2 * ((BohrSet S₅ (2 * ρ)).card : ℝ)) := by
    calc (c_avg / 64) * (1 / 4 : ℝ) ^ d * (ρ₀ / 2) ^ d * (η * ρ₀ / 2) ^ d *
          ((P : ℝ) ^ 2 * ((BohrSet S₅ (2 * ρ)).card : ℝ))
        ≤ (c_avg / 64) * (1 / 4 : ℝ) ^ d * (ρ₀ / 2) ^ d * (η * ρ₀ / 2) ^ d *
            ((P : ℝ) ^ 2 * ((4 : ℝ) ^ d * ((BohrSet S₅ ρ).card : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdbl (sq_nonneg _)) (by positivity)
      _ = (c_avg / 64) * ((BohrSet S₅ ρ).card : ℝ) *
            (((ρ₀ / 2) ^ d * (P : ℝ)) * ((η * ρ₀ / 2) ^ d * (P : ℝ))) := by
          calc _ = ((1 / 4 : ℝ) ^ d * (4 : ℝ) ^ d) * ((c_avg / 64) * ((BohrSet S₅ ρ).card : ℝ) *
                  (((ρ₀ / 2) ^ d * (P : ℝ)) * ((η * ρ₀ / 2) ^ d * (P : ℝ)))) := by ring
            _ = _ := by rw [h41, one_mul]
      _ ≤ (c_avg / 64) * ((BohrSet S₅ ρ).card : ℝ) *
            (((BohrSet S₅ ρ).card : ℝ) * ((BohrSet S₅ (ηS * ρ)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hBρ_lb hBin_lb (by positivity) (Nat.cast_nonneg _)) (by positivity)
      _ = (c_avg / 64) * ((BohrSet S₅ ρ).card : ℝ) ^ 2 * ((BohrSet S₅ (ηS * ρ)).card : ℝ) := by ring
      _ ≤ (P : ℝ) ^ 2 * Mmax ^ 2 * ((BohrSet S₅ (2 * ρ)).card : ℝ) := hcomb
      _ = Mmax ^ 2 * ((P : ℝ) ^ 2 * ((BohrSet S₅ (2 * ρ)).card : ℝ)) := by ring
  have hsq : (c_avg / 64) * (1 / 4 : ℝ) ^ d * (ρ₀ / 2) ^ d * (η * ρ₀ / 2) ^ d ≤ Mmax ^ 2 :=
    le_of_mul_le_mul_right hmul (by positivity)
  exact Real.sqrt_le_iff.mpr ⟨hMmax_nn, hsq⟩

private lemma kn_bound (n : ℕ) :
    100 * (n : ℝ) * (1 / (200 * ((n : ℝ) + 1)) + 1 / (400 * ((n : ℝ) + 1))) ≤ 3 / 4 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : 100 * (n : ℝ) * (1 / (200 * ((n : ℝ) + 1)) + 1 / (400 * ((n : ℝ) + 1))) *
      (400 * ((n : ℝ) + 1)) ≤ (3 / 4 : ℝ) * (400 * ((n : ℝ) + 1)) := by
    have hL : 100 * (n : ℝ) * (1 / (200 * ((n : ℝ) + 1)) + 1 / (400 * ((n : ℝ) + 1))) *
        (400 * ((n : ℝ) + 1)) = 300 * (n : ℝ) := by field_simp [hpos.ne']; ring
    rw [hL]; linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

private lemma phase_approx_step {P m : ℕ} [NeZero P] (hm1 : 1 ≤ m)
    (h2inv : (2 : ZMod P) * (2 : ZMod P)⁻¹ = 1)
    {S₄ : Finset (ZMod P)} {ρ ρ₄ ηS : ℝ} (hρ0 : 0 < ρ) (hρ_512 : ρ ≤ 1 / 512)
    (h2ρ_le : 2 * ρ ≤ ρ₄ / (m : ℝ)) (hηS_le : ηS ≤ 1 / 400)
    {M : ZMod P → ZMod P} (hM_add : IsLocAdd S₄ (1 / 4) M)
    (hM_symm : ∀ (k : ℕ), 1 ≤ k → ∀ u ∈ BohrSet S₄ (ρ₄ / (k : ℝ)), ∀ v ∈ BohrSet S₄ (ρ₄ / (k : ℝ)),
      torusDist (((M v * u - M u * v).val : ℝ) / (P : ℝ)) ≤ 1 / (80 * (k : ℝ)))
    {y h : ZMod P}
    (hy : y ∈ BohrSet (S₄ ∪ S₄.image fun s => (2 : ZMod P)⁻¹ * s) (2 * ρ))
    (hh : h ∈ BohrSet (S₄ ∪ S₄.image fun s => (2 : ZMod P)⁻¹ * s) (ηS * ρ)) :
    ‖eR (((M ((2 : ZMod P)⁻¹ * y) * y).val : ℝ) / (P : ℝ) -
        ((M ((2 : ZMod P)⁻¹ * (y + h)) * (y + h)).val : ℝ) / (P : ℝ)) -
      eP P (-M h * y - M h * ((2 : ZMod P)⁻¹ * h))‖ ≤ 2 * Real.pi / (80 * (m : ℝ)) := by
  set S₅ := S₄ ∪ S₄.image fun s => (2 : ZMod P)⁻¹ * s
  have hS₄_sub : S₄ ⊆ S₅ := Finset.subset_union_left
  have hh2ρ : h ∈ BohrSet S₅ (2 * ρ) := bohrSet_mono S₅ (by nlinarith) hh
  have hy4 : y ∈ BohrSet S₄ (ρ₄ / (m : ℝ)) :=
    bohrSet_mono S₄ h2ρ_le (bohrSet_subset_of_subset hS₄_sub hy)
  have hv4 : (2 : ZMod P)⁻¹ * h ∈ BohrSet S₄ (ρ₄ / (m : ℝ)) :=
    bohrSet_mono S₄ h2ρ_le (half_mem_bohrSet S₄ hh2ρ)
  set u := (2 : ZMod P)⁻¹ * y
  set v := (2 : ZMod P)⁻¹ * h
  have hu4 : u ∈ BohrSet S₄ (1 / 4) := bohrSet_mono S₄ (by linarith) (half_mem_bohrSet S₄ hy)
  have hv4' : v ∈ BohrSet S₄ (1 / 4) := bohrSet_mono S₄ (by linarith) (half_mem_bohrSet S₄ hh2ρ)
  have huv4 : u + v ∈ BohrSet S₄ (1 / 4) := bohrSet_mono S₄ (by linarith)
    (add_mem_bohrSet (half_mem_bohrSet S₄ hy) (half_mem_bohrSet S₄ hh2ρ))
  have h2u : 2 * u = y := by dsimp [u]; rw [← mul_assoc, h2inv, one_mul]
  have h2v : 2 * v = h := by dsimp [v]; rw [← mul_assoc, h2inv, one_mul]
  have hM2u : M y = 2 * M u := by
    rw [← h2u, two_mul, two_mul]
    exact hM_add u hu4 u hu4 (by rw [← two_mul, h2u]; exact bohrSet_mono S₄ (by linarith) (bohrSet_subset_of_subset hS₄_sub hy))
  have hM2v : M h = 2 * M v := by
    rw [← h2v, two_mul, two_mul]
    exact hM_add v hv4' v hv4' (by rw [← two_mul, h2v]; exact bohrSet_mono S₄ (by linarith) (bohrSet_subset_of_subset hS₄_sub hh2ρ))
  have hMuv : M ((2 : ZMod P)⁻¹ * (y + h)) = M u + M v := by
    rw [mul_add]; exact hM_add u hu4 v hv4' huv4
  have hdiff_z : M ((2 : ZMod P)⁻¹ * y) * y - M ((2 : ZMod P)⁻¹ * (y + h)) * (y + h) =
      (-M h * y - M h * v) + (M v * y - M y * v) := by
    rw [hMuv]; change M u * y - (M u + M v) * (y + h) = (-M h * y - M h * v) + (M v * y - M y * v)
    rw [hM2u, hM2v, ← h2u, ← h2v]; ring
  have he1 : eR (((M ((2 : ZMod P)⁻¹ * y) * y).val : ℝ) / (P : ℝ) -
      ((M ((2 : ZMod P)⁻¹ * (y + h)) * (y + h)).val : ℝ) / (P : ℝ)) =
      eP P (-M h * y - M h * v) * eP P (M v * y - M y * v) := by
    rw [sub_eq_add_neg, eR_add, eR_neg]
    change eP P (M ((2 : ZMod P)⁻¹ * y) * y) * (eP P (M ((2 : ZMod P)⁻¹ * (y + h)) * (y + h)))⁻¹ = _
    rw [← eP_neg, ← eP_add, ← sub_eq_add_neg, hdiff_z, eP_add]
  rw [he1, show eP P (-M h * y - M h * v) * eP P (M v * y - M y * v) - eP P (-M h * y - M h * v) =
      eP P (-M h * y - M h * v) * (eP P (M v * y - M y * v) - 1) by ring,
    norm_mul, norm_eP, one_mul]
  calc ‖eP P (M v * y - M y * v) - 1‖
      ≤ 2 * Real.pi * torusDist (((M v * y - M y * v).val : ℝ) / (P : ℝ)) := norm_eR_sub_one_le _
    _ ≤ 2 * Real.pi * (1 / (80 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (hM_symm m hm1 y hy4 v hv4) (by positivity)
    _ = 2 * Real.pi / (80 * (m : ℝ)) := by ring

/-- The local symmetry hypothesis for primes at least three gives a regular
Bohr set and a locally quadratic phase with explicit correlation. -/
theorem u3_inverse_bohr_quant (δ : ℝ) (d₄ : ℕ) (ρ₄_min c_lin : ℝ)
    (hρ₄_min : 0 < ρ₄_min) (hc_lin : 0 < c_lin)
    (hsymm :
      ∀ (P : ℕ) [NeZero P], Nat.Prime P → 3 ≤ P → 3 ≤ P →
        ∀ (f : ZMod P → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ^ 8 ≤ u3NormPow8 f →
          ∃ (S₄ : Finset (ZMod P)) (ρ₄ : ℝ) (M : ZMod P → ZMod P),
            S₄.card ≤ d₄ ∧ ρ₄_min ≤ ρ₄ ∧ ρ₄ ≤ 1 / 4 ∧
            IsLocAdd S₄ (1 / 4) M ∧
            M 0 = 0 ∧
            (∀ x ∈ BohrSet S₄ (1 / 4), M (-x) = -M x) ∧
            (∀ (m : ℕ), 1 ≤ m → ∀ u ∈ BohrSet S₄ (ρ₄ / (m : ℝ)), ∀ v ∈ BohrSet S₄ (ρ₄ / (m : ℝ)),
              torusDist (((M v * u - M u * v).val : ℝ) / (P : ℝ)) ≤ 1 / (80 * (m : ℝ))) ∧
            (∀ (S' : Finset (ZMod P)) (ρ' : ℝ), S₄ ⊆ S' → 0 < ρ' → ρ' ≤ 1 / 8 →
              c_lin / (4 : ℝ) ^ S'.card ≤
                ((BohrSet S' ρ').card : ℝ)⁻¹ *
                  ∑ z ∈ BohrSet S' ρ', ‖dft P (diffOp z f) (M z)‖ ^ 2)) :
    let d := qRank d₄
    let ρ₀ := qRadius d ρ₄_min c_lin
    let c₁ := qCorr d ρ₀ c_lin
    0 < ρ₀ ∧ 0 < c₁ ∧
      ∀ (P : ℕ) [NeZero P], Nat.Prime P → 3 ≤ P →
        ∀ (f : ZMod P → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          δ ^ 8 ≤ u3NormPow8 f →
          ∃ (S : Finset (ZMod P)) (ρ : ℝ) (φ : ZMod P → ℝ) (h : ZMod P),
            S.card ≤ d ∧ ρ₀ ≤ ρ ∧ ρ ≤ 1 / 128 ∧
            IsRegularBohr S ρ ∧ IsLocQuad S ρ φ ∧
            c₁ ≤ ‖((P : ℂ)⁻¹) * ∑ x : ZMod P, f x *
              (bohrCutoff S ρ (1 / (200 * ((S.card : ℝ) + 1))) (x - h) : ℂ) * eR (φ (x - h))‖ := by
  classical
  dsimp only [qRank, qCorr, qRadius, qM, qAvg, qEta]
  set d : ℕ := 2 * d₄
  set c_avg : ℝ := c_lin / (4 : ℝ) ^ d
  have hc_avg : 0 < c_avg := by positivity
  set m : ℕ := max 1 ⌈Real.sqrt (4 / c_avg)⌉₊
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_sq : 4 / c_avg ≤ (m : ℝ) ^ 2 := by
    have h1 : Real.sqrt (4 / c_avg) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈Real.sqrt (4 / c_avg)⌉₊)
    calc 4 / c_avg = (Real.sqrt (4 / c_avg)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  set ρ_top : ℝ := min (1 / 512) (ρ₄_min / (4 * (m : ℝ)))
  have hρ_top : 0 < ρ_top := lt_min (by norm_num) (by positivity)
  set ρ₀ : ℝ := ρ_top / 2
  have hρ₀ : 0 < ρ₀ := by positivity
  set η : ℝ := 1 / (400 * ((d : ℝ) + 1))
  have hη : 0 < η := by positivity
  set c₁ : ℝ := Real.sqrt ((c_avg / 64) * (1 / 4 : ℝ) ^ d * (ρ₀ / 2) ^ d * (η * ρ₀ / 2) ^ d)
  have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨hρ₀, hc₁, ?_⟩
  intro P _ hP hP3 f hf hu3
  have : Fact (Nat.Prime P) := ⟨hP⟩
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP.pos
  have h2ne : (2 : ZMod P) ≠ 0 := two_ne_zero_zmod hP3
  have h2inv : (2 : ZMod P) * (2 : ZMod P)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  obtain ⟨S₄, ρ₄, M, hS₄_card, hρ₄_lo, hρ₄_hi, hM_add, hM_zero, hM_neg, hM_symm, hM_corr⟩ :=
    hsymm P hP hP3 hP3 f hf hu3
  set S₅ : Finset (ZMod P) := S₄ ∪ S₄.image fun s => (2 : ZMod P)⁻¹ * s
  have hS₄_sub : S₄ ⊆ S₅ := Finset.subset_union_left
  have hS₅_card : S₅.card ≤ d := by
    have h1 : S₅.card ≤ 2 * d₄ := by
      calc S₅.card ≤ S₄.card + (S₄.image fun s => (2 : ZMod P)⁻¹ * s).card := Finset.card_union_le _ _
        _ ≤ S₄.card + S₄.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ d₄ + d₄ := Nat.add_le_add hS₄_card hS₄_card
        _ = 2 * d₄ := by ring
    exact h1
  obtain ⟨ρ, hρ_mem, hreg⟩ := exists_regular_bohr S₅ hρ_top
  have hρ_lo : ρ₀ ≤ ρ := hρ_mem.1
  have hρ_512 : ρ ≤ 1 / 512 := hρ_mem.2.trans (min_le_left _ _)
  have hρ_128 : ρ ≤ 1 / 128 := by linarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le hρ₀ hρ_lo
  have h2ρ_le : 2 * ρ ≤ ρ₄ / (m : ℝ) := by
    have h1 : ρ ≤ ρ₄_min / (4 * (m : ℝ)) := hρ_mem.2.trans (min_le_right _ _)
    have h2 : ρ₄_min / (4 * (m : ℝ)) ≤ ρ₄ / (4 * (m : ℝ)) :=
      div_le_div_of_nonneg_right hρ₄_lo (by positivity)
    have h3 : 2 * (ρ₄ / (4 * (m : ℝ))) = ρ₄ / (2 * (m : ℝ)) := by ring
    have h4 : ρ₄ / (2 * (m : ℝ)) ≤ ρ₄ / (m : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hmR (by linarith)
    linarith
  set κ : ℝ := 1 / (200 * ((S₅.card : ℝ) + 1))
  set ηS : ℝ := 1 / (400 * ((S₅.card : ℝ) + 1))
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 200 := by
    dsimp [κ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) S₅.card])
  have hηS0 : 0 < ηS := by positivity
  have hηS_ge : η ≤ ηS := one_div_le_one_div_of_le (by positivity) (by
    have : (S₅.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hS₅_card
    linarith)
  have hηS_le : ηS ≤ 1 / 400 := by
    dsimp [ηS]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) S₅.card])
  set B_in : Finset (ZMod P) := BohrSet S₅ (ηS * ρ)
  have hB_in_pos : (0 : ℝ) < (B_in.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S₅ (by positivity))
  have hBρ_pos : (0 : ℝ) < ((BohrSet S₅ ρ).card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S₅ hρ0.le)
  have hcorr_in : c_avg ≤ (B_in.card : ℝ)⁻¹ * ∑ h ∈ B_in, ‖dft P (diffOp h f) (M h)‖ ^ 2 := by
    have h1 := hM_corr S₅ (ηS * ρ) hS₄_sub (by positivity) (by nlinarith)
    have hpow : (4 : ℝ) ^ S₅.card ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hS₅_card
    exact (div_le_div_of_nonneg_left hc_lin.le (by positivity) hpow).trans h1
  let φ₀ : ZMod P → ℝ := fun y => ((M ((2 : ZMod P)⁻¹ * y) * y).val : ℝ) / (P : ℝ)
  set εm : ℝ := 2 * Real.pi / (80 * (m : ℝ))
  have hεm0 : 0 < εm := by positivity
  have hεm_sq : εm ^ 2 ≤ c_avg / 4 := by
    have h1 : εm ≤ 1 / (m : ℝ) := by
      dsimp only [εm]
      rw [div_le_div_iff₀ (by positivity) hmR]
      nlinarith [Real.pi_lt_four]
    calc εm ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := pow_le_pow_left₀ hεm0.le h1 2
      _ = 1 / (m : ℝ) ^ 2 := by ring
      _ ≤ 1 / (4 / c_avg) := one_div_le_one_div_of_le (by positivity) hm_sq
      _ = c_avg / 4 := by field_simp [hc_avg.ne']
  have hphase_approx : ∀ y ∈ BohrSet S₅ (2 * ρ), ∀ h ∈ B_in,
      ‖eR (φ₀ y - φ₀ (y + h)) - eP P (-M h * y - M h * ((2 : ZMod P)⁻¹ * h))‖ ≤ εm :=
    fun _ hy _ hh => phase_approx_step hm1 h2inv hρ0 hρ_512 h2ρ_le hηS_le hM_add hM_symm hy hh
  let ψ : ZMod P → ℝ := bohrCutoff S₅ ρ κ
  let g : ZMod P → ZMod P → ℂ := fun t y => f (y + t) * (ψ y : ℂ) * eR (φ₀ y)
  let LHS : ZMod P → ℂ := fun h =>
    (P : ℂ)⁻¹ * ∑ t : ZMod P, eP P (-M h * t + M h * ((2 : ZMod P)⁻¹ * h)) *
      ∑ y : ZMod P, g t y * starRingEnd ℂ (g t (y + h))
  have hkn_le : 100 * (S₅.card : ℝ) * (κ + ηS) ≤ 3 / 4 := kn_bound S₅.card
  have hsum_lb : (c_avg / 64) * ((BohrSet S₅ ρ).card : ℝ) ^ 2 * (B_in.card : ℝ) ≤
      ∑ h ∈ B_in, ‖LHS h‖ ^ 2 := by
    have h1 : ∑ h ∈ B_in, ((1 / 16 : ℝ) * ((BohrSet S₅ ρ).card : ℝ) ^ 2) *
          (‖dft P (diffOp h f) (M h)‖ ^ 2 / 2 - εm ^ 2) ≤ ∑ h ∈ B_in, ‖LHS h‖ ^ 2 :=
      Finset.sum_le_sum fun h hh =>
        lhs_corr_pointwise_lb hρ0 hκ0 hκ1 hηS0 hηS_le hkn_le hreg hf hεm0 hphase_approx hh
    have h2 : (c_avg / 4) * (B_in.card : ℝ) ≤
        ∑ h ∈ B_in, (‖dft P (diffOp h f) (M h)‖ ^ 2 / 2 - εm ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
      have hsum_c : c_avg * (B_in.card : ℝ) ≤ ∑ h ∈ B_in, ‖dft P (diffOp h f) (M h)‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hcorr_in hB_in_pos.le
        rwa [mul_comm ((B_in.card : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hB_in_pos.ne', mul_one] at this
      nlinarith [mul_le_mul_of_nonneg_left hεm_sq hB_in_pos.le]
    rw [← Finset.mul_sum] at h1
    calc (c_avg / 64) * ((BohrSet S₅ ρ).card : ℝ) ^ 2 * (B_in.card : ℝ)
        = ((1 / 16 : ℝ) * ((BohrSet S₅ ρ).card : ℝ) ^ 2) * ((c_avg / 4) * (B_in.card : ℝ)) := by ring
      _ ≤ ((1 / 16 : ℝ) * ((BohrSet S₅ ρ).card : ℝ) ^ 2) *
            ∑ h ∈ B_in, (‖dft P (diffOp h f) (M h)‖ ^ 2 / 2 - εm ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ ∑ h ∈ B_in, ‖LHS h‖ ^ 2 := h1
  obtain ⟨pmax, _, hpmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod P × ZMod P))
    (fun p => ‖dft P (g p.1) p.2‖) ⟨(0, 0), Finset.mem_univ _⟩
  set Mmax : ℝ := ‖dft P (g pmax.1) pmax.2‖
  have hMmax_ge : ∀ t ξ : ZMod P, ‖dft P (g t) ξ‖ ≤ Mmax := fun t ξ => hpmax (t, ξ) (Finset.mem_univ _)
  have hsum_ub : ∑ h ∈ B_in, ‖LHS h‖ ^ 2 ≤
      (P : ℝ) ^ 2 * Mmax ^ 2 * ((BohrSet S₅ (2 * ρ)).card : ℝ) :=
    lhs_sum_upper_bound hρ0 hκ0 hκ1 hf M φ₀ hMmax_ge
  have hMmax_ge_c₁ : c₁ ≤ Mmax := by
    have hη1 : η ≤ 1 := by
      dsimp [η]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) d]
    exact mmax_ge_c1_of_sum_bounds hS₅_card hρ₀ hρ_lo hρ_512 hη hη1 hηS_ge hηS_le hc_avg
        (norm_nonneg _) (hsum_lb.trans hsum_ub)
  let φ : ZMod P → ℝ := fun y => φ₀ y - ((pmax.2 * y).val : ℝ) / (P : ℝ)
  refine ⟨S₅, ρ, φ, pmax.1, hS₅_card, hρ_lo, hρ_128, hreg,
    isLocQuad_half_M_sub_lin S₄ hρ0 hρ_512 hM_add hM_neg pmax.2, ?_⟩
  have hdft_eq : dft P (g pmax.1) pmax.2 =
      ((P : ℂ)⁻¹) * ∑ x : ZMod P, f x * (bohrCutoff S₅ ρ κ (x - pmax.1) : ℂ) * eR (φ (x - pmax.1)) := by
    unfold dft; refine congrArg ((P : ℂ)⁻¹ * ·) ?_
    rw [← sum_sub_right_zmod (fun y => g pmax.1 y * eP P (-pmax.2 * y)) pmax.1]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [g, ψ, φ]
    rw [sub_add_cancel, mul_assoc]
    refine congrArg ((f x * (bohrCutoff S₅ ρ κ (x - pmax.1) : ℂ)) * ·) ?_
    rw [sub_eq_add_neg (φ₀ (x - pmax.1)), eR_add, eR_neg]
    change eR (φ₀ (x - pmax.1)) * eP P (-pmax.2 * (x - pmax.1)) =
      eR (φ₀ (x - pmax.1)) * (eP P (pmax.2 * (x - pmax.1)))⁻¹
    rw [← eP_neg, neg_mul]
  rw [← hdft_eq]
  exact hMmax_ge_c₁

end

end BilateralAnchor

namespace BilateralAnchor

private lemma qM_log {d : ℕ} {c U : ℝ} (hU : 1 ≤ U) (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : -(10 * U) ≤ Real.log (qAvg d c)) :
    Real.log (qM d c : ℝ) ≤ 10 * U := by
  have ha0 : 0 < qAvg d c := by unfold qAvg; positivity
  have ha1 : qAvg d c ≤ 1 := (div_le_one (by positivity : 0 < (4 : ℝ)^d)).mpr
    (hc1.trans (one_le_pow₀ (by norm_num)))
  have hs : 1 ≤ Real.sqrt (4 / qAvg d c) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    rw [one_pow, one_le_div ha0]
    linarith
  have hm : 1 ≤ ⌈Real.sqrt (4 / qAvg d c)⌉₊ := by
    exact_mod_cast hs.trans (Nat.le_ceil _)
  rw [qM, max_eq_right hm]
  refine (Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.ceil_le_two_mul
    (by linarith : (2 : ℝ)⁻¹ ≤ Real.sqrt (4 / qAvg d c)))).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by positivity),
    Real.log_div (by norm_num) ha0.ne']
  linarith only [ha, hU, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private lemma qRadius_bound {d : ℕ} {R U : ℝ} (hU : 1 ≤ U) (hRU : R ≤ U)
    (hm : Real.log (qM d (Real.exp (-R)) : ℝ) ≤ 10 * U) :
    Real.exp (-(600 * U)) ≤ qRadius d (Real.exp (-(200 * R))) (Real.exp (-R)) := by
  have hm0 : (0 : ℝ) < (qM d (Real.exp (-R)) : ℝ) :=
    Nat.cast_pos.mpr (show 1 ≤ qM d (Real.exp (-R)) from le_max_left _ _)
  rw [qRadius, le_div_iff₀ (by norm_num)]
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  refine le_min ?_ ?_
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_exp, one_div, Real.log_inv]
    linarith only [h2, hU, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 512)]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_exp,
      Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_mul (by norm_num) hm0.ne']
    linarith only [h2, hU, hRU, hm, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private lemma qCorr_bound {d : ℕ} {ρ c U : ℝ} (hU : 1 ≤ U) (hd : (d : ℝ) ≤ 2 * U)
    (hc : 0 < c) (ha : -(10 * U) ≤ Real.log (qAvg d c))
    (hρ : Real.exp (-(600 * U)) ≤ ρ) :
    Real.exp (-(10000 * U^2)) ≤ qCorr d ρ c := by
  have hρ0 := (Real.exp_pos _).trans_le hρ
  have ha0 : 0 < qAvg d c := by unfold qAvg; positivity
  have hη0 : 0 < qEta d := by unfold qEta; positivity
  have hη : -(500 * U) ≤ Real.log (qEta d) := by
    rw [qEta, one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity)]
    linarith only [hd, hU, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 400),
      Real.log_le_sub_one_of_pos (by positivity : 0 < (d : ℝ) + 1)]
  have hρlog := Real.log_le_log (Real.exp_pos _) hρ
  rw [Real.log_exp] at hρlog
  have hterm : -(2000 * U) ≤
      -Real.log 4 + (Real.log ρ - Real.log 2) + (Real.log (qEta d) + Real.log ρ - Real.log 2) := by
    linarith only [hη, hρlog, hU, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hU0 : 0 ≤ U := by linarith only [hU]
  have hprod := mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg (α := ℝ) d)
  have hdU := mul_le_mul_of_nonneg_right hd hU0
  unfold qCorr
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_exp, Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div ha0.ne' (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow,
    one_div, Real.log_inv, Real.log_div hρ0.ne' (by norm_num),
    Real.log_div (by positivity) (by norm_num), Real.log_mul hη0.ne' hρ0.ne']
  linarith only [hU, ha, hprod, hdU, mul_le_mul_of_nonneg_left hU hU0,
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64)]

theorem q_bounds {R : ℝ} (hR : 1 ≤ R) :
    let d := qRank ⌊10 ^ 48 * R ^ 5⌋₊
    let ρ := qRadius d (Real.exp (-(200 * R))) (Real.exp (-R))
    let c := qCorr d ρ (Real.exp (-R))
    (d : ℝ) ≤ 10^110 * R^10 ∧ Real.exp (-(10^110 * R^10)) ≤ ρ ∧
      Real.exp (-(10^110 * R^10)) ≤ c := by
  let U := 10 ^ 48 * R ^ 5
  let d := qRank ⌊U⌋₊
  have hRU : R ≤ U := (le_self_pow₀ hR (by decide : 5 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hU := hR.trans hRU
  have hd : (d : ℝ) ≤ 2 * U := by
    unfold d qRank
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ U)) (by norm_num)
  have ha : -(10 * U) ≤ Real.log (qAvg d (Real.exp (-R))) := by
    rw [qAvg, Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_pow]
    linarith only [hd, hRU, hU, mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)) (Nat.cast_nonneg (α := ℝ) d)]
  have hm := qM_log hU (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)) ha
  have hρ := qRadius_bound hU hRU hm
  have hc := qCorr_bound hU hd (Real.exp_pos _) ha hρ
  have hscale : 10000 * U^2 ≤ 10^110 * R^10 := by
    unfold U
    rw [mul_pow, ← pow_mul R, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hdom : 600 * U ≤ 10^110 * R^10 := by
    linarith only [hscale, hU, le_self_pow₀ hU (by decide : 2 ≠ 0)]
  exact ⟨by change (d : ℝ) ≤ _; linarith only [hd, hdom, hU],
    (Real.exp_le_exp.mpr (neg_le_neg hdom)).trans hρ,
    (Real.exp_le_exp.mpr (neg_le_neg hscale)).trans hc⟩

end BilateralAnchor

namespace BilateralAnchor
open Finset MrtTt2018

noncomputable def inverseCost (δ : ℝ) := 10 ^ 110 * linearCost δ ^ 10

/-- A quasipolynomial inverse theorem in prime cyclic groups.
The same explicit function of the norm controls rank, log inverse radius,
and log inverse correlation. -/
theorem quantitative_u3_inverse {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    {P : ℕ} [NeZero P] (hp : P.Prime) (hp3 : 3 ≤ P)
    (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ^ 8 ≤ u3NormPow8 f) :
    ∃ (S : Finset (ZMod P)) (ρ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P),
      (S.card : ℝ) ≤ inverseCost δ ∧ Real.exp (-inverseCost δ) ≤ ρ ∧ ρ ≤ 1 / 128 ∧
      IsRegularBohr S ρ ∧ IsLocQuad S ρ φ ∧
      Real.exp (-inverseCost δ) ≤ ‖((P : ℂ)⁻¹) * ∑ x : ZMod P, f x *
        (bohrCutoff S ρ (1 / (200 * ((S.card : ℝ) + 1))) (x - t) : ℂ) * eR (φ (x - t))‖ := by
  let R := linearCost δ
  have hR : 1 ≤ R := (linear_bounds hδ h1).2.1
  have h := u3_inverse_bohr_quant δ ⌊10 ^ 48 * R ^ 5⌋₊ (Real.exp (-(200 * R))) (Real.exp (-R))
    (Real.exp_pos _) (Real.exp_pos _) (by
      intro p _ hprime _ _ g hg hu3
      obtain ⟨S, M, hs, ha, hz, hn, hc⟩ := linearize_u3 hδ h1 hprime g hg hu3
      obtain ⟨T, ρ, hT, hrest⟩ := u3_symmetry_refinement g hg R (Real.exp (-R))
        hR le_rfl S M hs ha hz hn (fun U r _ hr _ => hc U r hr)
      exact ⟨T, ρ, M, Nat.le_floor hT, hrest⟩)
  obtain ⟨S, ρ, φ, t, hs, hr, hr', hreg, hq, hc⟩ := h.2.2 P hp hp3 f hf hu
  obtain ⟨hd, hρ, hcor⟩ := q_bounds hR
  exact ⟨S, ρ, φ, t, (Nat.cast_le.mpr hs).trans hd, hρ.trans hr, hr', hreg, hq, hcor.trans hc⟩

end BilateralAnchor
