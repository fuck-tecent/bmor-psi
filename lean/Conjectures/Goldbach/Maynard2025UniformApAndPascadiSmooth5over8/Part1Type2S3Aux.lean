import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S2
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S3V0

/-!
`Part1Type2S3`: Stage-3 Cauchy–Schwarz, 2D smoothing and Poisson summation in `(n₁, n₁')`,
and assembly with `type2_s3_Vne0_bound` and `type2_s3_V0_bound` (`part1_type2_stage3_bound`).
-/

namespace MaynardPascadi.Part1Type2S3

open Finset Filter MeasureTheory Set Real Complex
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Type2S1
open MaynardPascadi.Part1Type2S2

noncomputable section

/-! ### 1. Elementary helpers: congruence count, phase combination, and compact kernel defs -/

/-- The number of `n ∈ Icc 1 M` with `(n : ZMod m) = x0` is at most `M / m + 1`. -/
lemma card_Icc_zmod_eq_le {m M : ℕ} (_hm : 1 ≤ m) [NeZero m] (x0 : ZMod m) :
    ((Finset.Icc 1 M).filter (fun n : ℕ => (n : ZMod m) = x0)).card ≤ M / m + 1 := by
  have hinj : Set.InjOn (fun n : ℕ => n / m)
      (((Finset.Icc 1 M).filter (fun n : ℕ => (n : ZMod m) = x0) : Finset ℕ) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    have h1 : (n₁ : ZMod m) = x0 := (Finset.mem_filter.mp hn₁).2
    have h2 : (n₂ : ZMod m) = x0 := (Finset.mem_filter.mp hn₂).2
    have hmod : n₁ % m = n₂ % m := (ZMod.natCast_eq_natCast_iff' n₁ n₂ m).mp (h1.trans h2.symm)
    have he1 := Nat.div_add_mod n₁ m
    have he2 := Nat.div_add_mod n₂ m
    dsimp only at hdiv
    rw [← he1, ← he2, hdiv, hmod]
  have himg : ((Finset.Icc 1 M).filter (fun n : ℕ => (n : ZMod m) = x0)).image (fun n : ℕ => n / m) ⊆
      Finset.Icc 0 (M / m) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
  calc ((Finset.Icc 1 M).filter (fun n : ℕ => (n : ZMod m) = x0)).card
      = (((Finset.Icc 1 M).filter (fun n : ℕ => (n : ZMod m) = x0)).image (fun n : ℕ => n / m)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 0 (M / m)).card := Finset.card_le_card himg
    _ = M / m + 1 := by rw [Nat.card_Icc, Nat.sub_zero]

/-- Compact inner 5-Kloosterman sum matching `type2S3AbsSum` verbatim. -/
def s3Term5K (a : ℕ → ℕ → ℤ) (L_G d g r₁ r₁' r₂ r₂' : ℕ) (h h' h₂ h₂' : ℤ) : ℝ :=
  let s₁ := r₁ / g; let s₁' := r₁' / g; let s₂ := r₂ / g; let s₂' := r₂' / g
  if hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
      (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
      (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
      s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
      (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g) then
    let : NeZero (d * g) := ⟨by omega⟩
    let : NeZero s₁ := ⟨by omega⟩
    let : NeZero s₁' := ⟨by omega⟩
    let : NeZero s₂ := ⟨by omega⟩
    let : NeZero s₂' := ⟨by omega⟩
    let y_dg : ZMod (d * g) :=
      (a d r₁ : ZMod (d * g)) *
        ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
          ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
           (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
         (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
          ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
           (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
    let B_s2 : ZMod s₂ :=
      ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂) -
       (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) *
      (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)
    let B_s2' : ZMod s₂' :=
      ((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂') -
       (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) *
      (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')
    let B_s1 : ZMod s₁ :=
      (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
        ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
         (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
    let B_s1' : ZMod s₁' :=
      (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
        ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
         (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
    ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
      ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
        ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
          ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
            let x_dg : ZMod (d * g) :=
              ((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                  (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
               (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                  (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
              (a d r₁ : ZMod (d * g))⁻¹
            let U_dg : ZMod (d * g) :=
              x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
                ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
                  (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))
            ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖ *
              ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖ *
              ‖kloostermanSum (d * g) U_dg y_dg‖ *
              ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁)) B_s1‖ *
              ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁')) B_s1'‖
  else 0

/-- Compact inner 2D `(n₁, n₁')` smoothed sum over `(ℓ, ℓ₂)` before 2D Poisson. -/
def s3Term2D (a : ℕ → ℕ → ℤ) (M N : ℝ) (L_G N_cap d g r₁ r₁' r₂ r₂' : ℕ)
    (h h' h₂ h₂' : ℤ) [NeZero (d * g)] (r_ratio : (ZMod (d * g))ˣ) : ℂ :=
  let s₁ := r₁ / g; let s₁' := r₁' / g; let s₂ := r₂ / g; let s₂' := r₂' / g
  if hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
      (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
      (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
      s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
      (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g) then
    let : NeZero s₁ := ⟨by omega⟩
    let : NeZero s₁' := ⟨by omega⟩
    let : NeZero s₂ := ⟨by omega⟩
    let : NeZero s₂' := ⟨by omega⟩
    let y_dg : ZMod (d * g) :=
      (a d r₁ : ZMod (d * g)) *
        ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
          ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
           (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
         (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
          ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
           (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
    let B_s2 : ZMod s₂ :=
      ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂) -
       (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) *
      (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)
    let B_s2' : ZMod s₂' :=
      ((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂') -
       (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) *
      (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')
    let B_s1 : ZMod s₁ :=
      (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
        ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
         (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
    let B_s1' : ZMod s₁' :=
      (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
        ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
         (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
    ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
      ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
        let x_dg : ZMod (d * g) :=
          ((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
              (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
           (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
              (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
          (a d r₁ : ZMod (d * g))⁻¹
        (𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
          starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
          starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * M / ((d * g * s₁ * s₂' : ℕ) : ℝ))) *
          𝓕 (dispPhiS : ℝ → ℂ) ((h₂' : ℝ) * M / ((d * g * s₁' * s₂' : ℕ) : ℝ)) *
          𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
          starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((ℓ₂ : ℝ) * N / ((d * g * s₂' : ℕ) : ℝ))) *
          kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2 *
          starRingEnd ℂ (kloostermanSum s₂' ((ℓ₂ : ZMod s₂') *
            (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2')) *
        ∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * g * s₁)),
          ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * g * s₁') ∧
              (n₁' : ZMod (d * g)) = (r_ratio : ZMod (d * g)) * (n₁ : ZMod (d * g))),
            ((dispPhi ((n₁ : ℝ) / N) : ℝ) : ℂ) * ((dispPhi ((n₁' : ℝ) / N) : ℝ) : ℂ) *
              ZMod.stdAddChar (x_dg * (n₁ : ZMod (d * g)) + y_dg * (n₁ : ZMod (d * g))⁻¹) *
              ZMod.stdAddChar (B_s1 * (n₁ : ZMod s₁)⁻¹) *
              ZMod.stdAddChar (B_s1' * (n₁' : ZMod s₁')⁻¹)
  else 0

private lemma zmod_inv_triple {m : ℕ} [NeZero m] {x y z : ℕ}
    (hx : x.Coprime m) (hy : y.Coprime m) (hz : z.Coprime m) (hxyz : (x * y * z).Coprime m) :
    (↑(ZMod.unitOfCoprime (x * y * z) hxyz)⁻¹ : ZMod m) =
      (x : ZMod m)⁻¹ * (↑(ZMod.unitOfCoprime y hy)⁻¹ : ZMod m) * (↑(ZMod.unitOfCoprime z hz)⁻¹ : ZMod m) := by
  have hux : IsUnit (x : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hx
  have huxyz : IsUnit ((x * y * z : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hxyz
  have hL : ((x * y * z : ℕ) : ZMod m) * (↑(ZMod.unitOfCoprime (x * y * z) hxyz)⁻¹ : ZMod m) = 1 := by
    simp [ZMod.coe_unitOfCoprime]
  have hy1 : (y : ZMod m) * (↑(ZMod.unitOfCoprime y hy)⁻¹ : ZMod m) = 1 := by simp [ZMod.coe_unitOfCoprime]
  have hz1 : (z : ZMod m) * (↑(ZMod.unitOfCoprime z hz)⁻¹ : ZMod m) = 1 := by simp [ZMod.coe_unitOfCoprime]
  have hx1 : (x : ZMod m) * (x : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hux
  have hR : ((x * y * z : ℕ) : ZMod m) *
      ((x : ZMod m)⁻¹ * (↑(ZMod.unitOfCoprime y hy)⁻¹ : ZMod m) * (↑(ZMod.unitOfCoprime z hz)⁻¹ : ZMod m)) = 1 := by
    push_cast
    calc (x : ZMod m) * (y : ZMod m) * (z : ZMod m) *
          ((x : ZMod m)⁻¹ * (↑(ZMod.unitOfCoprime y hy)⁻¹ : ZMod m) * (↑(ZMod.unitOfCoprime z hz)⁻¹ : ZMod m))
        = ((x : ZMod m) * (x : ZMod m)⁻¹) * ((y : ZMod m) * (↑(ZMod.unitOfCoprime y hy)⁻¹ : ZMod m)) *
          ((z : ZMod m) * (↑(ZMod.unitOfCoprime z hz)⁻¹ : ZMod m)) := by ring
      _ = 1 * 1 * 1 := by rw [hx1, hy1, hz1]
      _ = 1 := by ring
  exact huxyz.mul_left_cancel (hL.trans hR.symm)

private lemma type2PhaseDG_eq_stdAddChar {d g s₁ s₂ n₁ : ℕ} {a₁ h : ℤ} [NeZero (d * g)]
    (hdg : 1 ≤ d * g) (hn : n₁.Coprime (d * g)) (hs1 : s₁.Coprime (d * g)) (hs2 : s₂.Coprime (d * g)) :
    type2PhaseDG d g s₁ s₂ n₁ a₁ h =
      ZMod.stdAddChar ((h : ZMod (d * g)) * (a₁ : ZMod (d * g)) * (n₁ : ZMod (d * g))⁻¹ *
        (↑(ZMod.unitOfCoprime s₁ hs1)⁻¹ : ZMod (d * g)) *
        (↑(ZMod.unitOfCoprime s₂ hs2)⁻¹ : ZMod (d * g))) := by
  unfold type2PhaseDG
  have hc : 1 ≤ d * g ∧ (n₁ * s₁ * s₂).Coprime (d * g) := ⟨hdg, (hn.mul_left hs1).mul_left hs2⟩
  rw [dite_eq_left hc]
  dsimp only
  rw [zmod_inv_triple hn hs1 hs2 hc.2]
  exact congrArg ZMod.stdAddChar (by ring)

private lemma type2PhaseS1_eq_stdAddChar {d g s₁ s₂ n₁ : ℕ} {a₁ h : ℤ} [NeZero s₁]
    (hs1 : 1 ≤ s₁) (hn : n₁.Coprime s₁) (hdg : (d * g).Coprime s₁) (hs2 : s₂.Coprime s₁) :
    type2PhaseS1 d g s₁ s₂ n₁ a₁ h =
      ZMod.stdAddChar ((h : ZMod s₁) * (a₁ : ZMod s₁) * (n₁ : ZMod s₁)⁻¹ *
        (↑(ZMod.unitOfCoprime (d * g) hdg)⁻¹ : ZMod s₁) *
        (↑(ZMod.unitOfCoprime s₂ hs2)⁻¹ : ZMod s₁)) := by
  unfold type2PhaseS1
  have hc : 1 ≤ s₁ ∧ (n₁ * (d * g) * s₂).Coprime s₁ := ⟨hs1, (hn.mul_left hdg).mul_left hs2⟩
  rw [dite_eq_left hc]
  dsimp only
  rw [zmod_inv_triple hn hdg hs2 hc.2]
  exact congrArg ZMod.stdAddChar (by ring)

/-- Combine all `type2PhaseDG`, `type2PhaseS1`, and Stage-2 `x0`-phase factors in `Ỹ * conj Ỹ`
into the exact 2D Poisson phase for `(n₁, n₁')`. -/
lemma phase_s3_combine
    {d g s₁ s₁' s₂ s₂' n₁ n₁' : ℕ} {a₁ a₁' a₂ a₂' h h' h₂ h₂' ℓ ℓ₂ : ℤ}
    (hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
      (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
      (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
      s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
      a₁.natAbs.Coprime (d * g) ∧ a₁'.natAbs.Coprime (d * g))
    [NeZero (d * g)] [NeZero s₁] [NeZero s₁'] [NeZero s₂] [NeZero s₂']
    (hn1 : n₁.Coprime (d * g * s₁)) (hn1' : n₁'.Coprime (d * g * s₁'))
    (hrat : (n₁' : ZMod (d * g)) = (a₁' : ZMod (d * g)) * (a₁ : ZMod (d * g))⁻¹ * (n₁ : ZMod (d * g))) :
    (type2PhaseDG d g s₁ s₂ n₁ a₁ h * starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' a₁' h')) *
      (type2PhaseS1 d g s₁ s₂ n₁ a₁ h * starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' a₁' h')) *
      ZMod.stdAddChar ((((a₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a₁ : ZMod (d * g))⁻¹) * (ℓ : ZMod (d * g))) *
        (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
      (starRingEnd ℂ (type2PhaseDG d g s₁ s₂' n₁ a₁ h₂ * starRingEnd ℂ (type2PhaseDG d g s₁' s₂' n₁' a₁' h₂')) *
        starRingEnd ℂ (type2PhaseS1 d g s₁ s₂' n₁ a₁ h₂ * starRingEnd ℂ (type2PhaseS1 d g s₁' s₂' n₁' a₁' h₂')) *
        starRingEnd ℂ (ZMod.stdAddChar ((((a₂' : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a₁ : ZMod (d * g))⁻¹) *
          (ℓ₂ : ZMod (d * g))) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))) =
    let y_dg : ZMod (d * g) :=
      (a₁ : ZMod (d * g)) *
        ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
          ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
           (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
         (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
          ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
           (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
    let x_dg : ZMod (d * g) :=
      ((ℓ : ZMod (d * g)) * (a₂ : ZMod (d * g)) *
          (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
       (ℓ₂ : ZMod (d * g)) * (a₂' : ZMod (d * g)) *
          (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
      (a₁ : ZMod (d * g))⁻¹
    let B_s1 : ZMod s₁ :=
      (a₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
        ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
         (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
    let B_s1' : ZMod s₁' :=
      (a₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
        ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
         (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
    ZMod.stdAddChar (x_dg * (n₁ : ZMod (d * g)) + y_dg * (n₁ : ZMod (d * g))⁻¹) *
      ZMod.stdAddChar (B_s1 * (n₁ : ZMod s₁)⁻¹) *
      ZMod.stdAddChar (B_s1' * (n₁' : ZMod s₁')⁻¹) := by
  dsimp only
  have hn1_dg : n₁.Coprime (d * g) := hn1.coprime_dvd_right (dvd_mul_right _ _)
  have hn1_s1 : n₁.Coprime s₁ := hn1.coprime_dvd_right (dvd_mul_left _ _)
  have hn1'_dg : n₁'.Coprime (d * g) := hn1'.coprime_dvd_right (dvd_mul_right _ _)
  have hn1'_s1' : n₁'.Coprime s₁' := hn1'.coprime_dvd_right (dvd_mul_left _ _)
  have hu_n1_dg : IsUnit (n₁ : ZMod (d * g)) := (ZMod.isUnit_iff_coprime _ _).mpr hn1_dg
  have hu_n1'_dg : IsUnit (n₁' : ZMod (d * g)) := (ZMod.isUnit_iff_coprime _ _).mpr hn1'_dg
  have hu_a1_dg : IsUnit (a₁ : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime hcop.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have ha1'_inv : (a₁' : ZMod (d * g)) * (n₁' : ZMod (d * g))⁻¹ = (a₁ : ZMod (d * g)) * (n₁ : ZMod (d * g))⁻¹ := by
    apply hu_n1'_dg.mul_right_cancel
    have hL : (a₁' : ZMod (d * g)) * (n₁' : ZMod (d * g))⁻¹ * (n₁' : ZMod (d * g)) = (a₁' : ZMod (d * g)) := by
      rw [mul_assoc, ZMod.inv_mul_of_unit _ hu_n1'_dg, mul_one]
    have hR : (a₁ : ZMod (d * g)) * (n₁ : ZMod (d * g))⁻¹ * (n₁' : ZMod (d * g)) = (a₁' : ZMod (d * g)) := by
      rw [hrat]
      calc (a₁ : ZMod (d * g)) * (n₁ : ZMod (d * g))⁻¹ *
            ((a₁' : ZMod (d * g)) * (a₁ : ZMod (d * g))⁻¹ * (n₁ : ZMod (d * g)))
          = (a₁' : ZMod (d * g)) * ((a₁ : ZMod (d * g)) * (a₁ : ZMod (d * g))⁻¹) *
            ((n₁ : ZMod (d * g))⁻¹ * (n₁ : ZMod (d * g))) := by ring
        _ = (a₁' : ZMod (d * g)) * 1 * 1 := by
            rw [ZMod.mul_inv_of_unit _ hu_a1_dg, ZMod.inv_mul_of_unit _ hu_n1_dg]
        _ = (a₁' : ZMod (d * g)) := by ring
    exact hL.trans hR.symm
  have hDG1 := type2PhaseDG_eq_stdAddChar (a₁ := a₁) (h := h) hcop.1 hn1_dg hcop.2.2.2.2.2.1.symm hcop.2.2.2.2.2.2.2.1.symm
  have hDG2 : type2PhaseDG d g s₁' s₂ n₁' a₁' h' =
      ZMod.stdAddChar ((h' : ZMod (d * g)) * (a₁ : ZMod (d * g)) * (n₁ : ZMod (d * g))⁻¹ *
        (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
        (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) := by
    rw [type2PhaseDG_eq_stdAddChar hcop.1 hn1'_dg hcop.2.2.2.2.2.2.1.symm hcop.2.2.2.2.2.2.2.1.symm]
    refine congrArg ZMod.stdAddChar ?_
    have h1 : (h' : ZMod (d * g)) * (a₁' : ZMod (d * g)) * (n₁' : ZMod (d * g))⁻¹ =
        (h' : ZMod (d * g)) * ((a₁' : ZMod (d * g)) * (n₁' : ZMod (d * g))⁻¹) := by ring
    rw [h1, ha1'_inv]; ring
  have hDG3 := type2PhaseDG_eq_stdAddChar (a₁ := a₁) (h := h₂) hcop.1 hn1_dg hcop.2.2.2.2.2.1.symm hcop.2.2.2.2.2.2.2.2.1.symm
  have hDG4 : type2PhaseDG d g s₁' s₂' n₁' a₁' h₂' =
      ZMod.stdAddChar ((h₂' : ZMod (d * g)) * (a₁ : ZMod (d * g)) * (n₁ : ZMod (d * g))⁻¹ *
        (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
        (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) := by
    rw [type2PhaseDG_eq_stdAddChar hcop.1 hn1'_dg hcop.2.2.2.2.2.2.1.symm hcop.2.2.2.2.2.2.2.2.1.symm]
    refine congrArg ZMod.stdAddChar ?_
    have h1 : (h₂' : ZMod (d * g)) * (a₁' : ZMod (d * g)) * (n₁' : ZMod (d * g))⁻¹ =
        (h₂' : ZMod (d * g)) * ((a₁' : ZMod (d * g)) * (n₁' : ZMod (d * g))⁻¹) := by ring
    rw [h1, ha1'_inv]; ring
  have hS1_1 := type2PhaseS1_eq_stdAddChar (a₁ := a₁) (h := h) hcop.2.1 hn1_s1 hcop.2.2.2.2.2.1 hcop.2.2.2.2.2.2.2.2.2.1.symm
  have hS1_2 := type2PhaseS1_eq_stdAddChar (a₁ := a₁') (h := h') hcop.2.2.1 hn1'_s1' hcop.2.2.2.2.2.2.1 hcop.2.2.2.2.2.2.2.2.2.2.1.symm
  have hS1_3 := type2PhaseS1_eq_stdAddChar (a₁ := a₁) (h := h₂) hcop.2.1 hn1_s1 hcop.2.2.2.2.2.1 hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hS1_4 := type2PhaseS1_eq_stdAddChar (a₁ := a₁') (h := h₂') hcop.2.2.1 hn1'_s1' hcop.2.2.2.2.2.2.1 hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  rw [hDG1, hDG2, hDG3, hDG4, hS1_1, hS1_2, hS1_3, hS1_4]
  simp only [map_mul, conj_stdAddChar]
  have hcomb_dg :
      ZMod.stdAddChar ((h : ZMod (d * g)) * (a₁ : ZMod (d * g)) * (n₁ : ZMod (d * g))⁻¹ *
        (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
        (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
      ZMod.stdAddChar (-((h' : ZMod (d * g)) * (a₁ : ZMod (d * g)) * (n₁ : ZMod (d * g))⁻¹ *
        (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
        (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)))) *
      ZMod.stdAddChar (-((h₂ : ZMod (d * g)) * (a₁ : ZMod (d * g)) * (n₁ : ZMod (d * g))⁻¹ *
        (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
        (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)))) *
      ZMod.stdAddChar ((h₂' : ZMod (d * g)) * (a₁ : ZMod (d * g)) * (n₁ : ZMod (d * g))⁻¹ *
        (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
        (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
      ZMod.stdAddChar ((a₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a₁ : ZMod (d * g))⁻¹ * (ℓ : ZMod (d * g)) *
        (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
      ZMod.stdAddChar (-((a₂' : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a₁ : ZMod (d * g))⁻¹ * (ℓ₂ : ZMod (d * g)) *
        (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)))) =
      ZMod.stdAddChar ((((ℓ : ZMod (d * g)) * (a₂ : ZMod (d * g)) *
          (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
        (ℓ₂ : ZMod (d * g)) * (a₂' : ZMod (d * g)) *
          (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
        (a₁ : ZMod (d * g))⁻¹) * (n₁ : ZMod (d * g)) +
        ((a₁ : ZMod (d * g)) *
          ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
             (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
           (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
             (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))) *
        (n₁ : ZMod (d * g))⁻¹) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  have hcomb_s1 :
      ZMod.stdAddChar ((h : ZMod s₁) * (a₁ : ZMod s₁) * (n₁ : ZMod s₁)⁻¹ *
        (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
        (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁)) *
      ZMod.stdAddChar (-((h₂ : ZMod s₁) * (a₁ : ZMod s₁) * (n₁ : ZMod s₁)⁻¹ *
        (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
        (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))) =
      ZMod.stdAddChar (((a₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
        ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
         (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))) *
        (n₁ : ZMod s₁)⁻¹) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have hcomb_s1' :
      ZMod.stdAddChar (-((h' : ZMod s₁') * (a₁' : ZMod s₁') * (n₁' : ZMod s₁')⁻¹ *
        (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
        (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))) *
      ZMod.stdAddChar ((h₂' : ZMod s₁') * (a₁' : ZMod s₁') * (n₁' : ZMod s₁')⁻¹ *
        (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
        (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁')) =
      ZMod.stdAddChar (((a₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
        ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
         (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))) *
        (n₁' : ZMod s₁')⁻¹) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [← hcomb_dg, ← hcomb_s1, ← hcomb_s1']; ring

private lemma norm_prod6_le_pow6 {C0 : ℝ} (hC0 : 0 ≤ C0) {z₁ z₂ z₃ z₄ z₅ z₆ : ℂ}
    (h1 : ‖z₁‖ ≤ C0) (h2 : ‖z₂‖ ≤ C0) (h3 : ‖z₃‖ ≤ C0) (h4 : ‖z₄‖ ≤ C0) (h5 : ‖z₅‖ ≤ C0) (h6 : ‖z₆‖ ≤ C0) :
    ‖z₁ * z₂ * z₃ * z₄ * z₅ * z₆‖ ≤ C0 ^ 6 := by
  simp only [norm_mul]
  have hp1 := mul_le_mul h1 h2 (norm_nonneg _) hC0
  have hp2 := mul_le_mul hp1 h3 (norm_nonneg _) (by positivity)
  have hp3 := mul_le_mul hp2 h4 (norm_nonneg _) (by positivity)
  have hp4 := mul_le_mul hp3 h5 (norm_nonneg _) (by positivity)
  have hp5 := mul_le_mul hp4 h6 (norm_nonneg _) (by positivity)
  calc _ ≤ C0 * C0 * C0 * C0 * C0 * C0 := hp5
    _ = C0 ^ 6 := by ring

private lemma norm_s3Term2D_per_ell {K_dec : ℕ} (hKdec : 2 ≤ K_dec)
    {C0 C_tr : ℝ} (hC0 : 0 < C0) (hC_tr : 0 < C_tr)
    (hF_bd : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C0)
    (hdecK : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C_tr / (1 + |ξ|) ^ K_dec)
    {D R G L_G N_cap d g s₁ s₁' s₂ s₂' : ℕ} {N T_trunc : ℝ}
    (hD : 1 ≤ D) (hG : 1 ≤ G) (hLG : 1 ≤ L_G)
    (hN : 1 ≤ N) (hT : 1 ≤ T_trunc) (hNcap : ⌈3 * N⌉₊ ≤ N_cap)
    (hdg_ge : (D : ℝ) * (G : ℝ) ≤ ((d * g : ℕ) : ℝ))
    (hdg_le : ((d * g : ℕ) : ℝ) ≤ 4 * (D : ℝ) * (G : ℝ))
    (hs1_le : (s₁ : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ))
    (hs1'_le : (s₁' : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ))
    (hLG1 : (((d * g) * s₁ : ℕ) : ℝ) / N * T_trunc ≤ (L_G : ℝ))
    (hLG2 : (((d * g) * s₁' : ℕ) : ℝ) / N * T_trunc ≤ (L_G : ℝ))
    (hdg1 : 1 ≤ d * g) (hs1_1 : 1 ≤ s₁) (hs1'_1 : 1 ≤ s₁') (hs2_1 : 1 ≤ s₂) (hs2'_1 : 1 ≤ s₂')
    (hc1 : (d * g).Coprime s₁) (hc1' : (d * g).Coprime s₁')
    (hc2 : (d * g).Coprime s₂) (hc2' : (d * g).Coprime s₂')
    [NeZero (d * g)] [NeZero s₁] [NeZero s₁'] [NeZero s₂] [NeZero s₂']
    (r_ratio : (ZMod (d * g))ˣ) {r_val : ZMod (d * g)} (hr_ratio : (r_ratio : ZMod (d * g)) = r_val)
    {F6 : ℂ} {x_dg y_dg : ZMod (d * g)} {B_s2 : ZMod s₂} {B_s2' : ZMod s₂'} {B_s1 : ZMod s₁} {B_s1' : ZMod s₁'}
    {ℓ ℓ₂ : ℤ} (hF6 : ‖F6‖ ≤ C0 ^ 6) :
    (1 / ((s₂ : ℝ) * (s₂' : ℝ))) *
      ‖(F6 *
        kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hc2)⁻¹ : ZMod s₂)) B_s2 *
        starRingEnd ℂ (kloostermanSum s₂' ((ℓ₂ : ZMod s₂') *
          (↑(ZMod.unitOfCoprime (d * g) hc2')⁻¹ : ZMod s₂')) B_s2')) *
      ∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * g * s₁)),
        ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * g * s₁') ∧
            (n₁' : ZMod (d * g)) = (r_ratio : ZMod (d * g)) * (n₁ : ZMod (d * g))),
          ((dispPhi ((n₁ : ℝ) / N) : ℝ) : ℂ) * ((dispPhi ((n₁' : ℝ) / N) : ℝ) : ℂ) *
            ZMod.stdAddChar (x_dg * (n₁ : ZMod (d * g)) + y_dg * (n₁ : ZMod (d * g))⁻¹) *
            ZMod.stdAddChar (B_s1 * (n₁ : ZMod s₁)⁻¹) *
            ZMod.stdAddChar (B_s1' * (n₁' : ZMod s₁')⁻¹)‖ ≤
    C0 ^ 8 * N ^ 2 * (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * (s₂ : ℝ) * (s₂' : ℝ))) *
      (∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
        ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
          ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hc2)⁻¹ : ZMod s₂)) B_s2‖ *
          ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hc2')⁻¹ : ZMod s₂')) B_s2'‖ *
          ‖kloostermanSum (d * g)
            (x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hc1.symm)⁻¹ : ZMod (d * g)) +
              r_val * (k₂ : ZMod (d * g)) *
                (↑(ZMod.unitOfCoprime s₁' hc1'.symm)⁻¹ : ZMod (d * g))) y_dg‖ *
          ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hc1)⁻¹ : ZMod s₁)) B_s1‖ *
          ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hc1')⁻¹ : ZMod s₁')) B_s1'‖) +
    256 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) *
      (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hNpos : (0 : ℝ) < N := by linarith
  have hs2_posR : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs2_1
  have hs2'_posR : (0 : ℝ) < (s₂' : ℝ) := Nat.cast_pos.mpr hs2'_1
  set T_tail : ℝ := 256 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) *
    (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1)
  set K2 := kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hc2)⁻¹ : ZMod s₂)) B_s2
  set K2' := kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hc2')⁻¹ : ZMod s₂')) B_s2'
  have h2d := type2_poisson_2d_n1_trunc_bound hKdec hC0 hC_tr hF_bd hdecK hdg1 hs1_1 hs1'_1 hLG
    hc1 hc1' hN hT hNcap hLG1 hLG2 r_ratio x_dg y_dg B_s1 B_s1'
  set A_2d : ℂ := ∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * g * s₁)),
    ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * g * s₁') ∧
        (n₁' : ZMod (d * g)) = (r_ratio : ZMod (d * g)) * (n₁ : ZMod (d * g))),
      ((dispPhi ((n₁ : ℝ) / N) : ℝ) : ℂ) * ((dispPhi ((n₁' : ℝ) / N) : ℝ) : ℂ) *
        ZMod.stdAddChar (x_dg * (n₁ : ZMod (d * g)) + y_dg * (n₁ : ZMod (d * g))⁻¹) *
        ZMod.stdAddChar (B_s1 * (n₁ : ZMod s₁)⁻¹) *
        ZMod.stdAddChar (B_s1' * (n₁' : ZMod s₁')⁻¹)
  set T_2d : ℂ := (((N / (((d * g) * s₁ : ℕ) : ℝ) : ℝ) : ℂ)) * (((N / (((d * g) * s₁' : ℕ) : ℝ) : ℝ) : ℂ)) *
    ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
      ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
        𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / (((d * g) * s₁ : ℕ) : ℝ)) *
          𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / (((d * g) * s₁' : ℕ) : ℝ)) *
          kloostermanSum (d * g)
            (x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hc1.symm)⁻¹ : ZMod (d * g)) +
              (r_ratio : ZMod (d * g)) * (k₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hc1'.symm)⁻¹ : ZMod (d * g)))
            y_dg *
          kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hc1)⁻¹ : ZMod s₁)) B_s1 *
          kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hc1')⁻¹ : ZMod s₁')) B_s1'
  let K3 : ℤ → ℤ → ℝ := fun k₁ k₂ =>
    ‖kloostermanSum (d * g)
      (x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hc1.symm)⁻¹ : ZMod (d * g)) +
        r_val * (k₂ : ZMod (d * g)) *
          (↑(ZMod.unitOfCoprime s₁' hc1'.symm)⁻¹ : ZMod (d * g))) y_dg‖ *
    ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hc1)⁻¹ : ZMod s₁)) B_s1‖ *
    ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hc1')⁻¹ : ZMod s₁')) B_s1'‖
  have hA_le : ‖A_2d‖ ≤ ‖T_2d‖ + ‖A_2d - T_2d‖ := by
    have := norm_add_le T_2d (A_2d - T_2d); simpa using this
  have hT2d_le : ‖T_2d‖ ≤ C0 ^ 2 * (N ^ 2 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ))) *
      ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), K3 k₁ k₂ := by
    dsimp only [T_2d]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ N / (((d * g) * s₁ : ℕ) : ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ N / (((d * g) * s₁' : ℕ) : ℝ))]
    have hpref : (N / (((d * g) * s₁ : ℕ) : ℝ)) * (N / (((d * g) * s₁' : ℕ) : ℝ)) =
        N ^ 2 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ)) := by push_cast; ring
    rw [hpref]
    have hsum_le : ‖∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
          𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / (((d * g) * s₁ : ℕ) : ℝ)) *
            𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / (((d * g) * s₁' : ℕ) : ℝ)) *
            kloostermanSum (d * g)
              (x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hc1.symm)⁻¹ : ZMod (d * g)) +
                (r_ratio : ZMod (d * g)) * (k₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hc1'.symm)⁻¹ : ZMod (d * g)))
              y_dg *
            kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hc1)⁻¹ : ZMod s₁)) B_s1 *
            kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hc1')⁻¹ : ZMod s₁')) B_s1'‖ ≤
        ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), C0 ^ 2 * K3 k₁ k₂ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ _ => ?_))
      simp only [norm_mul, hr_ratio]
      have h12 : ‖𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / (((d * g) * s₁ : ℕ) : ℝ))‖ *
          ‖𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / (((d * g) * s₁' : ℕ) : ℝ))‖ ≤ C0 ^ 2 := by
        have := mul_le_mul (hF_bd ((k₁ : ℝ) * N / (((d * g) * s₁ : ℕ) : ℝ)))
          (hF_bd ((k₂ : ℝ) * N / (((d * g) * s₁' : ℕ) : ℝ))) (norm_nonneg _) hC0.le
        linarith only [this]
      calc _ = (‖𝓕 (dispPhiS : ℝ → ℂ) ((k₁ : ℝ) * N / (((d * g) * s₁ : ℕ) : ℝ))‖ *
            ‖𝓕 (dispPhiS : ℝ → ℂ) ((k₂ : ℝ) * N / (((d * g) * s₁' : ℕ) : ℝ))‖) * K3 k₁ k₂ := by dsimp only [K3]; ring
        _ ≤ C0 ^ 2 * K3 k₁ k₂ := mul_le_mul_of_nonneg_right h12 (by dsimp only [K3]; positivity)
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    simp_rw [← Finset.mul_sum]; ring
  have hK2_triv : ‖K2‖ ≤ (s₂ : ℝ) := by
    dsimp only [K2]; unfold kloostermanSum
    calc _ ≤ ∑ _x : (ZMod s₂)ˣ, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_stdAddChar _).le)
      _ = (Nat.totient s₂ : ℝ) := by simp [ZMod.card_units_eq_totient]
      _ ≤ (s₂ : ℝ) := by exact_mod_cast Nat.totient_le s₂
  have hK2'_triv : ‖K2'‖ ≤ (s₂' : ℝ) := by
    dsimp only [K2']; unfold kloostermanSum
    calc _ ≤ ∑ _x : (ZMod s₂')ˣ, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_stdAddChar _).le)
      _ = (Nat.totient s₂' : ℝ) := by simp [ZMod.card_units_eq_totient]
      _ ≤ (s₂' : ℝ) := by exact_mod_cast Nat.totient_le s₂'
  have htail_part : (1 / ((s₂ : ℝ) * (s₂' : ℝ))) * (C0 ^ 6 * (‖K2‖ * ‖K2'‖) * ‖A_2d - T_2d‖) ≤ T_tail := by
    have hKK : ‖K2‖ * ‖K2'‖ ≤ (s₂ : ℝ) * (s₂' : ℝ) := mul_le_mul hK2_triv hK2'_triv (norm_nonneg _) (by positivity)
    have hcancel : (1 / ((s₂ : ℝ) * (s₂' : ℝ))) * (‖K2‖ * ‖K2'‖) ≤ 1 := by
      calc _ ≤ (1 / ((s₂ : ℝ) * (s₂' : ℝ))) * ((s₂ : ℝ) * (s₂' : ℝ)) := mul_le_mul_of_nonneg_left hKK (by positivity)
        _ = 1 := by field_simp [hs2_posR.ne', hs2'_posR.ne']
    have hbr : N / ((d * g : ℕ) : ℝ) + (L_G : ℝ) * N / ((d * g : ℕ) : ℝ) + 1 ≤
        N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1 := by
      exact add_le_add (add_le_add (div_le_div_of_nonneg_left hNpos.le (by positivity) hdg_ge)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hdg_ge)) le_rfl
    have hs1_sum : (s₁ : ℝ) + (s₁' : ℝ) ≤ 4 * (R : ℝ) / (G : ℝ) := by
      calc (s₁ : ℝ) + (s₁' : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) + 2 * (R : ℝ) / (G : ℝ) := add_le_add hs1_le hs1'_le
        _ = 4 * (R : ℝ) / (G : ℝ) := by ring
    have h2d_le : ‖A_2d - T_2d‖ ≤ 256 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) *
        (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
      calc ‖A_2d - T_2d‖ ≤ 16 * (C0 + 1) * C_tr * ((d * g : ℕ) : ℝ) *
            (N / ((d * g : ℕ) : ℝ) + (L_G : ℝ) * N / ((d * g : ℕ) : ℝ) + 1) *
            ((s₁ : ℝ) + (s₁' : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := h2d
        _ ≤ 16 * (C0 + 1) * C_tr * (4 * (D : ℝ) * (G : ℝ)) *
            (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) *
            (4 * (R : ℝ) / (G : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul ?_ hs1_sum (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hdg_le (by positivity)) hbr (by positivity) (by positivity)
        _ = 256 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) *
            (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
            field_simp [hGpos.ne']; ring
    calc (1 / ((s₂ : ℝ) * (s₂' : ℝ))) * (C0 ^ 6 * (‖K2‖ * ‖K2'‖) * ‖A_2d - T_2d‖)
        = ((1 / ((s₂ : ℝ) * (s₂' : ℝ))) * (‖K2‖ * ‖K2'‖)) * (C0 ^ 6 * ‖A_2d - T_2d‖) := by ring
      _ ≤ 1 * (C0 ^ 6 * (256 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) *
          (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1))) :=
          mul_le_mul hcancel (mul_le_mul_of_nonneg_left h2d_le (by positivity)) (by positivity) zero_le_one
      _ = T_tail := by dsimp only [T_tail]; ring
  have hmain_part : (1 / ((s₂ : ℝ) * (s₂' : ℝ))) * (C0 ^ 6 * (‖K2‖ * ‖K2'‖) * ‖T_2d‖) ≤
      C0 ^ 8 * N ^ 2 * (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * (s₂ : ℝ) * (s₂' : ℝ))) *
        ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
          ‖K2‖ * ‖K2'‖ * K3 k₁ k₂ := by
    calc (1 / ((s₂ : ℝ) * (s₂' : ℝ))) * (C0 ^ 6 * (‖K2‖ * ‖K2'‖) * ‖T_2d‖)
        ≤ (1 / ((s₂ : ℝ) * (s₂' : ℝ))) * (C0 ^ 6 * (‖K2‖ * ‖K2'‖) *
            (C0 ^ 2 * (N ^ 2 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ))) *
              ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), K3 k₁ k₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT2d_le (by positivity)) (by positivity)
      _ = C0 ^ 8 * N ^ 2 * (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * (s₂ : ℝ) * (s₂' : ℝ))) *
            ((‖K2‖ * ‖K2'‖) * ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), K3 k₁ k₂) := by ring
      _ = _ := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]
  have hnorm_step : (1 / ((s₂ : ℝ) * (s₂' : ℝ))) * ‖(F6 * K2 * starRingEnd ℂ K2') * A_2d‖ ≤
      (1 / ((s₂ : ℝ) * (s₂' : ℝ))) * (C0 ^ 6 * (‖K2‖ * ‖K2'‖) * ‖T_2d‖) +
      (1 / ((s₂ : ℝ) * (s₂' : ℝ))) * (C0 ^ 6 * (‖K2‖ * ‖K2'‖) * ‖A_2d - T_2d‖) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
    have h1 : ‖F6‖ * ‖K2‖ * ‖K2'‖ * ‖A_2d‖ ≤ C0 ^ 6 * (‖K2‖ * ‖K2'‖) * (‖T_2d‖ + ‖A_2d - T_2d‖) := by
      calc ‖F6‖ * ‖K2‖ * ‖K2'‖ * ‖A_2d‖ = (‖F6‖ * (‖K2‖ * ‖K2'‖)) * ‖A_2d‖ := by ring
        _ ≤ (C0 ^ 6 * (‖K2‖ * ‖K2'‖)) * (‖T_2d‖ + ‖A_2d - T_2d‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hF6 (by positivity)) hA_le (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / ((s₂ : ℝ) * (s₂' : ℝ)))
    linarith only [h2]
  have hmain_eq : (∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
        ‖K2‖ * ‖K2'‖ * K3 k₁ k₂) =
      ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ), ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
        ‖K2‖ * ‖K2'‖ *
          ‖kloostermanSum (d * g)
            (x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hc1.symm)⁻¹ : ZMod (d * g)) +
              r_val * (k₂ : ZMod (d * g)) *
                (↑(ZMod.unitOfCoprime s₁' hc1'.symm)⁻¹ : ZMod (d * g))) y_dg‖ *
          ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hc1)⁻¹ : ZMod s₁)) B_s1‖ *
          ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hc1')⁻¹ : ZMod s₁')) B_s1'‖ :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp only [K3]; ring
  rw [hmain_eq] at hmain_part
  linarith only [hnorm_step, hmain_part, htail_part]

private lemma sum2_norm_le_main_add_tail {ι : Type*} (S : Finset ι) {f : ι → ι → ℂ} {g : ι → ι → ℝ}
    {c C_main T_tail : ℝ} (hc : 0 ≤ c)
    (hpt : ∀ i ∈ S, ∀ j ∈ S, c * ‖f i j‖ ≤ C_main * g i j + T_tail) :
    c * ‖∑ i ∈ S, ∑ j ∈ S, f i j‖ ≤
      C_main * (∑ i ∈ S, ∑ j ∈ S, g i j) + (S.card : ℝ) * ((S.card : ℝ) * T_tail) := by
  calc c * ‖∑ i ∈ S, ∑ j ∈ S, f i j‖
      ≤ c * (∑ i ∈ S, ∑ j ∈ S, ‖f i j‖) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)) hc
    _ = ∑ i ∈ S, ∑ j ∈ S, (c * ‖f i j‖) := by rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (C_main * g i j + T_tail) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
    _ = C_main * (∑ i ∈ S, ∑ j ∈ S, g i j) + (S.card : ℝ) * ((S.card : ℝ) * T_tail) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

/-- Pointwise 2D Poisson bound on `s3Term2D`: bounds `(1 / (s₂ * s₂')) * ‖s3Term2D‖` by
`C0 ^ 8 * N ^ 2 / ((dg)^2 s₁ s₁' s₂ s₂') * s3Term5K` plus the explicit 2D Poisson tail. -/
lemma norm_s3Term2D_le {K_dec : ℕ} (hKdec : 2 ≤ K_dec)
    {C0 C_tr : ℝ} (hC0 : 0 < C0) (hC_tr : 0 < C_tr)
    (hF_bd : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C0)
    (hdecK : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C_tr / (1 + |ξ|) ^ K_dec)
    {D R G L_G N_cap d g r₁ r₁' r₂ r₂' : ℕ} {M N T_trunc : ℝ}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hG : 1 ≤ G) (hLG : 1 ≤ L_G)
    (hN : 1 ≤ N) (hT : 1 ≤ T_trunc) (hNcap : ⌈3 * N⌉₊ ≤ N_cap)
    (hdg_ge : (D : ℝ) * (G : ℝ) ≤ ((d * g : ℕ) : ℝ))
    (hdg_le : ((d * g : ℕ) : ℝ) ≤ 4 * (D : ℝ) * (G : ℝ))
    (hs1_le : ((r₁ / g : ℕ) : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ))
    (hs1'_le : ((r₁' / g : ℕ) : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ))
    (hLG1 : (((d * g) * (r₁ / g) : ℕ) : ℝ) / N * T_trunc ≤ (L_G : ℝ))
    (hLG2 : (((d * g) * (r₁' / g) : ℕ) : ℝ) / N * T_trunc ≤ (L_G : ℝ))
    [NeZero (d * g)] (a : ℕ → ℕ → ℤ) (h h' h₂ h₂' : ℤ)
    (r_ratio : (ZMod (d * g))ˣ)
    (hr_ratio : (r_ratio : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) :
    (1 / (((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ))) *
      ‖s3Term2D a M N L_G N_cap d g r₁ r₁' r₂ r₂' h h' h₂ h₂' r_ratio‖ ≤
    C0 ^ 8 * N ^ 2 * (1 / (((d * g : ℕ) : ℝ) ^ 2 * ((r₁ / g : ℕ) : ℝ) * ((r₁' / g : ℕ) : ℝ) *
        ((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ))) *
      s3Term5K a L_G d g r₁ r₁' r₂ r₂' h h' h₂ h₂' +
    1024 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) * (L_G : ℝ) ^ 2 *
      (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hNpos : (0 : ℝ) < N := by linarith
  unfold s3Term2D s3Term5K
  dsimp only
  split_ifs with hcop
  · have hLcard : (((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0)).card : ℝ) ≤ 2 * (L_G : ℝ) := by
      have hsub : (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0) ⊆ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).erase 0 :=
        fun k hk => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hk).1⟩
      have hc : ((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0)).card ≤ 2 * L_G := by
        calc _ ≤ ((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).erase 0).card := Finset.card_le_card hsub
          _ = (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).card - 1 :=
              Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          _ = 2 * L_G := by rw [Int.card_Icc]; omega
      exact_mod_cast hc
    set T_tail : ℝ := 256 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) *
      (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1)
    refine (sum2_norm_le_main_add_tail ((Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0))
      (T_tail := T_tail) (by positivity) fun ℓ _ ℓ₂ _ => ?_).trans (add_le_add le_rfl ?_)
    · let : NeZero (r₁ / g) := ⟨by omega⟩
      let : NeZero (r₁' / g) := ⟨by omega⟩
      let : NeZero (r₂ / g) := ⟨by omega⟩
      let : NeZero (r₂' / g) := ⟨by omega⟩
      refine norm_s3Term2D_per_ell hKdec hC0 hC_tr hF_bd hdecK hD hG hLG hN hT hNcap hdg_ge hdg_le
        hs1_le hs1'_le hLG1 hLG2 hcop.1 hcop.2.1 hcop.2.2.1 hcop.2.2.2.1 hcop.2.2.2.2.1
        hcop.2.2.2.2.2.1 hcop.2.2.2.2.2.2.1 hcop.2.2.2.2.2.2.2.1 hcop.2.2.2.2.2.2.2.2.1
        r_ratio hr_ratio ?_
      exact norm_prod6_le_pow6 hC0.le (hF_bd _) (by rw [Complex.norm_conj]; exact hF_bd _)
        (by rw [Complex.norm_conj]; exact hF_bd _) (hF_bd _) (hF_bd _) (by rw [Complex.norm_conj]; exact hF_bd _)
    · have h1 := mul_le_mul hLcard hLcard (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ T_tail)
      dsimp only [T_tail] at h2 ⊢; linarith only [h2]
  · simp only [norm_zero, mul_zero, zero_add]; positivity


end
end MaynardPascadi.Part1Type2S3
