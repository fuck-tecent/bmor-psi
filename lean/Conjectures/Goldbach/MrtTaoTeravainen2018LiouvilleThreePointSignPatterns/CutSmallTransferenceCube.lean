import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceGowers

/-!
# Locally Quadratic 3-Cube Transference and Smooth/Sharp U3 Inverse Adapters

Pure Mathlib module (zero `Main`, zero `P792`):
- `locQuad_cube_approx_lip`: generalized pointwise L-infinity 3-cube identity for arbitrary
  regular smooth Bohr cutoffs `bohrCutoff S ρ_c κ` (covering both `exists_bohrCutoff_for_locQuad`
  and sharp-Bohr smoothing),
- `cubeReindexEquiv`: exact 4-variable bijection converting the 3-cube average into a 3-variable
  cut correlation averaged over the apex `s : ZMod P`,
- `locQuad_corr_le_of_cutSmall3` and `locQuad_corr_le_of_u3`,
- `U3InverseBohrProp`, `U3InverseBohrSharpProp`, and `u3InverseBohrProp_of_sharp`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

/-! ## Section 1: Generalized Pointwise L-Infinity 3-Cube Identity -/

/-- Pointwise L-infinity 3-cube approximation for any Bohr-supported Lipschitz cutoff `ψ₀`
and any locally quadratic phase `φ` with `IsLocQuad S ρ φ`, where `ρ' <= 2 * ρ`. -/
theorem locQuad_cube_approx_lip {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ ρ' ε₀ L : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hρ'_le : ρ' ≤ 2 * ρ)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 200) (hL : 0 ≤ L)
    (ψ₀ ψ₁ : ZMod P → ℝ) (φ : ZMod P → ℝ)
    (hψ₀_supp : ∀ x, x ∉ BohrSet S ρ' → ψ₀ x = 0)
    (hψ₀_lip : ∀ x h, h ∈ BohrSet S (3 * ε₀ * ρ') → |ψ₀ (x + h) - ψ₀ x| ≤ L)
    (hψ₁_one : ∀ x, x ∈ BohrSet S (2 * ρ') → ψ₁ x = 1)
    (hφ : IsLocQuad S ρ φ) (x : ZMod P) :
    ‖(ψ₀ x : ℂ) * eR (φ x) -
      ((BohrSet S (ε₀ * ρ')).card : ℂ)⁻¹ ^ 3 *
        ∑ h₁ ∈ BohrSet S (ε₀ * ρ'), ∑ h₂ ∈ BohrSet S (ε₀ * ρ'), ∑ h₃ ∈ BohrSet S (ε₀ * ρ'),
          (ψ₀ (x + h₁ + h₂ + h₃) : ℂ) *
          ((ψ₁ (x + h₁) * ψ₁ (x + h₂) * ψ₁ (x + h₃) *
            ψ₁ (x + h₁ + h₂) * ψ₁ (x + h₁ + h₃) * ψ₁ (x + h₂ + h₃) : ℝ) : ℂ) *
          eR (φ (x + h₁) + φ (x + h₂) + φ (x + h₃)
              - φ (x + h₁ + h₂) - φ (x + h₁ + h₃) - φ (x + h₂ + h₃)
              + φ (x + h₁ + h₂ + h₃))‖ ≤ L := by
  set H := BohrSet S (ε₀ * ρ')
  let T : ZMod P → ZMod P → ZMod P → ℂ := fun h₁ h₂ h₃ =>
    (ψ₀ (x + h₁ + h₂ + h₃) : ℂ) * ((ψ₁ (x + h₁) * ψ₁ (x + h₂) * ψ₁ (x + h₃) *
      ψ₁ (x + h₁ + h₂) * ψ₁ (x + h₁ + h₃) * ψ₁ (x + h₂ + h₃) : ℝ) : ℂ) *
      eR (φ (x + h₁) + φ (x + h₂) + φ (x + h₃) - φ (x + h₁ + h₂) - φ (x + h₁ + h₃) -
        φ (x + h₂ + h₃) + φ (x + h₁ + h₂ + h₃))
  let S3 (F : ZMod P → ZMod P → ZMod P → ℂ) : ℂ := ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ h₃ ∈ H, F h₁ h₂ h₃
  change ‖(ψ₀ x : ℂ) * eR (φ x) - ((H.card : ℂ)⁻¹ ^ 3) * S3 T‖ ≤ L
  have hHpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S (mul_pos hε₀ hρ').le)
  have hHne : (H.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (bohrSet_card_pos S (mul_pos hε₀ hρ').le).ne'
  have h3mem : ∀ {h₁ h₂ h₃}, h₁ ∈ H → h₂ ∈ H → h₃ ∈ H → h₁ + h₂ + h₃ ∈ BohrSet S (3 * ε₀ * ρ') :=
    fun a b c => by
      have ha := add_mem_bohrSet (add_mem_bohrSet a b) c
      rwa [show ε₀ * ρ' + ε₀ * ρ' + ε₀ * ρ' = 3 * ε₀ * ρ' by ring] at ha
  by_cases hx : x ∈ BohrSet S (ρ' * (1 + 4 * ε₀))
  · let D : ZMod P → ZMod P → ZMod P → ℂ :=
      fun h₁ h₂ h₃ => (((ψ₀ x - ψ₀ (x + h₁ + h₂ + h₃) : ℝ) : ℂ) * eR (φ x))
    have hterm : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ h₃ ∈ H, T h₁ h₂ h₃ = (ψ₀ (x + h₁ + h₂ + h₃) : ℂ) * eR (φ x) := by
      intro h₁ hh₁ h₂ hh₂ h₃ hh₃
      have h0 : (0 : ZMod P) ∈ H := zero_mem_bohrSet S (mul_pos hε₀ hρ').le
      have hw : ∀ (b : Bool) {v}, v ∈ H → (if b then v else 0) ∈ H :=
        fun b _ hv => by cases b; exact h0; exact hv
      have hvert : ∀ ω₁ ω₂ ω₃ : Bool,
          x + (if ω₁ then h₁ else 0) + (if ω₂ then h₂ else 0) + (if ω₃ then h₃ else 0) ∈
            BohrSet S (2 * ρ') := fun ω₁ ω₂ ω₃ => by
        have ha := bohrSet_mono S (ρ₂ := 2 * ρ') (by nlinarith)
          (add_mem_bohrSet hx (h3mem (hw ω₁ hh₁) (hw ω₂ hh₂) (hw ω₃ hh₃)))
        rwa [← add_assoc, ← add_assoc] at ha
      have hcube := hφ x h₁ h₂ h₃ (fun ω₁ ω₂ ω₃ =>
        bohrSet_mono S (by linarith) (hvert ω₁ ω₂ ω₃))
      have heR_eq : eR (φ (x + h₁) + φ (x + h₂) + φ (x + h₃) - φ (x + h₁ + h₂) - φ (x + h₁ + h₃)
          - φ (x + h₂ + h₃) + φ (x + h₁ + h₂ + h₃)) = eR (φ x) := by
        rw [show φ (x + h₁) + φ (x + h₂) + φ (x + h₃) - φ (x + h₁ + h₂) - φ (x + h₁ + h₃) -
            φ (x + h₂ + h₃) + φ (x + h₁ + h₂ + h₃) = φ x + cubeDiff3 φ x h₁ h₂ h₃ by
          unfold cubeDiff3; ring, eR_add, hcube, mul_one]
      dsimp only [T]
      rw [hψ₁_one _ (by simpa using hvert true false false),
        hψ₁_one _ (by simpa using hvert false true false),
        hψ₁_one _ (by simpa using hvert false false true),
        hψ₁_one _ (by simpa using hvert true true false),
        hψ₁_one _ (by simpa using hvert true false true),
        hψ₁_one _ (by simpa using hvert false true true), heR_eq]
      simp only [mul_one, Complex.ofReal_one]
    have hsum_eq : (ψ₀ x : ℂ) * eR (φ x) - ((H.card : ℂ)⁻¹ ^ 3) * S3 T = ((H.card : ℂ)⁻¹ ^ 3) * S3 D := by
      have hconst : (ψ₀ x : ℂ) * eR (φ x) =
          ((H.card : ℂ)⁻¹ ^ 3) * S3 (fun _ _ _ => (ψ₀ x : ℂ) * eR (φ x)) := by
        dsimp only [S3]; simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hHne]
      conv_lhs => rw [hconst]
      rw [← mul_sub]; refine congrArg (((H.card : ℂ)⁻¹ ^ 3) * ·) ?_; dsimp only [S3]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun h₃ hh₃ => ?_
      rw [hterm h₁ hh₁ h₂ hh₂ h₃ hh₃]; dsimp only [D]; rw [Complex.ofReal_sub, sub_mul]
    rw [hsum_eq, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    have hnorm : ‖S3 D‖ ≤ (H.card : ℝ) ^ 3 * L := by
      calc ‖S3 D‖ ≤ ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ h₃ ∈ H, ‖D h₁ h₂ h₃‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
        _ ≤ ∑ _h₁ ∈ H, ∑ _h₂ ∈ H, ∑ _h₃ ∈ H, L := Finset.sum_le_sum fun h₁ hh₁ =>
            Finset.sum_le_sum fun h₂ hh₂ => Finset.sum_le_sum fun h₃ hh₃ => by
              dsimp only [D]
              rw [norm_mul, norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
                show x + h₁ + h₂ + h₃ = x + (h₁ + h₂ + h₃) by ring]
              exact hψ₀_lip x (h₁ + h₂ + h₃) (h3mem hh₁ hh₂ hh₃)
        _ = (H.card : ℝ) ^ 3 * L := by simp_rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc (H.card : ℝ)⁻¹ ^ 3 * ‖S3 D‖ ≤ (H.card : ℝ)⁻¹ ^ 3 * ((H.card : ℝ) ^ 3 * L) :=
          mul_le_mul_of_nonneg_left hnorm (pow_nonneg (inv_nonneg.mpr hHpos.le) 3)
      _ = L := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hHpos.ne', one_pow, one_mul]
  · have hψ₀x : ψ₀ x = 0 := hψ₀_supp x fun hxρ => hx (bohrSet_mono S (by nlinarith) hxρ)
    have hsum0 : S3 T = 0 := Finset.sum_eq_zero fun h₁ hh₁ => Finset.sum_eq_zero fun h₂ hh₂ =>
      Finset.sum_eq_zero fun h₃ hh₃ => by
        have hnot : x + h₁ + h₂ + h₃ ∉ BohrSet S ρ' := fun hmem => by
          have hx3 := sub_mem_bohrSet hmem (h3mem hh₁ hh₂ hh₃)
          rw [show x + h₁ + h₂ + h₃ - (h₁ + h₂ + h₃) = x by ring] at hx3
          exact hx (bohrSet_mono S (by nlinarith) hx3)
        dsimp only [T]; rw [hψ₀_supp _ hnot]; simp only [Complex.ofReal_zero, zero_mul]
    rw [hψ₀x, hsum0]; simpa using hL

/-! ## Section 2: Cube Reindexing and Correlation Bounds via CutSmall3 and U3 -/

/-- Exact bijection `(ZMod P × ZMod P) × (ZMod P × ZMod P) ≃ ZMod P × (Fin 3 → ZMod P)` mapping
`((x, h₁), (h₂, h₃))` to `(x + h₁ + h₂ + h₃, ![x + h₂ + h₃ + t, -h₂, -h₃])`. -/
def cubeReindexEquiv {P : ℕ} (t : ZMod P) :
    (ZMod P × ZMod P) × (ZMod P × ZMod P) ≃ ZMod P × (Fin 3 → ZMod P) where
  toFun q := (q.1.1 + q.1.2 + q.2.1 + q.2.2, ![q.1.1 + q.2.1 + q.2.2 + t, -q.2.1, -q.2.2])
  invFun p := ((p.2 0 + p.2 1 + p.2 2 - t, p.1 + t - p.2 0), (-p.2 1, -p.2 2))
  left_inv q := by
    rcases q with ⟨⟨x, h1⟩, ⟨h2, h3⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · simp; ring
    · simp
    · simp
    · simp
  right_inv p := by
    rcases p with ⟨s, y⟩
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp; ring
    · fin_cases i
      · simp; ring
      · simp
      · simp

/-- Unified 3-cube correlation bound for a Bohr-localized locally quadratic phase:
controlled by `L * avg |F|` plus `((P / |H_B|)^3) * B` whenever every complex 3-variable
cut correlation of `F` is bounded by `B`. -/
theorem locQuad_corr_le_of_complex_cut_bound {P : ℕ} [NeZero P] (F : ZMod P → ℝ)
    (S : Finset (ZMod P)) {ρ ρ_c κ ε₀ B : ℝ}
    (hρ : 0 < ρ) (hρc : 0 < ρ_c) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hρ'_le : ρ_c * (1 + κ) ≤ 2 * ρ) (hreg : IsRegularBohr S (ρ_c * κ))
    (hε₀ : 0 < ε₀) (hε₀_s : ε₀ ≤ κ / (600 * ((S.card : ℝ) + 1)))
    (φ : ZMod P → ℝ) (hφ : IsLocQuad S ρ φ) (t : ZMod P)
    (hB : ∀ v : Fin 3 → (Fin 3 → ZMod P) → ℂ,
      (∀ i y, ‖v i y‖ ≤ 1) → (∀ i, IndepOf3 i (v i)) →
      ‖(P : ℂ)⁻¹ ^ 3 * ∑ y : Fin 3 → ZMod P, (F (∑ i : Fin 3, y i) : ℂ) * ∏ i : Fin 3, v i y‖ ≤ B) :
    let ρ' := ρ_c * (1 + κ)
    let L := 600 * ((S.card : ℝ) + 1) * (ε₀ / κ)
    ‖(P : ℂ)⁻¹ * ∑ x : ZMod P, (F (x + t) : ℂ) * (bohrCutoff S ρ_c κ x : ℂ) * eR (φ x)‖ ≤
      L * ((∑ x : ZMod P, |F x|) / (P : ℝ)) +
      ((P : ℝ) / ((BohrSet S (ε₀ * ρ')).card : ℝ)) ^ 3 * B := by
  dsimp only
  set ρ' : ℝ := ρ_c * (1 + κ)
  set L : ℝ := 600 * ((S.card : ℝ) + 1) * (ε₀ / κ)
  set H : Finset (ZMod P) := BohrSet S (ε₀ * ρ')
  let ψ₀ : ZMod P → ℝ := bohrCutoff S ρ_c κ
  let ψ₁ : ZMod P → ℝ := bohrCutoff S (3 * ρ') (1 / 3)
  have hρ' : 0 < ρ' := mul_pos hρc (by linarith)
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hHpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S (mul_pos hε₀ hρ').le)
  have hHne : (H.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (bohrSet_card_pos S (mul_pos hε₀ hρ').le).ne'
  have hS1 : (1 : ℝ) ≤ (S.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hε₀_200 : ε₀ ≤ 1 / 200 := by
    have h1 : κ / (600 * ((S.card : ℝ) + 1)) ≤ 1 / 600 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hψ₀_b : ∀ x, 0 ≤ ψ₀ x ∧ ψ₀ x ≤ 1 := fun x =>
    ⟨bohrCutoff_nonneg S ρ_c κ x, bohrCutoff_le_one S (mul_pos hρc hκ0).le x⟩
  have hψ₁_b : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1 := fun x =>
    ⟨bohrCutoff_nonneg S (3 * ρ') (1 / 3) x, bohrCutoff_le_one S (by positivity) x⟩
  have hψ₀_supp : ∀ x, x ∉ BohrSet S ρ' → ψ₀ x = 0 := fun x hx =>
    bohrCutoff_eq_zero_of_not_mem S hx
  have hψ₁_one : ∀ x, x ∈ BohrSet S (2 * ρ') → ψ₁ x = 1 := fun x hx =>
    bohrCutoff_eq_one_of_mem S (by positivity) (by rwa [show 3 * ρ' * (1 - 1 / 3) = 2 * ρ' by ring])
  have hψ₀_lip : ∀ x h, h ∈ BohrSet S (3 * ε₀ * ρ') → |ψ₀ (x + h) - ψ₀ x| ≤ L := by
    intro x h hh
    have hrew : 3 * ε₀ * ρ' = (3 * (1 + κ) * ε₀) * ρ_c := by dsimp only [ρ']; ring
    rw [hrew] at hh
    have hsmall1 : 100 * (S.card : ℝ) * (3 * (1 + κ) * ε₀ / κ) ≤ 1 := by
      have h1 : ε₀ * (600 * ((S.card : ℝ) + 1)) ≤ κ := (le_div_iff₀ (by positivity)).mp hε₀_s
      rw [mul_div_assoc', div_le_one hκ0]
      nlinarith [Nat.cast_nonneg (α := ℝ) S.card, hε₀]
    have hsmall2 : 3 * (1 + κ) * ε₀ / κ ≤ 1 / 2 := by
      have h1 : ε₀ * (600 * ((S.card : ℝ) + 1)) ≤ κ := (le_div_iff₀ (by positivity)).mp hε₀_s
      rw [div_le_iff₀ hκ0]; nlinarith [Nat.cast_nonneg (α := ℝ) S.card, hε₀]
    have hlip := bohrCutoff_lip_of_regular S hρc hκ0 (by positivity) hreg hsmall1 hsmall2 x hh
    refine hlip.trans ?_
    dsimp only [L]
    have hdiv : 0 ≤ ε₀ / κ := div_nonneg hε₀.le hκ0.le
    have hrew2 : 100 * (S.card : ℝ) * (3 * (1 + κ) * ε₀ / κ) =
        300 * (1 + κ) * (S.card : ℝ) * (ε₀ / κ) := by ring
    rw [hrew2]
    have hcoeff : 300 * (1 + κ) * (S.card : ℝ) ≤ 600 * ((S.card : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    exact mul_le_mul_of_nonneg_right hcoeff hdiv
  let Φ : ZMod P → ℂ := fun x =>
    ((H.card : ℂ)⁻¹ ^ 3) *
      ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ h₃ ∈ H,
        (ψ₀ (x + h₁ + h₂ + h₃) : ℂ) *
        ((ψ₁ (x + h₁) * ψ₁ (x + h₂) * ψ₁ (x + h₃) *
          ψ₁ (x + h₁ + h₂) * ψ₁ (x + h₁ + h₃) * ψ₁ (x + h₂ + h₃) : ℝ) : ℂ) *
        eR (φ (x + h₁) + φ (x + h₂) + φ (x + h₃)
            - φ (x + h₁ + h₂) - φ (x + h₁ + h₃) - φ (x + h₂ + h₃)
            + φ (x + h₁ + h₂ + h₃))
  have herr_pt : ∀ x : ZMod P, ‖(ψ₀ x : ℂ) * eR (φ x) - Φ x‖ ≤ L := fun x =>
    locQuad_cube_approx_lip S hρ hρ' hρ'_le hε₀ hε₀_200 (by dsimp only [L]; positivity)
      ψ₀ ψ₁ φ hψ₀_supp hψ₀_lip hψ₁_one hφ x
  -- Part 1: L-infinity approximation error
  have herr_sum :
      ‖(P : ℂ)⁻¹ * ∑ x : ZMod P, (F (x + t) : ℂ) * ((ψ₀ x : ℂ) * eR (φ x) - Φ x)‖ ≤
        L * ((∑ x : ZMod P, |F x|) / (P : ℝ)) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (P : ℝ)⁻¹ * ‖∑ x : ZMod P, (F (x + t) : ℂ) * ((ψ₀ x : ℂ) * eR (φ x) - Φ x)‖
        ≤ (P : ℝ)⁻¹ * ∑ x : ZMod P, ‖(F (x + t) : ℂ) * ((ψ₀ x : ℂ) * eR (φ x) - Φ x)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (P : ℝ)⁻¹ * ∑ x : ZMod P, |F (x + t)| * L := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (herr_pt x) (abs_nonneg _)
      _ = L * ((∑ x : ZMod P, |F x|) / (P : ℝ)) := by
          rw [← Finset.sum_mul, sum_add_right_zmod (fun x => |F x|) t]; ring
  -- Part 2: Cube average reindexed into `s`-averaged 3-variable cut correlation
  let v : ZMod P → Fin 3 → (Fin 3 → ZMod P) → ℂ := fun s i y =>
    match i with
    | ⟨0, _⟩ =>
        (ψ₀ s : ℂ) * (ψ₁ (s + y 1 + y 2) : ℂ) * (ψ₁ (s + y 1) : ℂ) *
          (if -y 1 ∈ H then (1 : ℂ) else 0) * eR (φ s + φ (s + y 1 + y 2) - φ (s + y 1))
    | ⟨1, _⟩ =>
        (ψ₁ (y 0 - t + y 2) : ℂ) * (ψ₁ (s + y 2) : ℂ) *
          (if -y 2 ∈ H then (1 : ℂ) else 0) * eR (φ (y 0 - t + y 2) - φ (s + y 2))
    | ⟨2, _⟩ =>
        (ψ₁ (y 0 - t + y 1) : ℂ) * (ψ₁ (y 0 - t) : ℂ) *
          (if s + t - y 0 ∈ H then (1 : ℂ) else 0) * eR (φ (y 0 - t + y 1) - φ (y 0 - t))
  have hv_b : ∀ s i y, ‖v s i y‖ ≤ 1 := fun s i y => by
    have hnorm_real : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖(r : ℂ)‖ ≤ 1 := fun r h0 h1 => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    have hnorm_ite : ∀ q : Prop, [Decidable q] → ‖if q then (1 : ℂ) else 0‖ ≤ 1 := fun q _ => by
      split_ifs <;> simp
    fin_cases i
    · dsimp only [v]
      simp only [norm_mul, norm_eR, mul_one]
      exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hnorm_real _ (hψ₀_b _).1 (hψ₀_b _).2)
        (norm_nonneg _) (hnorm_real _ (hψ₁_b _).1 (hψ₁_b _).2))
        (norm_nonneg _) (hnorm_real _ (hψ₁_b _).1 (hψ₁_b _).2))
        (norm_nonneg _) (hnorm_ite _)
    · dsimp only [v]
      simp only [norm_mul, norm_eR, mul_one]
      exact mul_le_one₀ (mul_le_one₀ (hnorm_real _ (hψ₁_b _).1 (hψ₁_b _).2)
        (norm_nonneg _) (hnorm_real _ (hψ₁_b _).1 (hψ₁_b _).2))
        (norm_nonneg _) (hnorm_ite _)
    · dsimp only [v]
      simp only [norm_mul, norm_eR, mul_one]
      exact mul_le_one₀ (mul_le_one₀ (hnorm_real _ (hψ₁_b _).1 (hψ₁_b _).2)
        (norm_nonneg _) (hnorm_real _ (hψ₁_b _).1 (hψ₁_b _).2))
        (norm_nonneg _) (hnorm_ite _)
  have hv_ind : ∀ s i, IndepOf3 i (v s i) := fun s i y z hyz => by
    fin_cases i
    · dsimp only [v]; rw [hyz 1 (by decide), hyz 2 (by decide)]
    · dsimp only [v]; rw [hyz 0 (by decide), hyz 2 (by decide)]
    · dsimp only [v]; rw [hyz 0 (by decide), hyz 1 (by decide)]
  have hcube_eq :
      (P : ℂ)⁻¹ * ∑ x : ZMod P, (F (x + t) : ℂ) * Φ x =
        ((P : ℂ) / (H.card : ℂ)) ^ 3 * ((P : ℂ)⁻¹ * ∑ s : ZMod P,
          (P : ℂ)⁻¹ ^ 3 * ∑ y : Fin 3 → ZMod P, (F (∑ i : Fin 3, y i) : ℂ) * ∏ i : Fin 3, v s i y) := by
    have h4sum :
        ∑ x : ZMod P, (F (x + t) : ℂ) * Φ x =
          ((H.card : ℂ)⁻¹ ^ 3) * ∑ s : ZMod P, ∑ y : Fin 3 → ZMod P,
            (F (∑ i : Fin 3, y i) : ℂ) * ∏ i : Fin 3, v s i y := by
      have hL :
          ∑ x : ZMod P, (F (x + t) : ℂ) * Φ x =
          ((H.card : ℂ)⁻¹ ^ 3) * ∑ q : (ZMod P × ZMod P) × (ZMod P × ZMod P),
            (F (q.1.1 + t) : ℂ) *
            (if q.1.2 ∈ H then (1 : ℂ) else 0) * (if q.2.1 ∈ H then (1 : ℂ) else 0) *
            (if q.2.2 ∈ H then (1 : ℂ) else 0) *
            (ψ₀ (q.1.1 + q.1.2 + q.2.1 + q.2.2) : ℂ) *
            ((ψ₁ (q.1.1 + q.1.2) * ψ₁ (q.1.1 + q.2.1) * ψ₁ (q.1.1 + q.2.2) *
              ψ₁ (q.1.1 + q.1.2 + q.2.1) * ψ₁ (q.1.1 + q.1.2 + q.2.2) *
              ψ₁ (q.1.1 + q.2.1 + q.2.2) : ℝ) : ℂ) *
            eR (φ (q.1.1 + q.1.2) + φ (q.1.1 + q.2.1) + φ (q.1.1 + q.2.2)
              - φ (q.1.1 + q.1.2 + q.2.1) - φ (q.1.1 + q.1.2 + q.2.2)
              - φ (q.1.1 + q.2.1 + q.2.2) + φ (q.1.1 + q.1.2 + q.2.1 + q.2.2)) := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [Φ]
        rw [← mul_assoc, mul_comm (F (x + t) : ℂ), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        have hf1 : ∀ G : ZMod P → ℂ, ∑ h₁ ∈ H, G h₁ =
            ∑ h₁ : ZMod P, (if h₁ ∈ H then (1 : ℂ) else 0) * G h₁ := fun G => by
          simp_rw [ite_mul, one_mul, zero_mul]
          rw [← Finset.sum_filter]; simp
        rw [hf1]; refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, hf1]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, hf1]
        refine Finset.sum_congr rfl fun h₃ _ => by ring
      rw [hL]; congr 1
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (cubeReindexEquiv t)]
      refine Finset.sum_congr rfl fun ⟨⟨x, h1⟩, ⟨h2, h3⟩⟩ _ => ?_
      dsimp only [cubeReindexEquiv, Equiv.coe_fn_mk]
      rw [Fin.sum_univ_three, Fin.prod_univ_three]
      dsimp only [v]
      have hy0 : (![x + h2 + h3 + t, -h2, -h3] : Fin 3 → ZMod P) 0 = x + h2 + h3 + t := rfl
      have hy1 : (![x + h2 + h3 + t, -h2, -h3] : Fin 3 → ZMod P) 1 = -h2 := rfl
      have hy2 : (![x + h2 + h3 + t, -h2, -h3] : Fin 3 → ZMod P) 2 = -h3 := rfl
      rw [hy0, hy1, hy2]
      rw [show (x + h2 + h3 + t) + -h2 + -h3 = x + t by ring,
        show (x + h1 + h2 + h3) + -h2 + -h3 = x + h1 by ring,
        show (x + h1 + h2 + h3) + -h2 = x + h1 + h3 by ring,
        show (x + h2 + h3 + t) - t + -h3 = x + h2 by ring,
        show (x + h1 + h2 + h3) + -h3 = x + h1 + h2 by ring,
        show (x + h2 + h3 + t) - t + -h2 = x + h3 by ring,
        show (x + h2 + h3 + t) - t = x + h2 + h3 by ring,
        show (x + h1 + h2 + h3) + t - (x + h2 + h3 + t) = h1 by ring,
        neg_neg, neg_neg]
      have heR :
          eR (φ (x + h1 + h2 + h3) + φ (x + h1) - φ (x + h1 + h3)) *
          eR (φ (x + h2) - φ (x + h1 + h2)) *
          eR (φ (x + h3) - φ (x + h2 + h3)) =
          eR (φ (x + h1) + φ (x + h2) + φ (x + h3) - φ (x + h1 + h2) - φ (x + h1 + h3) -
            φ (x + h2 + h3) + φ (x + h1 + h2 + h3)) := by
        rw [← eR_add, ← eR_add]; congr 1; ring
      push_cast
      linear_combination
        (F (x + t) : ℂ) * (if h1 ∈ H then (1 : ℂ) else 0) * (if h2 ∈ H then (1 : ℂ) else 0) *
        (if h3 ∈ H then (1 : ℂ) else 0) * (ψ₀ (x + h1 + h2 + h3) : ℂ) *
        (ψ₁ (x + h1) : ℂ) * (ψ₁ (x + h2) : ℂ) * (ψ₁ (x + h3) : ℂ) *
        (ψ₁ (x + h1 + h2) : ℂ) * (ψ₁ (x + h1 + h3) : ℂ) * (ψ₁ (x + h2 + h3) : ℂ) * (-heR)
    rw [h4sum, ← Finset.mul_sum]
    field_simp [hPne, hHne]
  have hmain_norm :
      ‖(P : ℂ)⁻¹ * ∑ x : ZMod P, (F (x + t) : ℂ) * Φ x‖ ≤
        ((P : ℝ) / (H.card : ℝ)) ^ 3 * B := by
    rw [hcube_eq, norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (P : ℝ)⁻¹ * ‖∑ s : ZMod P, _‖
        ≤ (P : ℝ)⁻¹ * ∑ s : ZMod P,
            ‖(P : ℂ)⁻¹ ^ 3 * ∑ y : Fin 3 → ZMod P, (F (∑ i : Fin 3, y i) : ℂ) * ∏ i : Fin 3, v s i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (P : ℝ)⁻¹ * ∑ _s : ZMod P, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hB (v s) (hv_b s) (hv_ind s))
            (by positivity)
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, inv_mul_cancel_left₀ hPpos.ne']
  have hsplit :
      (P : ℂ)⁻¹ * ∑ x : ZMod P, (F (x + t) : ℂ) * (ψ₀ x : ℂ) * eR (φ x) =
        ((P : ℂ)⁻¹ * ∑ x : ZMod P, (F (x + t) : ℂ) * ((ψ₀ x : ℂ) * eR (φ x) - Φ x)) +
        ((P : ℂ)⁻¹ * ∑ x : ZMod P, (F (x + t) : ℂ) * Φ x) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add herr_sum hmain_norm)

/-- Transfer bound: correlation of `F` with a regular Bohr-localized locally quadratic phase
controlled by `CutSmall3 P F ε_cut` and `avg |F|`. -/
theorem locQuad_corr_le_of_cutSmall3 {P : ℕ} [NeZero P] {F : ZMod P → ℝ} {ε_cut : ℝ}
    (hCut : CutSmall3 P F ε_cut) (S : Finset (ZMod P)) {ρ ρ_c κ ε₀ : ℝ}
    (hρ : 0 < ρ) (hρc : 0 < ρ_c) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hρ'_le : ρ_c * (1 + κ) ≤ 2 * ρ) (hreg : IsRegularBohr S (ρ_c * κ))
    (hε₀ : 0 < ε₀) (hε₀_s : ε₀ ≤ κ / (600 * ((S.card : ℝ) + 1)))
    (φ : ZMod P → ℝ) (hφ : IsLocQuad S ρ φ) (t : ZMod P) :
    ‖(P : ℂ)⁻¹ * ∑ x : ZMod P, (F (x + t) : ℂ) * (bohrCutoff S ρ_c κ x : ℂ) * eR (φ x)‖ ≤
      (600 * ((S.card : ℝ) + 1) * (ε₀ / κ)) * ((∑ x : ZMod P, |F x|) / (P : ℝ)) +
      ((P : ℝ) / ((BohrSet S (ε₀ * (ρ_c * (1 + κ)))).card : ℝ)) ^ 3 * (64 * ε_cut) :=
  locQuad_corr_le_of_complex_cut_bound F S hρ hρc hκ0 hκ1 hρ'_le hreg hε₀ hε₀_s φ hφ t
    (fun v hvb hvi => norm_cutCorr3_complex_le hCut v hvb hvi)

/-- U3 bound: correlation of `F` with a regular Bohr-localized locally quadratic phase
controlled by `(u3Pow8Real F)^(1/8)` and `avg |F|`. -/
theorem locQuad_corr_le_of_u3 {P : ℕ} [NeZero P] (F : ZMod P → ℝ)
    (S : Finset (ZMod P)) {ρ ρ_c κ ε₀ : ℝ}
    (hρ : 0 < ρ) (hρc : 0 < ρ_c) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hρ'_le : ρ_c * (1 + κ) ≤ 2 * ρ) (hreg : IsRegularBohr S (ρ_c * κ))
    (hε₀ : 0 < ε₀) (hε₀_s : ε₀ ≤ κ / (600 * ((S.card : ℝ) + 1)))
    (φ : ZMod P → ℝ) (hφ : IsLocQuad S ρ φ) (t : ZMod P) :
    ‖(P : ℂ)⁻¹ * ∑ x : ZMod P, (F (x + t) : ℂ) * (bohrCutoff S ρ_c κ x : ℂ) * eR (φ x)‖ ≤
      (600 * ((S.card : ℝ) + 1) * (ε₀ / κ)) * ((∑ x : ZMod P, |F x|) / (P : ℝ)) +
      ((P : ℝ) / ((BohrSet S (ε₀ * (ρ_c * (1 + κ)))).card : ℝ)) ^ 3 *
        (8 * (u3Pow8Real F) ^ (1 / 8 : ℝ)) :=
  locQuad_corr_le_of_complex_cut_bound F S hρ hρc hκ0 hκ1 hρ'_le hreg hε₀ hε₀_s φ hφ t
    (fun v hvb hvi => norm_cutCorr3_complex_le_u3 F v hvb hvi)

/-! ## Section 3: Smooth and Sharp U3 Inverse Interfaces -/

/-- Smooth Bohr-cutoff U3 inverse theorem hypothesis on `ZMod P` (matching `U3InverseBohr`
with regular `bohrCutoff S ρ_c κ` and `IsLocQuad S ρ φ`). -/
def U3InverseBohrProp : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (d : ℕ) (ρ_min κ_min c : ℝ) (P₀ : ℕ), 0 < ρ_min ∧ 0 < κ_min ∧ κ_min ≤ 1 ∧ 0 < c ∧
      ∀ (P : ℕ) [NeZero P], P.Prime → P₀ ≤ P →
        ∀ f : ZMod P → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ^ 8 ≤ u3Pow8C f →
          ∃ (S : Finset (ZMod P)) (ρ ρ_c κ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P),
            S.card ≤ d ∧ ρ_min ≤ ρ ∧ ρ ≤ 1 / 50 ∧
            ρ_min ≤ ρ_c ∧ κ_min ≤ κ ∧ κ ≤ 1 ∧ ρ_c * (1 + κ) ≤ 2 * ρ ∧
            IsRegularBohr S (ρ_c * κ) ∧ IsLocQuad S ρ φ ∧
            c ≤ ‖(P : ℂ)⁻¹ * ∑ x : ZMod P,
              f (x + t) * (bohrCutoff S ρ_c κ x : ℂ) * eR (φ x)‖

/-- Sharp Bohr-indicator U3 inverse theorem hypothesis on `ZMod P` (with `IsRegularBohr S ρ`
and `IsLocQuad S ρ φ`). -/
def U3InverseBohrSharpProp : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (d : ℕ) (ρ_min c : ℝ) (P₀ : ℕ), 0 < ρ_min ∧ 0 < c ∧
      ∀ (P : ℕ) [NeZero P], P.Prime → P₀ ≤ P →
        ∀ f : ZMod P → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ^ 8 ≤ u3Pow8C f →
          ∃ (S : Finset (ZMod P)) (ρ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P),
            S.card ≤ d ∧ ρ_min ≤ ρ ∧ ρ ≤ 1 / 50 ∧
            IsRegularBohr S ρ ∧ IsLocQuad S ρ φ ∧
            c ≤ ‖(P : ℂ)⁻¹ * ∑ x ∈ BohrSet S ρ, f (x + t) * eR (φ x)‖

/-- Automatic smoothing adapter: sharp regular Bohr U3 inverse implies smooth `bohrCutoff`
U3 inverse via `exists_regular_bohr`. -/
theorem u3InverseBohrProp_of_sharp (hSharp : U3InverseBohrSharpProp) : U3InverseBohrProp := by
  intro δ hδ
  obtain ⟨d, ρ_min, c, P₀, hρ_min, hc, hInv⟩ := hSharp δ hδ
  set κ₀ : ℝ := min (c / (400 * ((d : ℝ) + 1))) (1 / (400 * ((d : ℝ) + 1)))
  have hκ₀_pos : 0 < κ₀ := lt_min (by positivity) (by positivity)
  have hκ₀_le : κ₀ ≤ 1 / (400 * ((d : ℝ) + 1)) := min_le_right _ _
  have hκ₀_c : κ₀ ≤ c / (400 * ((d : ℝ) + 1)) := min_le_left _ _
  have hκ₀_1 : κ₀ ≤ 1 := hκ₀_le.trans (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity))
  refine ⟨d, ρ_min, κ₀ / 2, c / 2, P₀, hρ_min, by linarith, by linarith, by linarith, ?_⟩
  intro P _ hPp hP₀ f hf hu3
  obtain ⟨S, ρ, φ, t, hSd, hρ_lo, hρ_hi, hreg, hφ, hcorr⟩ := hInv P hPp hP₀ f hf hu3
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ_min hρ_lo
  obtain ⟨r1, hr1_mem, hr1_reg⟩ := exists_regular_bohr S (mul_pos hρ_pos hκ₀_pos)
  set κ : ℝ := r1 / ρ
  have hκ_lo : κ₀ / 2 ≤ κ := by
    dsimp only [κ]; rw [le_div_iff₀ hρ_pos]; linarith [hr1_mem.1]
  have hκ_hi : κ ≤ κ₀ := by
    dsimp only [κ]; rw [div_le_iff₀ hρ_pos]; linarith [hr1_mem.2]
  have hρκ : ρ * κ = r1 := mul_div_cancel₀ r1 hρ_pos.ne'
  refine ⟨S, ρ, ρ, κ, φ, t, hSd, hρ_lo, hρ_hi, hρ_lo, hκ_lo, hκ_hi.trans hκ₀_1,
    by nlinarith [hκ_hi.trans hκ₀_1], hρκ.symm ▸ hr1_reg, hφ, ?_⟩
  -- Bound the boundary shell between `1_{B(S, ρ)}` and `bohrCutoff S ρ κ` using `IsRegularBohr S ρ`
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by linarith) hκ_lo
  have hS_le : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hSd
  have h100 : 100 * (S.card : ℝ) * κ ≤ 1 := by
    have h1 : κ * (400 * ((d : ℝ) + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hκ_hi.trans hκ₀_le)
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hhalf : κ ≤ 1 / 2 := by
    have h1 : κ * (400 * ((d : ℝ) + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hκ_hi.trans hκ₀_le)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hreg_p := hreg.2 κ (by rwa [abs_of_pos hκ_pos]) (by rwa [abs_of_pos hκ_pos])
  have hreg_m := hreg.2 (-κ) (by rwa [abs_neg, abs_of_pos hκ_pos]) (by rwa [abs_neg, abs_of_pos hκ_pos])
  rw [abs_of_pos hκ_pos] at hreg_p
  rw [abs_neg, abs_of_pos hκ_pos, show ρ * (1 + -κ) = ρ * (1 - κ) by ring] at hreg_m
  have hshell : ((BohrSet S (ρ * (1 + κ))).card : ℝ) - ((BohrSet S (ρ * (1 - κ))).card : ℝ) ≤
      (c / 2) * (P : ℝ) := by
    have hB_le : ((BohrSet S ρ).card : ℝ) ≤ (P : ℝ) := by
      have : (BohrSet S ρ).card ≤ (Finset.univ : Finset (ZMod P)).card := Finset.card_le_univ _
      rw [Finset.card_univ, ZMod.card] at this; exact_mod_cast this
    have h200 : 200 * (S.card : ℝ) * κ ≤ c / 2 := by
      have h1 : κ * (400 * ((d : ℝ) + 1)) ≤ c := (le_div_iff₀ (by positivity)).mp (hκ_hi.trans hκ₀_c)
      nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    have hdiff : ((BohrSet S (ρ * (1 + κ))).card : ℝ) - ((BohrSet S (ρ * (1 - κ))).card : ℝ) ≤
        200 * (S.card : ℝ) * κ * ((BohrSet S ρ).card : ℝ) := by
      linarith [(abs_le.mp hreg_p).2, (abs_le.mp hreg_m).1]
    exact hdiff.trans (mul_le_mul h200 hB_le (Nat.cast_nonneg _) (by linarith))
  have hdiff_norm :
      ‖(P : ℂ)⁻¹ * (∑ x ∈ BohrSet S ρ, f (x + t) * eR (φ x)) -
       (P : ℂ)⁻¹ * (∑ x : ZMod P, f (x + t) * (bohrCutoff S ρ κ x : ℂ) * eR (φ x))‖ ≤ c / 2 := by
    have hrew :
        (P : ℂ)⁻¹ * (∑ x ∈ BohrSet S ρ, f (x + t) * eR (φ x)) -
        (P : ℂ)⁻¹ * (∑ x : ZMod P, f (x + t) * (bohrCutoff S ρ κ x : ℂ) * eR (φ x)) =
        (P : ℂ)⁻¹ * ∑ x : ZMod P, f (x + t) * eR (φ x) *
          (((if x ∈ BohrSet S ρ then (1 : ℝ) else 0) - bohrCutoff S ρ κ x : ℝ) : ℂ) := by
      rw [← mul_sub]
      have hfB : Finset.univ.filter (fun x : ZMod P => x ∈ BohrSet S ρ) = BohrSet S ρ := by
        ext x; simp
      conv_lhs => rw [← hfB]
      rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ BohrSet S ρ
      · simp only [hx, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one]; ring
      · simp only [hx, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_zero]; ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    have hpt : ∀ x : ZMod P,
        ‖f (x + t) * eR (φ x) *
          (((if x ∈ BohrSet S ρ then (1 : ℝ) else 0) - bohrCutoff S ρ κ x : ℝ) : ℂ)‖ ≤
        if x ∈ BohrSet S (ρ * (1 + κ)) \ BohrSet S (ρ * (1 - κ)) then (1 : ℝ) else 0 := by
      intro x
      rw [norm_mul, norm_mul, norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hbc0 := bohrCutoff_nonneg S ρ κ x
      have hbc1 := bohrCutoff_le_one S (mul_pos hρ_pos hκ_pos).le x
      by_cases hmem : x ∈ BohrSet S (ρ * (1 + κ)) \ BohrSet S (ρ * (1 - κ))
      · rw [if_pos hmem]
        have habs : |(if x ∈ BohrSet S ρ then (1 : ℝ) else 0) - bohrCutoff S ρ κ x| ≤ 1 := by
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        exact mul_le_one₀ (hf _) (abs_nonneg _) habs
      · rw [if_neg hmem]
        have hz : (if x ∈ BohrSet S ρ then (1 : ℝ) else 0) - bohrCutoff S ρ κ x = 0 := by
          by_cases hin : x ∈ BohrSet S (ρ * (1 - κ))
          · have hin' : x ∈ BohrSet S ρ := bohrSet_mono S (by nlinarith) hin
            rw [if_pos hin', bohrCutoff_eq_one_of_mem S (mul_pos hρ_pos hκ_pos).le hin, sub_self]
          · have hout : x ∉ BohrSet S (ρ * (1 + κ)) := fun h => hmem (Finset.mem_sdiff.mpr ⟨h, hin⟩)
            have hout' : x ∉ BohrSet S ρ := fun h => hout (bohrSet_mono S (by nlinarith) h)
            rw [if_neg hout', bohrCutoff_eq_zero_of_not_mem S hout, sub_self]
        rw [hz, abs_zero, mul_zero]
    have hsub : BohrSet S (ρ * (1 - κ)) ⊆ BohrSet S (ρ * (1 + κ)) := bohrSet_mono S (by nlinarith)
    calc (P : ℝ)⁻¹ * ‖∑ x : ZMod P, _‖
        ≤ (P : ℝ)⁻¹ * ∑ x : ZMod P,
            if x ∈ BohrSet S (ρ * (1 + κ)) \ BohrSet S (ρ * (1 - κ)) then (1 : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hpt x))
            (by positivity)
      _ = (P : ℝ)⁻¹ * (((BohrSet S (ρ * (1 + κ))).card : ℝ) - ((BohrSet S (ρ * (1 - κ))).card : ℝ)) := by
          rw [← Finset.sum_filter]
          have hfS : Finset.univ.filter (fun x : ZMod P =>
              x ∈ BohrSet S (ρ * (1 + κ)) \ BohrSet S (ρ * (1 - κ))) =
              BohrSet S (ρ * (1 + κ)) \ BohrSet S (ρ * (1 - κ)) := by ext x; simp
          rw [hfS, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      _ ≤ (P : ℝ)⁻¹ * ((c / 2) * (P : ℝ)) := mul_le_mul_of_nonneg_left hshell (by positivity)
      _ = c / 2 := by field_simp [hPpos.ne']
  have htri := norm_sub_norm_le
    ((P : ℂ)⁻¹ * ∑ x ∈ BohrSet S ρ, f (x + t) * eR (φ x))
    ((P : ℂ)⁻¹ * ∑ x : ZMod P, f (x + t) * (bohrCutoff S ρ κ x : ℂ) * eR (φ x))
  linarith

end

end MrtTt2018
