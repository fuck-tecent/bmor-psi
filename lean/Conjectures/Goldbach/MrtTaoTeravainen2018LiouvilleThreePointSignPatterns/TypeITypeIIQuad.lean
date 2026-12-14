import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIWeyl

/-!
# Locally Quadratic Bracket, Progression Expansion, and Signed-Lift Bridge

Develops the bilinear bracket `quadBracket` of a locally quadratic phase `IsLocQuad S ρ φ`,
exact quadratic polynomial expansion along arithmetic progressions staying inside
`BohrSet S (64 * ρ)`, sub-progression linearization, and the centered-lift bridge
showing global quadratic phases are locally quadratic on `BohrSet S ρ`.
-/

namespace MrtTt2018

open Finset

noncomputable section

/-! ## Bohr Scaling Helpers and Character Lipschitz Bound -/

lemma nat_mul_mem_bohrSet {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {r : ℝ}
    (_hr : 0 ≤ r) {v : ZMod P} (hv : v ∈ BohrSet S r) (k : ℕ) :
    (k : ZMod P) * v ∈ BohrSet S ((k : ℝ) * r) := by
  induction k with
  | zero => simpa using zero_mem_bohrSet S (le_refl (0 : ℝ))
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    exact add_mem_bohrSet ih hv

lemma int_mul_mem_bohrSet {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {r : ℝ}
    (hr : 0 ≤ r) {v : ZMod P} (hv : v ∈ BohrSet S r) (k : ℤ) :
    (k : ZMod P) * v ∈ BohrSet S (((|k| : ℤ) : ℝ) * r) := by
  cases k with
  | ofNat n => simpa using nat_mul_mem_bohrSet hr hv n
  | negSucc n =>
    have h := neg_mem_bohrSet (nat_mul_mem_bohrSet hr hv (n + 1))
    have hcast : ((Int.negSucc n : ZMod P) * v) = -(((n + 1 : ℕ) : ZMod P) * v) := by
      rw [Int.cast_negSucc]; push_cast; ring
    have habs : ((|(Int.negSucc n : ℤ)| : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have hz : |(Int.negSucc n : ℤ)| = ((n + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]; push_cast; rfl
      exact_mod_cast hz
    rw [hcast, habs]; exact h

lemma torusDist_nat_mul_le (n : ℕ) (t : ℝ) : torusDist ((n : ℝ) * t) ≤ (n : ℝ) * torusDist t := by
  induction n with
  | zero => simp [torusDist_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (torusDist_add_le _ _).trans (add_le_add ih le_rfl)

lemma norm_eR_sub_one_le (t : ℝ) : ‖eR t - 1‖ ≤ 2 * Real.pi * torusDist t := by
  set u : ℝ := t - (round t : ℝ)
  have heq : eR t = eR u := by
    rw [show t = u + (round t : ℝ) by simp [u], eR_add_int]
  rw [heq, norm_eR_sub_one_eq]
  have hsin : |Real.sin (Real.pi * u)| ≤ |Real.pi * u| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  change 2 * |Real.sin (Real.pi * u)| ≤ 2 * Real.pi * |u|
  linarith

/-! ## Bilinear Bracket of Locally Quadratic Phases -/

/-- Symmetric second-difference bracket `φ(h₁ + h₂) - φ(h₁) - φ(h₂) + φ(0)`. -/
def quadBracket {P : ℕ} (φ : ZMod P → ℝ) (h₁ h₂ : ZMod P) : ℝ :=
  φ (h₁ + h₂) - φ h₁ - φ h₂ + φ 0

lemma quadBracket_comm {P : ℕ} (φ : ZMod P → ℝ) (h₁ h₂ : ZMod P) :
    quadBracket φ h₁ h₂ = quadBracket φ h₂ h₁ := by
  unfold quadBracket; rw [add_comm h₁ h₂]; ring

lemma quadBracket_zero_left {P : ℕ} (φ : ZMod P → ℝ) (h : ZMod P) :
    quadBracket φ 0 h = 0 := by unfold quadBracket; simp

lemma quadBracket_zero_right {P : ℕ} (φ : ZMod P → ℝ) (h : ZMod P) :
    quadBracket φ h 0 = 0 := by unfold quadBracket; simp

lemma eR_second_diff_eq_quadBracket {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {x h₁ h₂ : ZMod P} (hx : x ∈ BohrSet S (20 * ρ))
    (hh₁ : h₁ ∈ BohrSet S (20 * ρ)) (hh₂ : h₂ ∈ BohrSet S (20 * ρ)) :
    eR (φ (x + h₁ + h₂) - φ (x + h₁) - φ (x + h₂) + φ x) = eR (quadBracket φ h₁ h₂) := by
  have h0 : (0 : ZMod P) ∈ BohrSet S (20 * ρ) := zero_mem_bohrSet S (by linarith)
  have hcube : eR (cubeDiff3 φ 0 h₁ h₂ x) = 1 := by
    refine hφ 0 h₁ h₂ x fun ω₁ ω₂ ω₃ => ?_
    have ha : (if ω₁ then h₁ else 0) ∈ BohrSet S (20 * ρ) := by cases ω₁ <;> assumption
    have hb : (if ω₂ then h₂ else 0) ∈ BohrSet S (20 * ρ) := by cases ω₂ <;> assumption
    have hc : (if ω₃ then x else 0) ∈ BohrSet S (20 * ρ) := by cases ω₃ <;> assumption
    rw [zero_add]
    exact bohrSet_mono S (by linarith : 20 * ρ + 20 * ρ + 20 * ρ ≤ 64 * ρ)
      (add_mem_bohrSet (add_mem_bohrSet ha hb) hc)
  have hident : φ (x + h₁ + h₂) - φ (x + h₁) - φ (x + h₂) + φ x =
      quadBracket φ h₁ h₂ + cubeDiff3 φ 0 h₁ h₂ x := by
    unfold quadBracket cubeDiff3
    simp only [zero_add]
    rw [show h₁ + h₂ + x = x + h₁ + h₂ by ring,
      show h₁ + x = x + h₁ by ring,
      show h₂ + x = x + h₂ by ring]
    ring
  rw [hident, eR_add, hcube, mul_one]

lemma eR_quadBracket_add_left {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {h₁ h₂ h₃ : ZMod P} (hh₁ : h₁ ∈ BohrSet S (20 * ρ))
    (hh₂ : h₂ ∈ BohrSet S (20 * ρ)) (hh₃ : h₃ ∈ BohrSet S (20 * ρ)) :
    eR (quadBracket φ (h₁ + h₂) h₃) = eR (quadBracket φ h₁ h₃) * eR (quadBracket φ h₂ h₃) := by
  have h0 : (0 : ZMod P) ∈ BohrSet S (20 * ρ) := zero_mem_bohrSet S (by linarith)
  have hcube : eR (cubeDiff3 φ 0 h₁ h₂ h₃) = 1 := by
    refine hφ 0 h₁ h₂ h₃ fun ω₁ ω₂ ω₃ => ?_
    have ha : (if ω₁ then h₁ else 0) ∈ BohrSet S (20 * ρ) := by cases ω₁ <;> assumption
    have hb : (if ω₂ then h₂ else 0) ∈ BohrSet S (20 * ρ) := by cases ω₂ <;> assumption
    have hc : (if ω₃ then h₃ else 0) ∈ BohrSet S (20 * ρ) := by cases ω₃ <;> assumption
    rw [zero_add]
    exact bohrSet_mono S (by linarith : 20 * ρ + 20 * ρ + 20 * ρ ≤ 64 * ρ)
      (add_mem_bohrSet (add_mem_bohrSet ha hb) hc)
  have hident : quadBracket φ (h₁ + h₂) h₃ =
      quadBracket φ h₁ h₃ + quadBracket φ h₂ h₃ + cubeDiff3 φ 0 h₁ h₂ h₃ := by
    unfold quadBracket cubeDiff3
    simp only [zero_add]; ring
  rw [hident, eR_add, eR_add, hcube, mul_one]

lemma eR_quadBracket_add_right {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {h₁ h₂ h₃ : ZMod P} (hh₁ : h₁ ∈ BohrSet S (20 * ρ))
    (hh₂ : h₂ ∈ BohrSet S (20 * ρ)) (hh₃ : h₃ ∈ BohrSet S (20 * ρ)) :
    eR (quadBracket φ h₁ (h₂ + h₃)) = eR (quadBracket φ h₁ h₂) * eR (quadBracket φ h₁ h₃) := by
  rw [quadBracket_comm, quadBracket_comm φ h₁ h₂, quadBracket_comm φ h₁ h₃]
  exact eR_quadBracket_add_left hρ hφ hh₂ hh₃ hh₁

lemma eR_quadBracket_neg_left {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {h₁ h₂ : ZMod P} (hh₁ : h₁ ∈ BohrSet S (20 * ρ)) (hh₂ : h₂ ∈ BohrSet S (20 * ρ)) :
    eR (quadBracket φ (-h₁) h₂) = eR (-quadBracket φ h₁ h₂) := by
  have h := eR_quadBracket_add_left hρ hφ hh₁ (neg_mem_bohrSet hh₁) hh₂
  rw [add_neg_cancel, quadBracket_zero_left, eR_zero] at h
  have hne : eR (quadBracket φ h₁ h₂) ≠ 0 := by unfold eR; exact Complex.exp_ne_zero _
  rw [eR_neg]
  exact mul_left_cancel₀ hne (by rw [← h, mul_inv_cancel₀ hne])

lemma eR_quadBracket_sub_left {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {h₁ h₂ h₃ : ZMod P} (hh₁ : h₁ ∈ BohrSet S (20 * ρ))
    (hh₂ : h₂ ∈ BohrSet S (20 * ρ)) (hh₃ : h₃ ∈ BohrSet S (20 * ρ)) :
    eR (quadBracket φ (h₁ - h₂) h₃) = eR (quadBracket φ h₁ h₃ - quadBracket φ h₂ h₃) := by
  rw [sub_eq_add_neg, eR_quadBracket_add_left hρ hφ hh₁ (neg_mem_bohrSet hh₂) hh₃,
    eR_quadBracket_neg_left hρ hφ hh₂ hh₃, ← eR_add, sub_eq_add_neg]

lemma eR_locQuad_first_diff {P : ℕ} (φ : ZMod P → ℝ) (x h : ZMod P) :
    eR (φ (x + h) - φ x) = eR (φ h - φ 0) * eR (quadBracket φ x h) := by
  rw [← eR_add]; congr 1; unfold quadBracket; ring

/-- Exact quadratic expansion of `eR (φ (x₀ + j * step))` along any progression staying in
`BohrSet S (64 * ρ)`. The leading quadratic coefficient `quadBracket φ step step / 2`
depends only on `step`, not on `x₀`. -/
theorem eR_locQuad_ap {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {x₀ step : ZMod P} (hx₀ : x₀ ∈ BohrSet S (16 * ρ)) (hstep : step ∈ BohrSet S (16 * ρ))
    {L : ℕ} (hstay : ∀ j : ℕ, j ≤ L → x₀ + (j : ZMod P) * step ∈ BohrSet S (64 * ρ)) :
    ∀ j : ℕ, j ≤ L →
      eR (φ (x₀ + (j : ZMod P) * step)) =
        eR ((quadBracket φ step step / 2) * (j : ℝ) ^ 2 +
            (φ (x₀ + step) - φ x₀ - quadBracket φ step step / 2) * (j : ℝ) + φ x₀) := by
  set q2 : ℝ := quadBracket φ step step
  set Δ₁ : ℝ := φ (x₀ + step) - φ x₀
  let p : ℕ → ℝ := fun j => (q2 / 2) * (j : ℝ) ^ 2 + (Δ₁ - q2 / 2) * (j : ℝ) + φ x₀
  intro j
  change j ≤ L → eR (φ (x₀ + (j : ZMod P) * step)) = eR (p j)
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjL
    match j with
    | 0 => simp [p]
    | 1 =>
      simp only [Nat.cast_one, one_mul, one_pow, p, Δ₁]; congr 1; ring
    | 2 =>
      have h2 := eR_second_diff_eq_quadBracket hρ hφ
        (bohrSet_mono S (by linarith) hx₀)
        (bohrSet_mono S (by linarith) hstep)
        (bohrSet_mono S (by linarith) hstep)
      have harg : x₀ + ((2 : ℕ) : ZMod P) * step = x₀ + step + step := by push_cast; ring
      have hp2 : p 2 = q2 + 2 * φ (x₀ + step) - φ x₀ := by dsimp [p, Δ₁]; norm_num; ring
      rw [harg, hp2]
      have hsplit : φ (x₀ + step + step) =
          (φ (x₀ + step + step) - φ (x₀ + step) - φ (x₀ + step) + φ x₀) +
          (2 * φ (x₀ + step) - φ x₀) := by ring
      rw [hsplit, eR_add, h2, ← eR_add]
      congr 1; ring
    | k + 3 =>
      have hcube : eR (cubeDiff3 φ (x₀ + (k : ZMod P) * step) step step step) = 1 := by
        refine hφ (x₀ + (k : ZMod P) * step) step step step fun ω₁ ω₂ ω₃ => ?_
        let r : ℕ := (if ω₁ then 1 else 0) + (if ω₂ then 1 else 0) + (if ω₃ then 1 else 0)
        have hr_le : k + r ≤ L := by
          cases ω₁ <;> cases ω₂ <;> cases ω₃ <;> (simp only [r, ↓reduceIte, Bool.false_eq_true]; omega)
        have hvert : x₀ + (k : ZMod P) * step + (if ω₁ then step else 0) +
            (if ω₂ then step else 0) + (if ω₃ then step else 0) =
            x₀ + ((k + r : ℕ) : ZMod P) * step := by
          cases ω₁ <;> cases ω₂ <;> cases ω₃ <;>
            (simp only [r, ↓reduceIte, Bool.false_eq_true]; push_cast; ring)
        rw [hvert]; exact hstay (k + r) hr_le
      have hih0 := ih k (by omega) (by omega)
      have hih1 := ih (k + 1) (by omega) (by omega)
      have hih2 := ih (k + 2) (by omega) (by omega)
      have hp3 : p (k + 3) = 3 * p (k + 2) - 3 * p (k + 1) + p k := by
        dsimp [p]; push_cast; ring
      have hφ3 : φ (x₀ + ((k + 3 : ℕ) : ZMod P) * step) =
          cubeDiff3 φ (x₀ + (k : ZMod P) * step) step step step +
          (3 * φ (x₀ + ((k + 2 : ℕ) : ZMod P) * step) -
           3 * φ (x₀ + ((k + 1 : ℕ) : ZMod P) * step) +
           φ (x₀ + (k : ZMod P) * step)) := by
        unfold cubeDiff3
        have ha1 : x₀ + (k : ZMod P) * step + step = x₀ + ((k + 1 : ℕ) : ZMod P) * step := by
          push_cast; ring
        have ha2 : x₀ + (k : ZMod P) * step + step + step =
            x₀ + ((k + 2 : ℕ) : ZMod P) * step := by push_cast; ring
        have ha3 : x₀ + (k : ZMod P) * step + step + step + step =
            x₀ + ((k + 3 : ℕ) : ZMod P) * step := by push_cast; ring
        rw [ha3, ha2, ha1]; ring
      rw [hφ3, eR_add, hcube, one_mul, hp3]
      have hlin : ∀ a b c : ℝ, eR (3 * a - 3 * b + c) = (eR a) ^ 3 * (eR b)⁻¹ ^ 3 * eR c := by
        intro a b c
        rw [show 3 * a - 3 * b + c = (a * ((3 : ℕ) : ℝ)) + (-(b * ((3 : ℕ) : ℝ))) + c by push_cast; ring,
          eR_add, eR_add, eR_neg, eR_nat_mul, eR_nat_mul, inv_pow]
      rw [hlin, hlin, hih2, hih1, hih0]

/-- Sub-progression linearization: if `‖q * quadBracket φ step step‖ ≤ Δ`, then along
step `2 * q * step` the locally quadratic phase is approximated in `L^∞` by a linear phase. -/
theorem locQuad_linearize_subprog {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {x₀ step : ZMod P} (hx₀ : x₀ ∈ BohrSet S (16 * ρ)) (hstep : step ∈ BohrSet S (16 * ρ))
    {L q : ℕ} (hstay : ∀ j : ℕ, j ≤ L → x₀ + (j : ZMod P) * step ∈ BohrSet S (64 * ρ))
    {Δ : ℝ} (hΔ : torusDist ((q : ℝ) * quadBracket φ step step) ≤ Δ)
    {k : ℕ} (hk : 2 * q * k ≤ L) :
    ‖eR (φ (x₀ + ((2 * q * k : ℕ) : ZMod P) * step)) -
      eR ((2 * (q : ℝ) * (φ (x₀ + step) - φ x₀ - quadBracket φ step step / 2)) * (k : ℝ) +
          φ x₀)‖ ≤
      2 * Real.pi * (2 * (q : ℝ) * (k : ℝ) ^ 2 * Δ) := by
  have hap := eR_locQuad_ap hρ hφ hx₀ hstep hstay (2 * q * k) hk
  set q2 : ℝ := quadBracket φ step step
  set β' : ℝ := 2 * (q : ℝ) * (φ (x₀ + step) - φ x₀ - q2 / 2)
  have harg : (q2 / 2) * ((2 * q * k : ℕ) : ℝ) ^ 2 +
      (φ (x₀ + step) - φ x₀ - q2 / 2) * ((2 * q * k : ℕ) : ℝ) + φ x₀ =
      (((2 * q * k ^ 2 : ℕ) : ℝ) * ((q : ℝ) * q2)) + (β' * (k : ℝ) + φ x₀) := by
    dsimp [β']; push_cast; ring
  rw [hap, harg, eR_add, show eR (((2 * q * k ^ 2 : ℕ) : ℝ) * ((q : ℝ) * q2)) *
      eR (β' * (k : ℝ) + φ x₀) - eR (β' * (k : ℝ) + φ x₀) =
      (eR (((2 * q * k ^ 2 : ℕ) : ℝ) * ((q : ℝ) * q2)) - 1) * eR (β' * (k : ℝ) + φ x₀) by ring,
    norm_mul, norm_eR, mul_one]
  calc ‖eR (((2 * q * k ^ 2 : ℕ) : ℝ) * ((q : ℝ) * q2)) - 1‖
      ≤ 2 * Real.pi * torusDist (((2 * q * k ^ 2 : ℕ) : ℝ) * ((q : ℝ) * q2)) :=
        norm_eR_sub_one_le _
    _ ≤ 2 * Real.pi * (((2 * q * k ^ 2 : ℕ) : ℝ) * torusDist ((q : ℝ) * q2)) :=
        mul_le_mul_of_nonneg_left (torusDist_nat_mul_le _ _) (by positivity)
    _ ≤ 2 * Real.pi * (2 * (q : ℝ) * (k : ℝ) ^ 2 * Δ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hΔ (by positivity)) (by positivity)

/-! ## Signed Representative Bridge for Global Quadratic Phases -/

/-- Centered integer representative of `x : ZMod P` in `(-P/2, P/2]`. -/
def signedVal (P : ℕ) (x : ZMod P) : ℤ :=
  if 2 * x.val ≤ P then (x.val : ℤ) else (x.val : ℤ) - (P : ℤ)

lemma signedVal_cast_zmod (P : ℕ) [NeZero P] (x : ZMod P) :
    (signedVal P x : ZMod P) = x := by
  unfold signedVal; split_ifs <;> simp

lemma signedVal_natCast_eq {P n : ℕ} [NeZero P] (hn : 2 * n ≤ P) :
    signedVal P (n : ZMod P) = (n : ℤ) := by
  have hP := NeZero.pos P
  have hlt : n < P := by omega
  unfold signedVal
  rw [ZMod.val_natCast_of_lt hlt]
  simp [hn]

lemma abs_signedVal_le_of_mem_bohr {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {r : ℝ}
    (h1S : (1 : ZMod P) ∈ S) {x : ZMod P} (hx : x ∈ BohrSet S r) :
    |(signedVal P x : ℝ)| ≤ r * (P : ℝ) := by
  have htd : torusDist ((x.val : ℝ) / (P : ℝ)) ≤ r := by
    have := mem_bohrSet.mp hx 1 h1S; rwa [one_mul] at this
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hlt : x.val < P := ZMod.val_lt x
  unfold signedVal; split_ifs with h2
  · have h2R : (2 : ℝ) * (x.val : ℝ) ≤ (P : ℝ) := by exact_mod_cast h2
    rw [torusDist_of_nonneg_of_le_half (by positivity) ((div_le_iff₀ hP).mpr (by linarith))] at htd
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (div_le_iff₀ hP).mp htd
  · have h2R : (P : ℝ) ≤ (2 : ℝ) * (x.val : ℝ) := by exact_mod_cast (by omega : P ≤ 2 * x.val)
    rw [torusDist_of_half_le_of_le_one ((le_div_iff₀ hP).mpr (by linarith))
      ((div_le_one hP).mpr (by exact_mod_cast hlt.le))] at htd
    have hltR : (x.val : ℝ) < (P : ℝ) := by exact_mod_cast hlt
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_of_neg (by linarith)]
    have h1 : 1 - (x.val : ℝ) / (P : ℝ) = ((P : ℝ) - (x.val : ℝ)) / (P : ℝ) := by
      field_simp [hP.ne']
    rw [h1, div_le_iff₀ hP] at htd; linarith

/-- Any global quadratic phase `α s² + β s + γ` on the centered lift `s = signedVal P x`
is locally quadratic on `BohrSet S ρ` whenever `1 ∈ S` and `64 * ρ < 1 / 4`. -/
theorem isLocQuad_of_global_quad {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (h1S : (1 : ZMod P) ∈ S) (hρ : 64 * ρ < 1 / 4) (α β γ : ℝ) :
    IsLocQuad S ρ (fun x => α * (signedVal P x : ℝ) ^ 2 + β * (signedVal P x : ℝ) + γ) := by
  intro x h₁ h₂ h₃ hv
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hstep : ∀ (u v h : ZMod P),
      u ∈ BohrSet S (64 * ρ) → u + h ∈ BohrSet S (64 * ρ) →
      v ∈ BohrSet S (64 * ρ) → v + h ∈ BohrSet S (64 * ρ) →
      signedVal P (v + h) - signedVal P v = signedVal P (u + h) - signedVal P u := by
    intro u v h hu huh hv hvh
    have hcong : (((signedVal P (v + h) - signedVal P v) -
        (signedVal P (u + h) - signedVal P u) : ℤ) : ZMod P) = 0 := by
      push_cast; simp only [signedVal_cast_zmod]; ring
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcong
    have hlt : |((signedVal P (v + h) : ℝ) - (signedVal P v : ℝ)) -
        ((signedVal P (u + h) : ℝ) - (signedVal P u : ℝ))| < (P : ℝ) := by
      have b1 := abs_signedVal_le_of_mem_bohr h1S hvh
      have b2 := abs_signedVal_le_of_mem_bohr h1S hv
      have b3 := abs_signedVal_le_of_mem_bohr h1S huh
      have b4 := abs_signedVal_le_of_mem_bohr h1S hu
      have htri : |((signedVal P (v + h) : ℝ) - (signedVal P v : ℝ)) -
          ((signedVal P (u + h) : ℝ) - (signedVal P u : ℝ))| ≤
          |(signedVal P (v + h) : ℝ)| + |(signedVal P v : ℝ)| +
          |(signedVal P (u + h) : ℝ)| + |(signedVal P u : ℝ)| := by
        have h1 := abs_sub ((signedVal P (v + h) : ℝ) - (signedVal P v : ℝ))
          ((signedVal P (u + h) : ℝ) - (signedVal P u : ℝ))
        have h2 := abs_sub (signedVal P (v + h) : ℝ) (signedVal P v : ℝ)
        have h3 := abs_sub (signedVal P (u + h) : ℝ) (signedVal P u : ℝ)
        linarith
      nlinarith
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hEqR : |((signedVal P (v + h) : ℝ) - (signedVal P v : ℝ)) -
          ((signedVal P (u + h) : ℝ) - (signedVal P u : ℝ))| = (P : ℝ) * |(k : ℝ)| := by
        have hc : ((signedVal P (v + h) : ℝ) - (signedVal P v : ℝ)) -
            ((signedVal P (u + h) : ℝ) - (signedVal P u : ℝ)) = (P : ℝ) * (k : ℝ) := by
          exact_mod_cast hk
        rw [hc, abs_mul, abs_of_pos hP]
      nlinarith
    rw [hk0, mul_zero] at hk; omega
  have hv000 : x ∈ BohrSet S (64 * ρ) := by simpa using hv false false false
  have hv100 : x + h₁ ∈ BohrSet S (64 * ρ) := by simpa using hv true false false
  have hv010 : x + h₂ ∈ BohrSet S (64 * ρ) := by simpa using hv false true false
  have hv001 : x + h₃ ∈ BohrSet S (64 * ρ) := by simpa using hv false false true
  have hv110 : x + h₁ + h₂ ∈ BohrSet S (64 * ρ) := by simpa using hv true true false
  have hv101 : x + h₁ + h₃ ∈ BohrSet S (64 * ρ) := by simpa using hv true false true
  have hv011 : x + h₂ + h₃ ∈ BohrSet S (64 * ρ) := by simpa using hv false true true
  have hv111 : x + h₁ + h₂ + h₃ ∈ BohrSet S (64 * ρ) := by simpa using hv true true true
  have e110 := hstep x (x + h₁) h₂ hv000 hv010 hv100 hv110
  have e101 := hstep x (x + h₁) h₃ hv000 hv001 hv100 hv101
  have e011 := hstep x (x + h₂) h₃ hv000 hv001 hv010 hv011
  have e111 := hstep x (x + h₁ + h₂) h₃ hv000 hv001 hv110 hv111
  have r110 : (signedVal P (x + h₁ + h₂) : ℝ) =
      (signedVal P (x + h₁) : ℝ) + (signedVal P (x + h₂) : ℝ) - (signedVal P x : ℝ) := by
    exact_mod_cast (by omega : signedVal P (x + h₁ + h₂) =
      signedVal P (x + h₁) + signedVal P (x + h₂) - signedVal P x)
  have r101 : (signedVal P (x + h₁ + h₃) : ℝ) =
      (signedVal P (x + h₁) : ℝ) + (signedVal P (x + h₃) : ℝ) - (signedVal P x : ℝ) := by
    exact_mod_cast (by omega : signedVal P (x + h₁ + h₃) =
      signedVal P (x + h₁) + signedVal P (x + h₃) - signedVal P x)
  have r011 : (signedVal P (x + h₂ + h₃) : ℝ) =
      (signedVal P (x + h₂) : ℝ) + (signedVal P (x + h₃) : ℝ) - (signedVal P x : ℝ) := by
    exact_mod_cast (by omega : signedVal P (x + h₂ + h₃) =
      signedVal P (x + h₂) + signedVal P (x + h₃) - signedVal P x)
  have r111 : (signedVal P (x + h₁ + h₂ + h₃) : ℝ) =
      (signedVal P (x + h₁) : ℝ) + (signedVal P (x + h₂) : ℝ) +
      (signedVal P (x + h₃) : ℝ) - 2 * (signedVal P x : ℝ) := by
    exact_mod_cast (by omega : signedVal P (x + h₁ + h₂ + h₃) =
      signedVal P (x + h₁) + signedVal P (x + h₂) + signedVal P (x + h₃) - 2 * signedVal P x)
  have hzero : cubeDiff3 (fun y => α * (signedVal P y : ℝ) ^ 2 + β * (signedVal P y : ℝ) + γ)
      x h₁ h₂ h₃ = 0 := by
    unfold cubeDiff3; dsimp only; rw [r111, r110, r101, r011]; ring
  rw [hzero, eR_zero]

end

end MrtTt2018
