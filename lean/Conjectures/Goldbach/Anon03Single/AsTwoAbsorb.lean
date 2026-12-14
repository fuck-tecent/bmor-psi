import Conjectures.Goldbach.Anon03Single.AsInner

-- The box count and boundary estimates are adapted from CuTypicalCore
-- (Goldbach-Proofs contributors, Apache-2.0).
open Filter ChowlaPoolTypeI
noncomputable section
namespace ASingle.TI

private lemma box_log_lower {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    κ / 2 ≤ Real.log (1 + κ) := by
  have hpos : 0 < 1 + κ := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
  rw [show 1 - (1 + κ)⁻¹ = κ / (1 + κ) by field_simp; ring]
  exact div_le_div_of_nonneg_left hκ0.le hpos (by linarith)

private lemma box_count {L D x : ℝ} (hL : 4 ≤ L) (hD : 0 ≤ D)
    (hx : 1 ≤ x) (hl : Real.log x ≤ L) :
    let κ : ℝ := 1 / L ^ D
    ((⌈Real.log x / Real.log (1 + κ)⌉₊ + 1 : ℕ) : ℝ) ≤ L ^ (D + 2) := by
  intro κ
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hkl := box_log_lower hk
    (div_le_one_of_le₀ (Real.one_le_rpow h1 hD) (by positivity))
  have hd : Real.log x / Real.log (1 + κ) ≤ 2 * L ^ (D + 1) := by
    calc
      _ ≤ L / (κ / 2) := div_le_div₀ hp.le hl (by positivity) hkl
      _ = _ := by rw [Real.rpow_add_one hp.ne']; dsimp [κ]; field_simp
  have hnn : 0 ≤ Real.log x / Real.log (1 + κ) :=
    div_nonneg (Real.log_nonneg hx) (by linarith)
  have ha : 1 ≤ L ^ (D + 1) := Real.one_le_rpow h1 (by linarith)
  push_cast
  calc
    _ ≤ 4 * L ^ (D + 1) := by linarith only [hd, Nat.ceil_lt_add_one hnn, ha]
    _ ≤ L ^ (D + 1) * L := by rw [mul_comm]; gcongr
    _ = L ^ (D + 2) := by rw [← Real.rpow_add_one hp.ne']; congr 1; ring

private lemma absorb_power {L x c a A : ℝ} (hL : 1 ≤ L) (hx : 0 ≤ x)
    (hc : c ≤ L) (ha : a + 1 ≤ -(A + 1)) :
    c * x * L ^ a ≤ x / L ^ (A + 1) := by
  have hp := zero_lt_one.trans_le hL
  calc
    _ ≤ L * x * L ^ a := by gcongr
    _ = x * L ^ (a + 1) := by rw [Real.rpow_add_one hp.ne']; ring
    _ ≤ x * L ^ (-(A + 1)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL ha) hx
    _ = _ := by rw [Real.rpow_neg hp.le, div_eq_mul_inv]

private lemma box_boundary {L D x : ℝ} (hL : 1 ≤ L) (hx : 0 < x)
    (hb : 3 * L ^ D ≤ x) :
    Real.sqrt ((12 * (1 / L ^ D) + 3 / x) * (1 + L) ^ 3) ≤ 16 * L ^ (2 - D / 2) := by
  have hp := zero_lt_one.trans_le hL
  have h3 : 3 / x ≤ 1 / L ^ D := by
    rw [div_le_div_iff₀ hx (by positivity), one_mul]
    exact hb
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ (13 * (1 / L ^ D)) * (2 * L) ^ 3 := by
      exact mul_le_mul (by linarith only [h3])
        (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity) (by positivity)
    _ = 104 * L ^ (3 - D) := by
      rw [Real.rpow_sub hp, show L ^ (3 : ℝ) = L ^ (3 : ℕ) by
        simp]
      ring
    _ ≤ 256 * L ^ (4 - D) := by
      exact mul_le_mul (by norm_num)
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity) (by norm_num)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hp.le]
      congr 1 <;> [norm_num; (congr 1; push_cast; ring)]

private lemma box_terms {A C D P L x J E : ℝ} {k : ℕ}
    (hL : 256 ≤ L) (hk : 72 * (24 : ℝ)^k ≤ L)
    (hx : 0 < x) (hE : 0 < E) (hJ' : J ≤ L ^ (D + 2))
    (hP : D + 5 + (A + 1) ≤ P / 2) (hP' : D + C + A ≤ P)
    (he : 32 * (k : ℝ) * L ^ ((D + 2 + 1 + C) + (A + 1)) ≤ E) :
    J * (4 * L) *
        (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * x * L ^ (-P / 2) +
         8 * (k : ℝ) * L ^ C * x / E +
         x * L ^ (C - P - 5)) ≤ 3 * (x / L ^ (A + 1)) := by
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hfloor : ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) ≤ 3 * L := by
    push_cast
    linarith only [hL, Nat.floor_le (by positivity : 0 ≤ 2 * L)]
  have hj : J * (4 * L) ≤ 4 * L ^ (D + 2 + 1) := by
    refine (mul_le_mul_of_nonneg_right hJ' (show 0 ≤ 4 * L by positivity)).trans_eq ?_
    rw [Real.rpow_add_one hp.ne']
    ring
  have b₁ : J * (4 * L) * (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k *
      x * L ^ (-P / 2)) ≤ x / L ^ (A + 1) := by
    calc
      _ ≤ (4 * L ^ (D + 2 + 1)) * (6 * (3 * L) * (24 : ℝ) ^ k * x * L ^ (-P / 2)) := by
        exact mul_le_mul hj (by gcongr) (by positivity) (by positivity)
      _ = (72 * (24 : ℝ)^k) * x * L ^ ((D + 2 + 1 + 1) + (-P / 2)) := by
        rw [Real.rpow_add hp (D + 2 + 1 + 1), Real.rpow_add_one hp.ne' (D + 2 + 1)]
        ring
      _ ≤ _ := absorb_power h1 hx.le hk (by linarith only [hP])
  have b₂ : J * (4 * L) * (8 * (k : ℝ) * L ^ C * x / E) ≤ x / L ^ (A + 1) := by
    calc
      _ ≤ (4 * L ^ (D + 2 + 1)) * (8 * (k : ℝ) * L ^ C * x / E) :=
        mul_le_mul_of_nonneg_right hj (by positivity)
      _ = (32 * (k : ℝ) * L ^ (D + 2 + 1 + C)) * x / E := by
        rw [Real.rpow_add hp (D + 2 + 1) C]
        ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ hE (by positivity)]
        rw [Real.rpow_add hp (D + 2 + 1 + C)] at he
        convert mul_le_mul_of_nonneg_left he hx.le using 1
        ring
  have b₃ : J * (4 * L) * (x * L ^ (C - P - 5)) ≤ x / L ^ (A + 1) := by
    calc
      _ ≤ (4 * L ^ (D + 2 + 1)) * (x * L ^ (C - P - 5)) :=
        mul_le_mul_of_nonneg_right hj (by positivity)
      _ = 4 * x * L ^ ((D + 2 + 1) + (C - P - 5)) := by
        rw [Real.rpow_add hp (D + 2 + 1) (C - P - 5)]
        ring
      _ ≤ _ := absorb_power h1 hx.le (by linarith) (by linarith only [hP'])
  rw [mul_add (J * _), mul_add (J * _)]
  linarith only [b₁, b₂, b₃]

private lemma lower_endpoint {B : ℝ} {H X h : ℕ} (hv : Valid B H X h)
    (hH : 1 ≤ H) (hL : 1 ≤ Real.log H) (ht : 2 ≤ (Real.log H) ^ (2 / 5 : ℝ)) :
    Real.exp (Real.log H / 2) ≤ (X : ℝ) := by
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  let L := Real.log H
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hsmall : L ^ (3 / 5 : ℝ) * 2 ≤ L := by
    refine (mul_le_mul_of_nonneg_left ht (show 0 ≤ L ^ (3 / 5 : ℝ) by positivity)).trans_eq ?_
    change L ^ (3 / 5 : ℝ) * L ^ (2 / 5 : ℝ) = L
    rw [← Real.rpow_add hp, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one]
  calc
    _ ≤ Real.exp (L + -(L ^ (3 / 5 : ℝ))) := Real.exp_le_exp.mpr (by
      change L / 2 ≤ _
      linarith only [hsmall])
    _ = H * Real.exp (-((Real.log H) ^ (3 / 5 : ℝ))) := by
      rw [Real.exp_add]
      dsimp [L]
      rw [Real.exp_log hH']
    _ ≤ _ := hv.2.2.2.1

lemma absorb_two {ε B A : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) (_hB : 0 < B)
    (hA : 0 < A) (k : ℕ) (_hk : 1 ≤ k) :
    let C_beta := A + 15
    let A_box := 2 * C_beta + 2 * A + 30
    let A_pos := 2 * A_box + 2 * A + 40
    ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, Valid B H X h →
      let L : ℝ := Real.log (H : ℝ)
      let κ : ℝ := 1 / L ^ A_box
      let K : ℕ := ⌈Real.log (X : ℝ) / Real.log (1 + κ)⌉₊ + 1
      2 * (X : ℝ) * (1 + L) ^ 7 / L ^ C_beta +
      L ^ C_beta * (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) +
      (K : ℝ) * (4 * L) *
        (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) +
         8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) +
         (X : ℝ) * L ^ (C_beta - A_pos - 5)) +
      (8 * L) * (X : ℝ) * L ^ (C_beta - A_pos) ≤ (X : ℝ) / L ^ A := by
  intro C D P
  have hD : 0 ≤ D := by dsimp [D, C]; positivity
  obtain ⟨L₁, _, ha⟩ := exp_rpow_beats_poly (C := 3) (α := D)
    (c := 1 / 2) (β := 1) (by norm_num) (by norm_num) zero_lt_one
  obtain ⟨L₂, _, hb⟩ := exp_rpow_beats_poly (C := 32 * (k:ℝ))
    (α := (D + 2 + 1 + C) + (A + 1)) (c := 1) (β := ε / 8)
    (by positivity) zero_lt_one (by positivity)
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop (by norm_num : 0 < (2 / 5 : ℝ))).comp ht
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop 256,
    ht.eventually_ge_atTop (72 * (24 : ℝ)^k), ht.eventually_ge_atTop L₁,
    ht.eventually_ge_atTop L₂, ht'.eventually_ge_atTop 2] with H hH hL hk h₁ h₂ htL
  intro X h hv L κ K
  change 256 ≤ L at hL
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hp := zero_lt_one.trans_le hL1
  have hlow : Real.exp (L / 2) ≤ (X:ℝ) := lower_endpoint hv hH hL1 htL
  have hx : 0 < (X:ℝ) := (Real.exp_pos _).trans_le hlow
  have hx1 : 1 ≤ (X:ℝ) := (Real.one_le_exp (by positivity : 0 ≤ L / 2)).trans hlow
  have hK : (K:ℝ) ≤ L ^ (D + 2) := box_count (by linarith only [hL]) hD hx1
    (Real.log_le_log hx (by exact_mod_cast hv.2.2.2.2))
  have hd := ha L h₁
  rw [Real.rpow_one, one_div, inv_mul_eq_div] at hd
  have he := hb L h₂
  rw [one_mul] at he
  have b₁ : 2 * (X:ℝ) * (1 + L) ^ 7 / L ^ C ≤ (X:ℝ) / L ^ (A + 1) := by
    calc
      _ ≤ 2 * (X:ℝ) * (2 * L) ^ 7 / L ^ C := by
        gcongr
        linarith only [hL]
      _ = 256 * (X:ℝ) * L ^ (7 - C) := by
        rw [Real.rpow_sub hp, show L ^ (7 : ℝ) = L ^ (7 : ℕ) by simp]
        ring
      _ ≤ _ := absorb_power hL1 hx.le hL (by dsimp [C]; linarith)
  have b₂ : L ^ C * (X:ℝ) * Real.sqrt ((12 * κ + 3 / (X:ℝ)) * (1 + L) ^ 3) ≤
      (X:ℝ) / L ^ (A + 1) := by
    calc
      _ ≤ L ^ C * (X:ℝ) * (16 * L ^ (2 - D / 2)) :=
        mul_le_mul_of_nonneg_left (box_boundary hL1 hx (hd.trans hlow)) (by positivity)
      _ = 16 * (X:ℝ) * L ^ (C + (2 - D / 2)) := by
        rw [Real.rpow_add hp C (2 - D / 2)]
        ring
      _ ≤ _ := absorb_power hL1 hx.le (by linarith only [hL]) (by dsimp [D]; linarith)
  have b₃ := box_terms (P := P) hL hk hx (Real.exp_pos _) hK
    (by dsimp [P]; linarith) (by dsimp [P, D, C]; linarith) he
  have b₄ : (8 * L) * (X:ℝ) * L ^ (C - P) ≤ (X:ℝ) / L ^ (A + 1) := by
    calc
      _ = 8 * (X:ℝ) * L ^ ((C - P) + 1) := by rw [Real.rpow_add_one hp.ne']; ring
      _ ≤ _ := absorb_power hL1 hx.le (by linarith only [hL]) (by dsimp [P, D, C]; linarith)
  have hall : 6 * ((X:ℝ) / L ^ (A + 1)) ≤ (X:ℝ) / L ^ A := by
    calc
      _ ≤ L * ((X:ℝ) / L ^ (A + 1)) := by gcongr; linarith only [hL]
      _ = _ := by rw [Real.rpow_add_one hp.ne']; field_simp
  exact le_trans (add_le_add (add_le_add (add_le_add b₁ b₂) b₃) b₄) (by linarith only [hall])

end ASingle.TI
