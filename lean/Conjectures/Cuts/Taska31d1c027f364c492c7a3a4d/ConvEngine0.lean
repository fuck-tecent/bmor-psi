import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.RoughEngine

namespace TA31D

/-! ### Part 1: Exact Exponential Bin Edges (`scale = 2^128`, `Rmax = 2^18`) -/

def scale128 : ℕ := 2 ^ 128

def unitLo : ℕ := 340283664997628980397099824920787805070
def unitHi : ℕ := 340283664997628980397099824920787805071

theorem unit_bounds :
    (unitLo : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (1 / 262144 : ℝ) ∧
    Real.exp (1 / 262144 : ℝ) < (unitHi : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
  have hx0 : (0 : ℝ) ≤ (1 / 262144 : ℝ) := by norm_num
  have hx1 : |(1 / 262144 : ℝ)| ≤ 1 := by norm_num
  have hlo := Real.sum_le_exp_of_nonneg hx0 7
  have hhi := Real.exp_bound hx1 (show 0 < 7 by decide)
  have hsum_lo : (unitLo : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < ∑ i ∈ Finset.range 7, (1 / 262144 : ℝ) ^ i / (i.factorial : ℝ) := by
    unfold unitLo
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hsum_hi :
      (∑ i ∈ Finset.range 7, (1 / 262144 : ℝ) ^ i / (i.factorial : ℝ)) +
        |(1 / 262144 : ℝ)| ^ 7 * (((7 : ℕ).succ : ℝ) / ((Nat.factorial 7 : ℝ) * 7)) <
      (unitHi : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
    unfold unitHi
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hhi' := (abs_sub_le_iff.mp hhi).1
  constructor <;> linarith

def mulLo128 (a b : ℕ) : ℕ := Nat.shiftRight (Nat.mul a b) 128

def mulHi128 (a b : ℕ) : ℕ := Nat.shiftRight (Nat.add (Nat.mul a b) (Nat.sub scale128 1)) 128

theorem mulLo128_lt {a b : ℕ} {x y : ℝ}
    (ha : (a : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp x)
    (hb : (b : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp y)
    (hstrict : (a : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp x ∨ (b : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp y) :
    (mulLo128 a b : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (x + y) := by
  have h2pos : (0 : ℝ) < ((2 ^ 128 : ℕ) : ℝ) := by positivity
  have hdiv : ((mulLo128 a b : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
    unfold mulLo128
    change (((a * b) >>> 128 : ℕ) : ℝ) ≤ _
    rw [Nat.shiftRight_eq_div_pow]
    exact (castDivBounds (a * b) (2 ^ 128) (by positivity)).1
  have hprod : ((a : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) * ((b : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) < Real.exp x * Real.exp y := by
    rcases hstrict with h1 | h2
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity)) (mul_lt_mul_of_pos_right h1 (Real.exp_pos y))
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha (by positivity)) (mul_lt_mul_of_pos_left h2 (Real.exp_pos x))
  rw [Real.exp_add]
  have h1 : (mulLo128 a b : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ ((a : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) * ((b : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) := by
    have := div_le_div_of_nonneg_right hdiv h2pos.le
    rw [Nat.cast_mul] at this
    linarith [show ((a : ℝ) * (b : ℝ)) / ((2 ^ 128 : ℕ) : ℝ) / ((2 ^ 128 : ℕ) : ℝ) =
      ((a : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) * ((b : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) by ring]
  linarith

theorem mulHi128_gt {a b : ℕ} {x y : ℝ}
    (ha : Real.exp x ≤ (a : ℝ) / ((2 ^ 128 : ℕ) : ℝ))
    (hb : Real.exp y ≤ (b : ℝ) / ((2 ^ 128 : ℕ) : ℝ))
    (hstrict : Real.exp x < (a : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∨ Real.exp y < (b : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) :
    Real.exp (x + y) < (mulHi128 a b : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
  have h2pos : (0 : ℝ) < ((2 ^ 128 : ℕ) : ℝ) := by positivity
  have hceil : ((a * b : ℕ) : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ ((mulHi128 a b : ℕ) : ℝ) := by
    unfold mulHi128 scale128
    change _ ≤ (((a * b + (2 ^ 128 - 1)) >>> 128 : ℕ) : ℝ)
    rw [Nat.shiftRight_eq_div_pow, div_le_iff₀ h2pos]
    have h1 : a * b ≤ ((a * b + (2 ^ 128 - 1)) / 2 ^ 128) * 2 ^ 128 := by
      have hdm := Nat.div_add_mod (a * b + (2 ^ 128 - 1)) (2 ^ 128)
      have hml := Nat.mod_lt (a * b + (2 ^ 128 - 1)) (by positivity : 0 < 2 ^ 128)
      omega
    exact_mod_cast h1
  have hprod : Real.exp x * Real.exp y < ((a : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) * ((b : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) := by
    rcases hstrict with h1 | h2
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (Real.exp_pos y)) (mul_le_mul_of_nonneg_left hb (by positivity))
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h2 (Real.exp_pos x)) (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [Real.exp_add]
  have h1 : ((a : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) * ((b : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) ≤ (mulHi128 a b : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
    have := div_le_div_of_nonneg_right hceil h2pos.le
    rw [Nat.cast_mul] at this
    linarith [show ((a : ℝ) * (b : ℝ)) / ((2 ^ 128 : ℕ) : ℝ) / ((2 ^ 128 : ℕ) : ℝ) =
      ((a : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) * ((b : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) by ring]
  linarith

def powLH (uL uH : ℕ) : ℕ → ℕ × ℕ
  | 0 => (scale128, scale128)
  | n + 1 =>
    let r := powLH uL uH n
    (mulLo128 r.1 uL, mulHi128 r.2 uH)

noncomputable def powLHFastGo (bL bH cL cH : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (cL, cH)
  | fuel + 1, e =>
    if Nat.beq e 0 then (cL, cH)
    else
      let cL' := if Nat.beq (Nat.land e 1) 1 then mulLo128 cL bL else cL
      let cH' := if Nat.beq (Nat.land e 1) 1 then mulHi128 cH bH else cH
      forceNat cL' fun cL'' =>
      forceNat cH' fun cH'' =>
      forceNat (mulLo128 bL bL) fun bL2 =>
      forceNat (mulHi128 bH bH) fun bH2 =>
      forceNat (Nat.shiftRight e 1) fun e' =>
        powLHFastGo bL2 bH2 cL'' cH'' fuel e'

noncomputable def powLHFast (uL uH e : ℕ) : ℕ × ℕ :=
  powLHFastGo uL uH scale128 scale128 32 e

theorem powLHFastGo_bounds (fuel : ℕ) :
    ∀ (bL bH cL cH e : ℕ) (xb xc : ℝ),
      e < 2 ^ fuel →
      (bL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp xb →
      Real.exp xb < (bH : ℝ) / ((2 ^ 128 : ℕ) : ℝ) →
      (cL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp xc →
      Real.exp xc ≤ (cH : ℝ) / ((2 ^ 128 : ℕ) : ℝ) →
      (0 < e ∨ ((cL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp xc ∧ Real.exp xc < (cH : ℝ) / ((2 ^ 128 : ℕ) : ℝ))) →
      let res := powLHFastGo bL bH cL cH fuel e
      (res.1 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (xc + (e : ℝ) * xb) ∧
      Real.exp (xc + (e : ℝ) * xb) < (res.2 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
  induction fuel with
  | zero =>
    intro bL bH cL cH e xb xc he _ _ _ _ hst
    have he0 : e = 0 := by omega
    subst he0
    rcases hst with h0 | h1
    · omega
    · simpa [powLHFastGo] using h1
  | succ f ih =>
    intro bL bH cL cH e xb xc he hbL hbH hcL hcH hst
    unfold powLHFastGo; simp only [forceNat_eq]
    by_cases he0 : e = 0
    · subst he0
      simp only [show Nat.beq 0 0 = true from rfl, ite_true, Nat.cast_zero, zero_mul, add_zero]
      rcases hst with h0 | h1
      · omega
      · exact h1
    · have hne : Nat.beq e 0 = false := by cases h : Nat.beq e 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) he0
      rw [hne]; simp only [Bool.false_eq_true, ite_false]
      have hb2L : (mulLo128 bL bL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (2 * xb) := by
        rw [show 2 * xb = xb + xb by ring]
        exact mulLo128_lt hbL.le hbL.le (Or.inl hbL)
      have hb2H : Real.exp (2 * xb) < (mulHi128 bH bH : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
        rw [show 2 * xb = xb + xb by ring]
        exact mulHi128_gt hbH.le hbH.le (Or.inl hbH)
      have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      have hsh : Nat.shiftRight e 1 = e / 2 := by change e >>> 1 = e / 2; rw [Nat.shiftRight_eq_div_pow, pow_one]
      rw [hsh]
      have hbit : Nat.land e 1 = e % 2 := by
        change e &&& (2 ^ 1 - 1) = e % 2; rw [Nat.and_two_pow_sub_one_eq_mod, pow_one]
      rw [hbit]
      by_cases hodd : e % 2 = 1
      · have hbe : Nat.beq (e % 2) 1 = true := Nat.beq_eq.mpr hodd
        rw [hbe]; simp only [ite_true]
        have hcL' : (mulLo128 cL bL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (xc + xb) :=
          mulLo128_lt hcL hbL.le (Or.inr hbL)
        have hcH' : Real.exp (xc + xb) < (mulHi128 cH bH : ℝ) / ((2 ^ 128 : ℕ) : ℝ) :=
          mulHi128_gt hcH hbH.le (Or.inr hbH)
        have hres := ih (mulLo128 bL bL) (mulHi128 bH bH) (mulLo128 cL bL) (mulHi128 cH bH)
          (e / 2) (2 * xb) (xc + xb) hdiv_lt hb2L hb2H hcL'.le hcH'.le (Or.inr ⟨hcL', hcH'⟩)
        have heq : (xc + xb) + ((e / 2 : ℕ) : ℝ) * (2 * xb) = xc + (e : ℝ) * xb := by
          have : (e : ℝ) = 2 * ((e / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show e = 2 * (e / 2) + 1 by omega)
          rw [this]; ring
        rwa [heq] at hres
      · have hev : e % 2 = 0 := by omega
        have hbe : Nat.beq (e % 2) 1 = false := by rw [hev]; rfl
        rw [hbe]; simp only [Bool.false_eq_true, ite_false]
        have hpos2 : 0 < e / 2 := by omega
        have hres := ih (mulLo128 bL bL) (mulHi128 bH bH) cL cH
          (e / 2) (2 * xb) xc hdiv_lt hb2L hb2H hcL hcH (Or.inl hpos2)
        have heq : xc + ((e / 2 : ℕ) : ℝ) * (2 * xb) = xc + (e : ℝ) * xb := by
          have : (e : ℝ) = 2 * ((e / 2 : ℕ) : ℝ) := by exact_mod_cast (show e = 2 * (e / 2) by omega)
          rw [this]; ring
        rwa [heq] at hres

theorem powLHFast_bounds {uL uH e : ℕ} {x : ℝ} (he0 : 0 < e) (he32 : e < 2 ^ 32)
    (hL : (uL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp x)
    (hH : Real.exp x < (uH : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) :
    ((powLHFast uL uH e).1 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp ((e : ℝ) * x) ∧
    Real.exp ((e : ℝ) * x) < ((powLHFast uL uH e).2 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
  have h := powLHFastGo_bounds 32 uL uH scale128 scale128 e x 0 he32 hL hH
    (by unfold scale128; norm_num) (by unfold scale128; norm_num) (Or.inl he0)
  simpa [powLHFast] using h

noncomputable def stepPair (rl : ℕ) : ℕ × ℕ :=
  powLHFast unitLo unitHi (Nat.shiftLeft 1 (Nat.sub 18 rl))

theorem stepPair_bounds {rl : ℕ} (hrl : rl ≤ 18) :
    ((stepPair rl).1 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (1 / ((2 ^ rl : ℕ) : ℝ)) ∧
    Real.exp (1 / ((2 ^ rl : ℕ) : ℝ)) < ((stepPair rl).2 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
  have hsh : Nat.shiftLeft 1 (Nat.sub 18 rl) = 2 ^ (18 - rl) := by
    change 1 <<< (18 - rl) = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hpos : 0 < 2 ^ (18 - rl) := Nat.pow_pos (by decide : 0 < 2)
  have hlt : 2 ^ (18 - rl) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have h := powLHFast_bounds (uL := unitLo) (uH := unitHi) (e := 2 ^ (18 - rl)) (x := 1 / 262144)
    hpos hlt unit_bounds.1 unit_bounds.2
  have hexp : ((2 ^ (18 - rl) : ℕ) : ℝ) * (1 / 262144 : ℝ) = 1 / ((2 ^ rl : ℕ) : ℝ) := by
    have h2 : ((2 ^ (18 - rl) : ℕ) : ℝ) * ((2 ^ rl : ℕ) : ℝ) = 262144 := by
      rw [← Nat.cast_mul, ← pow_add, show 18 - rl + rl = 18 by omega]; norm_num
    have hne : ((2 ^ rl : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]; linarith
  unfold stepPair; rw [hsh]; rw [hexp] at h; exact h

/-! ### 512-Edge SIMD Tile (`320`-bit lanes) -/

noncomputable def mkTile320Go (uL uH : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _, cL, cH, accL, accH => (accL, accH, cL, cH)
  | n + 1, k, cL, cH, accL, accH =>
    forceNat (Nat.add accL (Nat.shiftLeft cL (Nat.mul 320 k))) fun accL' =>
    forceNat (Nat.add accH (Nat.shiftLeft cH (Nat.mul 320 k))) fun accH' =>
    forceNat (mulLo128 cL uL) fun cL' =>
    forceNat (mulHi128 cH uH) fun cH' =>
    forceNat (Nat.add k 1) fun k' =>
      mkTile320Go uL uH n k' cL' cH' accL' accH'

noncomputable def mkTile320 (uL uH : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  mkTile320Go uL uH 512 0 scale128 scale128 0 0

theorem mulHi128_ge_left {a b : ℕ} (hb : scale128 ≤ b) : a ≤ mulHi128 a b := by
  unfold mulHi128
  change a ≤ (a * b + (scale128 - 1)) >>> 128
  rw [Nat.shiftRight_eq_div_pow]
  have h1 : a * 2 ^ 128 ≤ a * b + (scale128 - 1) := by
    have : a * 2 ^ 128 ≤ a * b := Nat.mul_le_mul_left a (by unfold scale128 at hb; exact hb)
    omega
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ 128)).mpr h1

theorem mkTile320Go_spec (uL uH : ℕ) {x : ℝ}
    (huL : (uL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp x)
    (huH : Real.exp x < (uH : ℝ) / ((2 ^ 128 : ℕ) : ℝ))
    (huH_ge : scale128 ≤ uH) :
    ∀ (n k cL cH accL accH : ℕ) (mL mH : ℕ → ℕ),
      accL = packW 320 k mL →
      accH = packW 320 k mH →
      (∀ i < k, (mL i : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp ((i : ℝ) * x) ∧
                Real.exp ((i : ℝ) * x) ≤ (mH i : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧ mL i ≤ mH i ∧ mH i ≤ cH) →
      (cL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * x) →
      Real.exp ((k : ℝ) * x) ≤ (cH : ℝ) / ((2 ^ 128 : ℕ) : ℝ) →
      cL ≤ cH →
      let res := mkTile320Go uL uH n k cL cH accL accH
      ∃ mL' mH' : ℕ → ℕ,
        res.1 = packW 320 (k + n) mL' ∧
        res.2.1 = packW 320 (k + n) mH' ∧
        (∀ i < k + n, (mL' i : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp ((i : ℝ) * x) ∧
                      Real.exp ((i : ℝ) * x) ≤ (mH' i : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧
                      mL' i ≤ mH' i ∧ mH' i ≤ res.2.2.2) ∧
        (res.2.2.1 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp (((k + n : ℕ) : ℝ) * x) ∧
        Real.exp (((k + n : ℕ) : ℝ) * x) ≤ (res.2.2.2 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧
        res.2.2.1 ≤ res.2.2.2 := by
  intro n
  induction n with
  | zero =>
    intro k cL cH accL accH mL mH haL haH hm hcL hcH hle
    exact ⟨mL, mH, haL, haH, hm, hcL, hcH, hle⟩
  | succ r ih =>
    intro k cL cH accL accH mL mH haL haH hm hcL hcH hle
    unfold mkTile320Go; simp only [forceNat_eq]
    let mL1 : ℕ → ℕ := fun i => if i < k then mL i else cL
    let mH1 : ℕ → ℕ := fun i => if i < k then mH i else cH
    have haL1 : Nat.add accL (Nat.shiftLeft cL (Nat.mul 320 k)) = packW 320 (k + 1) mL1 := by
      rw [haL]; unfold packW; rw [Finset.sum_range_succ]
      have h1 : (∑ i ∈ Finset.range k, mL i * (2 ^ 320) ^ i) = ∑ i ∈ Finset.range k, mL1 i * (2 ^ 320) ^ i :=
        Finset.sum_congr rfl fun i hi => by dsimp only [mL1]; simp [Finset.mem_range.mp hi]
      rw [h1]; dsimp only [mL1]; simp only [lt_irrefl, ite_false]
      change _ + (cL <<< (320 * k)) = _; rw [Nat.shiftLeft_eq, pow_mul]
    have haH1 : Nat.add accH (Nat.shiftLeft cH (Nat.mul 320 k)) = packW 320 (k + 1) mH1 := by
      rw [haH]; unfold packW; rw [Finset.sum_range_succ]
      have h1 : (∑ i ∈ Finset.range k, mH i * (2 ^ 320) ^ i) = ∑ i ∈ Finset.range k, mH1 i * (2 ^ 320) ^ i :=
        Finset.sum_congr rfl fun i hi => by dsimp only [mH1]; simp [Finset.mem_range.mp hi]
      rw [h1]; dsimp only [mH1]; simp only [lt_irrefl, ite_false]
      change _ + (cH <<< (320 * k)) = _; rw [Nat.shiftLeft_eq, pow_mul]
    have hstepH : cH ≤ mulHi128 cH uH := mulHi128_ge_left huH_ge
    have hm1 : ∀ i < k + 1, (mL1 i : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp ((i : ℝ) * x) ∧
        Real.exp ((i : ℝ) * x) ≤ (mH1 i : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧ mL1 i ≤ mH1 i ∧ mH1 i ≤ mulHi128 cH uH := by
      intro i hi
      by_cases hik : i < k
      · dsimp only [mL1, mH1]; simp only [hik, ite_true]
        obtain ⟨a1, a2, a3, a4⟩ := hm i hik
        exact ⟨a1, a2, a3, a4.trans hstepH⟩
      · have hik' : i = k := by omega
        subst hik'; dsimp only [mL1, mH1]; simp only [lt_irrefl, ite_false]
        exact ⟨hcL, hcH, hle, hstepH⟩
    have hcL1 : (mulLo128 cL uL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((k + 1 : ℕ) : ℝ) * x) := by
      have : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
      rw [this]; exact mulLo128_lt hcL huL.le (Or.inr huL)
    have hcH1 : Real.exp (((k + 1 : ℕ) : ℝ) * x) < (mulHi128 cH uH : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
      rw [this]; exact mulHi128_gt hcH huH.le (Or.inr huH)
    have hle1 : mulLo128 cL uL ≤ mulHi128 cH uH := by
      have h2pos : (0 : ℝ) < ((2 ^ 128 : ℕ) : ℝ) := by positivity
      have hltR : (mulLo128 cL uL : ℝ) < (mulHi128 cH uH : ℝ) := by
        have := lt_trans hcL1 hcH1
        rwa [div_lt_div_iff_of_pos_right h2pos] at this
      exact_mod_cast hltR.le
    have hres := ih (k + 1) (mulLo128 cL uL) (mulHi128 cH uH) _ _ mL1 mH1 haL1 haH1 hm1 hcL1.le hcH1.le hle1
    rwa [show k + 1 + r = k + (r + 1) by omega] at hres

theorem mkTile320_spec {rl : ℕ} (hrl : rl ≤ 18) :
    let sp := stepPair rl
    let t := mkTile320 sp.1 sp.2
    ∃ mL mH : ℕ → ℕ,
      t.1 = packW 320 512 mL ∧
      t.2.1 = packW 320 512 mH ∧
      (∀ i < 512, (mL i : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp ((i : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
                  Real.exp ((i : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ≤ (mH i : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧
                  mL i ≤ mH i ∧ mH i ≤ t.2.2.2) ∧
      (t.2.2.1 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp ((512 : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
      Real.exp ((512 : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ≤ (t.2.2.2 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
  set sp := stepPair rl
  have hsp : (sp.1 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (1 / ((2 ^ rl : ℕ) : ℝ)) ∧
      Real.exp (1 / ((2 ^ rl : ℕ) : ℝ)) < (sp.2 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := stepPair_bounds hrl
  have hge : scale128 ≤ sp.2 := by
    have h1 : (1 : ℝ) < Real.exp (1 / ((2 ^ rl : ℕ) : ℝ)) := by
      rw [Real.one_lt_exp_iff]; positivity
    have h2 : (1 : ℝ) < (sp.2 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := lt_trans h1 hsp.2
    have h2pos : (0 : ℝ) < ((2 ^ 128 : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ h2pos, one_mul] at h2
    unfold scale128; exact_mod_cast h2.le
  have h0 := mkTile320Go_spec sp.1 sp.2 hsp.1 hsp.2 hge
    512 0 scale128 scale128 0 0 (fun _ => 0) (fun _ => 0)
    (by simp [packW]) (by simp [packW]) (fun _ h => by omega)
    (by unfold scale128; rw [div_self (by positivity : ((2 ^ 128 : ℕ) : ℝ) ≠ 0)]; simp)
    (by unfold scale128; rw [div_self (by positivity : ((2 ^ 128 : ℕ) : ℝ) ≠ 0)]; simp) le_rfl
  dsimp only at h0 ⊢
  unfold mkTile320
  rcases h0 with ⟨mL, mH, h1, h2, hm, hsL, hsH, _⟩
  rw [Nat.zero_add] at h1 h2 hm hsL hsH
  refine ⟨mL, mH, h1, h2, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hL, hH, hle, htop⟩ := hm i hi
    have hdiv : (i : ℝ) * (1 / ((2 ^ rl : ℕ) : ℝ)) = (i : ℝ) / ((2 ^ rl : ℕ) : ℝ) := by ring
    rw [hdiv] at hL hH
    exact ⟨hL, hH, hle, htop⟩
  · rwa [one_div, ← div_eq_mul_inv] at hsL
  · rwa [one_div, ← div_eq_mul_inv] at hsH


/-! ### Evaluating a 512-Edge Tile & Wheel-6 Slot Mapping -/

noncomputable def logBin (R n : ℕ) : ℕ := ⌊(R : ℝ) * Real.log (n : ℝ)⌋₊

def slotOf (E : ℕ) : ℕ := 2 * (E / 6) + (if 2 ≤ E % 6 then 1 else 0)

theorem val6_lt_iff_slotOf (m E : ℕ) : val6 0 m < E ↔ m < slotOf E := by
  unfold val6 slotOf; split_ifs <;> omega

theorem slotOf_mono {a b : ℕ} (h : a ≤ b) : slotOf a ≤ slotOf b := by
  unfold slotOf; split_ifs <;> omega

theorem logBin_eq_iff {R b n E0 E1 : ℕ} (hR : 0 < R) (hn : 1 ≤ n)
    (h0a : ((E0 - 1 : ℕ) : ℝ) < Real.exp ((b : ℝ) / (R : ℝ)))
    (h0b : Real.exp ((b : ℝ) / (R : ℝ)) < (E0 : ℝ))
    (h1a : ((E1 - 1 : ℕ) : ℝ) < Real.exp (((b + 1 : ℕ) : ℝ) / (R : ℝ)))
    (h1b : Real.exp (((b + 1 : ℕ) : ℝ) / (R : ℝ)) < (E1 : ℝ)) :
    logBin R n = b ↔ E0 ≤ n ∧ n < E1 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hE0_pos : 1 ≤ E0 := by
    by_contra h
    have h0 : E0 = 0 := by omega
    subst h0; simp at h0b; linarith [Real.exp_pos ((b : ℝ) / (R : ℝ))]
  have hE1_pos : 1 ≤ E1 := by
    by_contra h
    have h0 : E1 = 0 := by omega
    subst h0; simp at h1b; linarith [Real.exp_pos (((b : ℝ) + 1) / (R : ℝ))]
  have hlog_ge : E0 ≤ n ↔ (b : ℝ) ≤ (R : ℝ) * Real.log (n : ℝ) := by
    constructor
    · intro hle
      have h1 : Real.exp ((b : ℝ) / (R : ℝ)) < (n : ℝ) := lt_of_lt_of_le h0b (by exact_mod_cast hle)
      have h2 : (b : ℝ) / (R : ℝ) < Real.log (n : ℝ) := by
        rw [← Real.exp_lt_exp, Real.exp_log hnR]; exact h1
      rw [div_lt_iff₀ hRpos] at h2; linarith
    · intro hle
      have h1 : Real.exp ((b : ℝ) / (R : ℝ)) ≤ (n : ℝ) := by
        rw [← Real.exp_log hnR]; apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ hRpos]; linarith
      have h2 : ((E0 - 1 : ℕ) : ℝ) < (n : ℝ) := lt_of_lt_of_le h0a h1
      have h3 : E0 - 1 < n := by exact_mod_cast h2
      omega
  have hlog_lt : n < E1 ↔ (R : ℝ) * Real.log (n : ℝ) < ((b + 1 : ℕ) : ℝ) := by
    constructor
    · intro hlt
      have hle : n ≤ E1 - 1 := by omega
      have h1 : (n : ℝ) < Real.exp (((b + 1 : ℕ) : ℝ) / (R : ℝ)) := lt_of_le_of_lt (by exact_mod_cast hle) h1a
      have h2 : Real.log (n : ℝ) < ((b + 1 : ℕ) : ℝ) / (R : ℝ) := by
        rw [← Real.exp_lt_exp, Real.exp_log hnR]; exact h1
      rw [lt_div_iff₀ hRpos] at h2; linarith
    · intro hlt
      have h1 : (n : ℝ) < Real.exp (((b + 1 : ℕ) : ℝ) / (R : ℝ)) := by
        rw [← Real.exp_log hnR]; apply Real.exp_lt_exp.mpr
        rw [lt_div_iff₀ hRpos]; linarith
      have h2 : (n : ℝ) < (E1 : ℝ) := lt_trans h1 h1b
      exact_mod_cast h2
  rw [hlog_ge, hlog_lt]
  unfold logBin
  have hnn : 0 ≤ (R : ℝ) * Real.log (n : ℝ) := mul_nonneg hRpos.le (Real.log_nonneg (by exact_mod_cast hn))
  rw [Nat.floor_eq_iff hnn]
  push_cast; rfl

noncomputable def evalTile320 (M_L M_H pad256 mask64 ones320 cL cH : ℕ) : Option ℕ :=
  if Nat.blt cH (Nat.shiftLeft 1 156) then
    forceNat (Nat.land (Nat.shiftRight (Nat.mul cL M_L) 256) mask64) fun A =>
    forceNat (Nat.land (Nat.shiftRight (Nat.add (Nat.mul cH M_H) pad256) 256) mask64) fun B =>
      if Nat.beq B (Nat.add A ones320) then some B else none
  else none

theorem evalTile320_sound {rl j0 cL cH B stepH : ℕ} {mL mH : ℕ → ℕ}
    (hstepH : stepH < 2 ^ 130)
    (hm : ∀ k < 512, (mL k : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
                      Real.exp ((k : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ≤ (mH k : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧
                      mL k ≤ mH k ∧ mH k ≤ stepH)
    (hcL : (cL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp ((j0 : ℝ) / ((2 ^ rl : ℕ) : ℝ)))
    (hcH : Real.exp ((j0 : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH : ℝ) / ((2 ^ 128 : ℕ) : ℝ))
    (hc_le : cL ≤ cH)
    (hok : evalTile320 (packW 320 512 mL) (packW 320 512 mH)
      (repK 9 (allBits 256) 320) (repK 9 (allBits 64) 320) (repK 9 1 320) cL cH = some B) :
    ∃ E : ℕ → ℕ,
      B = packW 320 512 E ∧
      (∀ k < 512, E k < 2 ^ 64 ∧
        ((E k - 1 : ℕ) : ℝ) < Real.exp (((j0 + k : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
        Real.exp (((j0 + k : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (E k : ℝ)) := by
  unfold evalTile320 at hok; simp only [forceNat_eq] at hok
  cases hlt : Nat.blt cH (Nat.shiftLeft 1 156) with
  | false => rw [hlt] at hok; simp at hok
  | true =>
    rw [hlt] at hok; simp only [ite_true] at hok
    have hcH_lt : cH < 2 ^ 156 := by
      have := Nat.blt_eq.mp hlt
      rwa [show Nat.shiftLeft 1 156 = 2 ^ 156 by change 1 <<< 156 = _; rw [Nat.shiftLeft_eq, Nat.one_mul]] at this
    have hprodH_lt : ∀ k < 512, cH * mH k + (2 ^ 256 - 1) < 2 ^ 320 := fun k hk => by
      have hm1 := (hm k hk).2.2.2
      have h1 : cH * mH k < 2 ^ 156 * 2 ^ 130 := Nat.mul_lt_mul'' hcH_lt (lt_of_le_of_lt hm1 hstepH)
      have h2 : 2 ^ 156 * 2 ^ 130 + 2 ^ 256 < 2 ^ 320 := by decide
      omega
    have hprodL_lt : ∀ k < 512, cL * mL k < 2 ^ 320 := fun k hk => by
      have hm1 := (hm k hk).2.2.1
      have hle : cL * mL k ≤ cH * mH k := Nat.mul_le_mul hc_le hm1
      have := hprodH_lt k hk; omega
    have hmulL : Nat.mul cL (packW 320 512 mL) = packW 320 512 (fun k => cL * mL k) := by
      change cL * packW 320 512 mL = _; unfold packW; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hmulH : Nat.mul cH (packW 320 512 mH) = packW 320 512 (fun k => cH * mH k) := by
      change cH * packW 320 512 mH = _; unfold packW; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hpad_pack : repK 9 (allBits 256) 320 = packW 320 512 (fun _ => 2 ^ 256 - 1) := by
      have h1 := repK_and_allBits_eq_packW (d := 9) (w := 320) (L := 512) (v := 2 ^ 256 - 1)
        (by decide) (by decide) (by decide)
      have hlt_rep : repK 9 (2 ^ 256 - 1) 320 < 2 ^ (320 * 512) := by
        apply lt_pow_two_of_testBit_eq_false; intro i hi
        cases hb : (repK 9 (2 ^ 256 - 1) 320).testBit i with
        | false => rfl
        | true =>
          obtain ⟨t, ht, hle, hbit⟩ := (testBit_repK 9 _ 320 i).mp hb
          have hge : 256 ≤ i - 320 * t := by
            have : t < 512 := by simpa using ht
            omega
          have hlt256 : 2 ^ 256 - 1 < 2 ^ 256 := Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide : 0 < 1)
          have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt256
            (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
          rw [hf] at hbit; exact Bool.noConfusion hbit
      rw [allBits_eq, ← h1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_rep]
    have hones_pack : repK 9 1 320 = packW 320 512 (fun _ => 1) := by
      have h1 := repK_and_allBits_eq_packW (d := 9) (w := 320) (L := 512) (v := 1)
        (by decide) (by decide) (by decide)
      have hlt_rep : repK 9 1 320 < 2 ^ (320 * 512) := by
        apply lt_pow_two_of_testBit_eq_false; intro i hi
        cases hb : (repK 9 1 320).testBit i with
        | false => rfl
        | true =>
          obtain ⟨t, ht, hle, hbit⟩ := (testBit_repK 9 1 320 i).mp hb
          have ht' : t < 512 := by simpa using ht
          have hge : 1 ≤ i - 320 * t := by omega
          have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
          rw [hf] at hbit; exact Bool.noConfusion hbit
      rw [← h1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_rep]
    have hA_eq : Nat.land (Nat.shiftRight (Nat.mul cL (packW 320 512 mL)) 256) (repK 9 (allBits 64) 320) =
        packW 320 512 (fun k => (cL * mL k) >>> 256) := by
      rw [hmulL, allBits_eq]
      change ((packW 320 512 (fun k => cL * mL k) >>> 256) &&& repK 9 (2 ^ 64 - 1) 320) = _
      rw [packW_shiftRight_and_repK_eq (by decide) (by decide) (by decide) hprodL_lt]
      unfold packW; refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hlt64 : (cL * mL k) >>> 256 < 2 ^ 64 := by
        rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
        have := hprodL_lt k hk'; rwa [show 2 ^ 256 * 2 ^ 64 = 2 ^ 320 by rw [← pow_add]]
      dsimp only; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt64]
    have hB_eq : Nat.land (Nat.shiftRight (Nat.add (Nat.mul cH (packW 320 512 mH)) (repK 9 (allBits 256) 320)) 256)
        (repK 9 (allBits 64) 320) = packW 320 512 (fun k => (cH * mH k + (2 ^ 256 - 1)) >>> 256) := by
      rw [hmulH, hpad_pack, allBits_eq]
      change (((packW 320 512 (fun k => cH * mH k) + packW 320 512 (fun _ => 2 ^ 256 - 1)) >>> 256) &&& repK 9 (2 ^ 64 - 1) 320) = _
      rw [packW_add, packW_shiftRight_and_repK_eq (by decide) (by decide) (by decide) hprodH_lt]
      unfold packW; refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hlt64 : (cH * mH k + (2 ^ 256 - 1)) >>> 256 < 2 ^ 64 := by
        rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
        have := hprodH_lt k hk'; rwa [show 2 ^ 256 * 2 ^ 64 = 2 ^ 320 by rw [← pow_add]]
      dsimp only; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt64]
    rw [hA_eq, hB_eq, hones_pack] at hok
    cases hbeq : Nat.beq (packW 320 512 fun k => (cH * mH k + (2 ^ 256 - 1)) >>> 256)
        (Nat.add (packW 320 512 fun k => (cL * mL k) >>> 256) (packW 320 512 fun _ => 1)) with
    | false => rw [hbeq] at hok; simp at hok
    | true =>
      rw [hbeq] at hok; simp only [ite_true, Option.some.injEq] at hok
      have heq_pack := Nat.eq_of_beq_eq_true hbeq
      change _ = packW 320 512 (fun k => (cL * mL k) >>> 256) + packW 320 512 (fun _ => 1) at heq_pack
      rw [packW_add] at heq_pack
      refine ⟨fun k => (cH * mH k + (2 ^ 256 - 1)) >>> 256, hok.symm, fun k hk => ?_⟩
      have hlt_a : ∀ j < 512, ((cL * mL j) >>> 256) + 1 < 2 ^ 320 := fun j hj => by
        have h1 := hprodL_lt j hj
        have h2 : (cL * mL j) >>> 256 < 2 ^ 64 := by
          rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
          rwa [show 2 ^ 256 * 2 ^ 64 = 2 ^ 320 by rw [← pow_add]]
        have h3 : 2 ^ 64 + 1 < 2 ^ 320 := by decide
        omega
      have hlt_b : ∀ j < 512, (cH * mH j + (2 ^ 256 - 1)) >>> 256 < 2 ^ 320 := fun j hj => by
        have h1 := hprodH_lt j hj
        have h2 : (cH * mH j + (2 ^ 256 - 1)) >>> 256 < 2 ^ 64 := by
          rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
          rwa [show 2 ^ 256 * 2 ^ 64 = 2 ^ 320 by rw [← pow_add]]
        have h3 : 2 ^ 64 < 2 ^ 320 := by decide
        omega
      have hlane : (cH * mH k + (2 ^ 256 - 1)) >>> 256 = ((cL * mL k) >>> 256) + 1 := by
        have hg1 := packW_get (w := 320) (L := 512) hk hlt_b
        have hg2 := packW_get (w := 320) (L := 512) hk hlt_a
        rw [heq_pack] at hg1; exact hg1.symm.trans hg2
      have hlt64 : (cH * mH k + (2 ^ 256 - 1)) >>> 256 < 2 ^ 64 := by
        rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
        have := hprodH_lt k hk; rwa [show 2 ^ 256 * 2 ^ 64 = 2 ^ 320 by rw [← pow_add]]
      refine ⟨hlt64, ?_, ?_⟩
      · dsimp only; rw [hlane, Nat.add_sub_cancel]
        have h2pos : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
        have hfl : (((cL * mL k) >>> 256 : ℕ) : ℝ) ≤ ((cL * mL k : ℕ) : ℝ) / ((2 ^ 256 : ℕ) : ℝ) := by
          rw [Nat.shiftRight_eq_div_pow]; exact (castDivBounds _ _ (by positivity)).1
        have hmul_lt : ((cL : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) * ((mL k : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) <
            Real.exp ((j0 : ℝ) / ((2 ^ rl : ℕ) : ℝ)) * Real.exp ((k : ℝ) / ((2 ^ rl : ℕ) : ℝ)) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hm k hk).1 (by positivity))
            (mul_lt_mul_of_pos_right hcL (Real.exp_pos _))
        have hre : ((cL * mL k : ℕ) : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = ((cL : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) * ((mL k : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) := by
          rw [show (2 ^ 256 : ℕ) = 2 ^ 128 * 2 ^ 128 by rw [← pow_add], Nat.cast_mul, Nat.cast_mul]; ring
        have hexp : Real.exp ((j0 : ℝ) / ((2 ^ rl : ℕ) : ℝ)) * Real.exp ((k : ℝ) / ((2 ^ rl : ℕ) : ℝ)) =
            Real.exp (((j0 + k : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) := by
          rw [← Real.exp_add, ← add_div, Nat.cast_add]
        linarith
      · dsimp only; have h2pos : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
        have hce : ((cH * mH k : ℕ) : ℝ) / ((2 ^ 256 : ℕ) : ℝ) ≤ (((cH * mH k + (2 ^ 256 - 1)) >>> 256 : ℕ) : ℝ) := by
          rw [Nat.shiftRight_eq_div_pow, div_le_iff₀ h2pos]
          have h1 : cH * mH k ≤ ((cH * mH k + (2 ^ 256 - 1)) / 2 ^ 256) * 2 ^ 256 := by
            have hdm := Nat.div_add_mod (cH * mH k + (2 ^ 256 - 1)) (2 ^ 256)
            have hml := Nat.mod_lt (cH * mH k + (2 ^ 256 - 1)) (by positivity : 0 < 2 ^ 256)
            omega
          exact_mod_cast h1
        have hmul_lt : Real.exp ((j0 : ℝ) / ((2 ^ rl : ℕ) : ℝ)) * Real.exp ((k : ℝ) / ((2 ^ rl : ℕ) : ℝ)) <
            ((cH : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) * ((mH k : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right hcH (Real.exp_pos _))
            (mul_le_mul_of_nonneg_left (hm k hk).2.1 (by positivity))
        have hre : ((cH * mH k : ℕ) : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = ((cH : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) * ((mH k : ℝ) / ((2 ^ 128 : ℕ) : ℝ)) := by
          rw [show (2 ^ 256 : ℕ) = 2 ^ 128 * 2 ^ 128 by rw [← pow_add], Nat.cast_mul, Nat.cast_mul]; ring
        have hexp : Real.exp ((j0 : ℝ) / ((2 ^ rl : ℕ) : ℝ)) * Real.exp ((k : ℝ) / ((2 ^ rl : ℕ) : ℝ)) =
            Real.exp (((j0 + k : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) := by
          rw [← Real.exp_add, ← add_div, Nat.cast_add]
        linarith

/-! ### Part 2: 57-Block Rough Sieve Bitmask & Chunked `1 -> 8` Bit Spread -/

noncomputable def buildRoughRange (ps : List (ℕ × ℕ)) (maskAll : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, t0 => blockSurv (Nat.mul 524288 t0) ps maskAll
  | n + 2, t0 =>
    let half := Nat.div (n + 2) 2
    forceNat (buildRoughRange ps maskAll half t0) fun rL =>
    forceNat (buildRoughRange ps maskAll (Nat.sub (n + 2) half) (Nat.add t0 half)) fun rR =>
      Nat.add rL (Nat.shiftLeft rR (Nat.mul blockLen half))
termination_by n _ => n
decreasing_by
  · change (n + 2) / 2 < n + 2; omega
  · change (n + 2) - (n + 2) / 2 < n + 2; omega

theorem buildRoughRange_lt (ps : List (ℕ × ℕ)) :
    ∀ n t0, buildRoughRange ps (allBits blockLen) n t0 < 2 ^ (n * blockLen) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t0
    match n with
    | 0 => simp [buildRoughRange]
    | 1 =>
      simp only [buildRoughRange, Nat.one_mul]
      unfold blockSurv
      rw [forceNat_eq, allBits_eq]
      have hxor : ∀ a b, a < 2 ^ blockLen → b < 2 ^ blockLen → (a ^^^ b) < 2 ^ blockLen := fun a b ha hb => by
        apply lt_pow_two_of_testBit_eq_false; intro i hi
        rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))]; rfl
      exact hxor _ _ (by change (_ &&& (2 ^ blockLen - 1)) < _; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity))
        (Nat.sub_lt (by positivity) (by decide))
    | k + 2 =>
      unfold buildRoughRange; simp only [forceNat_eq]
      set half := (k + 2) / 2
      have hL := ih half (by omega) t0
      have hR := ih (k + 2 - half) (by omega) (t0 + half)
      change buildRoughRange ps (allBits blockLen) half t0 +
        (buildRoughRange ps (allBits blockLen) (k + 2 - half) (t0 + half) <<< (blockLen * half)) < _
      rw [Nat.shiftLeft_eq]
      have h1 : buildRoughRange ps (allBits blockLen) half t0 +
          buildRoughRange ps (allBits blockLen) (k + 2 - half) (t0 + half) * 2 ^ (blockLen * half) <
          2 ^ (blockLen * half) + (2 ^ ((k + 2 - half) * blockLen) - 1) * 2 ^ (blockLen * half) := by
        have hRle : buildRoughRange ps (allBits blockLen) (k + 2 - half) (t0 + half) ≤ 2 ^ ((k + 2 - half) * blockLen) - 1 := by omega
        have := Nat.mul_le_mul_right (2 ^ (blockLen * half)) hRle
        rw [Nat.mul_comm half blockLen] at hL
        omega
      have h2 : 2 ^ (blockLen * half) + (2 ^ ((k + 2 - half) * blockLen) - 1) * 2 ^ (blockLen * half) =
          2 ^ ((k + 2) * blockLen) := by
        have hpos : 1 ≤ 2 ^ ((k + 2 - half) * blockLen) := Nat.one_le_pow _ _ (by decide)
        rw [Nat.sub_mul, Nat.one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ hpos), ← pow_add,
          Nat.mul_comm blockLen half, ← Nat.add_mul, show (k + 2 - half) + half = k + 2 by omega]
      omega

theorem buildRoughRange_testBit :
    ∀ n t0 m, m < n * blockLen →
      ((buildRoughRange (precomputeGroups blockLen grp562) (allBits blockLen) n t0).testBit m = true ↔
        cutoff < (val6 0 (t0 * blockLen + m)).minFac) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t0 m hm
    match n with
    | 0 => simp at hm
    | 1 =>
      simp only [buildRoughRange, Nat.one_mul] at hm ⊢
      rw [blockSurv_testBit hm, val6_base, show m + 2 * Nat.mul 524288 t0 = t0 * blockLen + m by
        change m + 2 * (524288 * t0) = t0 * 1048576 + m; ring]
    | k + 2 =>
      unfold buildRoughRange; simp only [forceNat_eq]
      set half := (k + 2) / 2
      have hL_lt := buildRoughRange_lt (precomputeGroups blockLen grp562) half t0
      have hsum : ∀ a b s, a < 2 ^ s → (a + (b <<< s)).testBit m =
          if m < s then a.testBit m else b.testBit (m - s) := fun a b s ha => by
        rw [Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ ha]
      change (buildRoughRange (precomputeGroups blockLen grp562) (allBits blockLen) half t0 +
        (buildRoughRange (precomputeGroups blockLen grp562) (allBits blockLen) (k + 2 - half) (t0 + half) <<< (blockLen * half))).testBit m = true ↔ _
      rw [hsum _ _ (blockLen * half) (by rwa [Nat.mul_comm])]
      by_cases hlt : m < blockLen * half
      · simp only [hlt, ite_true]
        exact ih half (by omega) t0 m (by rwa [Nat.mul_comm])
      · simp only [hlt, ite_false]
        have hm2 : m - blockLen * half < (k + 2 - half) * blockLen := by
          have : half * blockLen + (k + 2 - half) * blockLen = (k + 2) * blockLen := by
            rw [← Nat.add_mul, show half + (k + 2 - half) = k + 2 by omega]
          rw [Nat.mul_comm blockLen half] at hlt ⊢; omega
        rw [ih (k + 2 - half) (by omega) (t0 + half) (m - blockLen * half) hm2]
        have hidx : (t0 + half) * blockLen + (m - blockLen * half) = t0 * blockLen + m := by
          have : blockLen * half = half * blockLen := Nat.mul_comm _ _
          rw [Nat.add_mul]; omega
        rw [hidx]

noncomputable def buildRough57 (ps : List (ℕ × ℕ)) (maskAll : ℕ) : ℕ :=
  buildRoughRange ps maskAll 57 0

theorem buildRough57_testBit {m : ℕ} (hm : m < 57 * blockLen) :
    (buildRough57 (precomputeGroups blockLen grp562) (allBits blockLen)).testBit m = true ↔
      cutoff < (val6 0 m).minFac := by
  unfold buildRough57
  have h := buildRoughRange_testBit 57 0 m hm
  simpa using h











/-! ### Part 3A: Parameterized `resCountMulti` Leaf & `fTreeRcmP` (Zero `spreadList`!) -/

def splitMax : ℕ := 316244

theorem splitMax_sq_gt : upper < (splitMax + 1) * (splitMax + 1) := by decide

theorem tripleMax_le_splitMax : tripleMax ≤ splitMax := by decide


/-! ### Part 3A-Grp: Finite Abelian Group Descriptor `GrpDesc` (`C_{m1} × C_{m2} × C_{m3}`) -/

structure GrpDesc where
  q : ℕ
  phi : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  g1 : ℕ
  g2 : ℕ
  g3 : ℕ

def grpStr1 (G : GrpDesc) : ℕ := if G.m1 = 1 then 1 else 2 * G.m1 - 1
def grpStr2 (G : GrpDesc) : ℕ := if G.m2 = 1 then 1 else 2 * G.m2 - 1
def grpM (G : GrpDesc) : ℕ := grpStr1 G * grpStr2 G * G.m3

def grpC1 (G : GrpDesc) (j : ℕ) : ℕ := j % G.m1
def grpC2 (G : GrpDesc) (j : ℕ) : ℕ := (j / G.m1) % G.m2
def grpC3 (G : GrpDesc) (j : ℕ) : ℕ := j / (G.m1 * G.m2)

def grpRes (G : GrpDesc) (j : ℕ) : ℕ :=
  (G.g1 ^ grpC1 G j * G.g2 ^ grpC2 G j * G.g3 ^ grpC3 G j) % G.q

def grpKIdx (G : GrpDesc) (j : ℕ) : ℕ :=
  grpC1 G j + grpStr1 G * (grpC2 G j + grpStr2 G * grpC3 G j)

def grpAdd (G : GrpDesc) (j1 j2 : ℕ) : ℕ :=
  (grpC1 G j1 + grpC1 G j2) % G.m1 +
    G.m1 * ((grpC2 G j1 + grpC2 G j2) % G.m2 +
      G.m2 * ((grpC3 G j1 + grpC3 G j2) % G.m3))

def grpSub (G : GrpDesc) (j j2 : ℕ) : ℕ :=
  (grpC1 G j + G.m1 - grpC1 G j2) % G.m1 +
    G.m1 * ((grpC2 G j + G.m2 - grpC2 G j2) % G.m2 +
      G.m2 * ((grpC3 G j + G.m3 - grpC3 G j2) % G.m3))

def grpIsCanon (G : GrpDesc) (k : ℕ) : Bool :=
  let s1 := grpStr1 G
  let s2 := grpStr2 G
  Nat.blt (k % s1) G.m1 && Nat.blt ((k / s1) % s2) G.m2 && Nat.blt (k / (s1 * s2)) G.m3

def grpJOfK (G : GrpDesc) (k : ℕ) : ℕ :=
  let s1 := grpStr1 G
  let s2 := grpStr2 G
  (k % s1) + G.m1 * (((k / s1) % s2) + G.m2 * (k / (s1 * s2)))

def liftGrp (G : GrpDesc) (f : ℕ → ℕ → ℕ) (t k : ℕ) : ℕ :=
  if grpIsCanon G k then f t (grpJOfK G k) else 0

def natAny (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, i => f i || natAny f n (i + 1)

theorem natAny_iff (f : ℕ → Bool) : ∀ n i,
    natAny f n i = true ↔ ∃ k, i ≤ k ∧ k < i + n ∧ f k = true := by
  intro n; induction n with
  | zero => intro i; simp [natAny]; omega
  | succ n ih =>
    intro i; unfold natAny; rw [Bool.or_eq_true, ih (i + 1)]
    constructor
    · rintro (h | ⟨k, h1, h2, h3⟩)
      · exact ⟨i, le_rfl, by omega, h⟩
      · exact ⟨k, by omega, by omega, h3⟩
    · rintro ⟨k, h1, h2, h3⟩
      by_cases hk : k = i
      · left; exact hk ▸ h3
      · right; exact ⟨k, by omega, by omega, h3⟩

def GrpOK (G : GrpDesc) : Prop :=
  2 < G.q ∧ 0 < G.m1 ∧ 0 < G.m2 ∧ 0 < G.m3 ∧ G.phi = G.m1 * G.m2 * G.m3 ∧
  G.g1 ^ G.m1 % G.q = 1 ∧ G.g2 ^ G.m2 % G.q = 1 ∧ G.g3 ^ G.m3 % G.q = 1

theorem grpStr1_ge {G : GrpDesc} (h : GrpOK G) : G.m1 ≤ grpStr1 G ∧ 0 < grpStr1 G := by
  have := h.2.1; unfold grpStr1; split_ifs <;> omega

theorem grpStr2_ge {G : GrpDesc} (h : GrpOK G) : G.m2 ≤ grpStr2 G ∧ 0 < grpStr2 G := by
  have := h.2.2.1; unfold grpStr2; split_ifs <;> omega

theorem grpM_pos {G : GrpDesc} (h : GrpOK G) : 0 < grpM G := by
  have h1 := (grpStr1_ge h).2; have h2 := (grpStr2_ge h).2; have h3 := h.2.2.2.1
  unfold grpM; positivity

theorem grpPhi_pos {G : GrpDesc} (h : GrpOK G) : 0 < G.phi := by
  have h1 := h.2.1; have h2 := h.2.2.1; have h3 := h.2.2.2.1; rw [h.2.2.2.2.1]; positivity

theorem grpC_bounds {G : GrpDesc} (h : GrpOK G) {j : ℕ} (hj : j < G.phi) :
    grpC1 G j < G.m1 ∧ grpC2 G j < G.m2 ∧ grpC3 G j < G.m3 ∧
    j = grpC1 G j + G.m1 * (grpC2 G j + G.m2 * grpC3 G j) := by
  have hm1 := h.2.1; have hm2 := h.2.2.1; have hm3 := h.2.2.2.1
  have hphi := h.2.2.2.2.1
  refine ⟨Nat.mod_lt _ hm1, Nat.mod_lt _ hm2, ?_, ?_⟩
  · unfold grpC3; apply Nat.div_lt_of_lt_mul; rw [hphi] at hj; exact hj
  · unfold grpC1 grpC2 grpC3
    have d1 := Nat.div_add_mod j G.m1
    have d2 := Nat.div_add_mod (j / G.m1) G.m2
    rw [Nat.div_div_eq_div_mul] at d2
    have hmul : G.m1 * (G.m2 * (j / (G.m1 * G.m2)) + (j / G.m1) % G.m2) = G.m1 * (j / G.m1) := by
      rw [d2]
    linarith

theorem grp_coords_of_pack {a b c m1 m2 : ℕ} (ha : a < m1) (hb : b < m2) :
    (a + m1 * (b + m2 * c)) % m1 = a ∧
    ((a + m1 * (b + m2 * c)) / m1) % m2 = b ∧
    (a + m1 * (b + m2 * c)) / (m1 * m2) = c := by
  have hm1 : 0 < m1 := by omega
  have hm2 : 0 < m2 := by omega
  have h1 : (a + m1 * (b + m2 * c)) % m1 = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (a + m1 * (b + m2 * c)) / m1 = b + m2 * c := by
    rw [Nat.add_mul_div_left _ _ hm1, Nat.div_eq_of_lt ha, Nat.zero_add]
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · rw [← Nat.div_div_eq_div_mul, h2, Nat.add_mul_div_left _ _ hm2, Nat.div_eq_of_lt hb, Nat.zero_add]

theorem grpKIdx_coords {G : GrpDesc} (h : GrpOK G) {j : ℕ} (hj : j < G.phi) :
    grpKIdx G j % grpStr1 G = grpC1 G j ∧
    (grpKIdx G j / grpStr1 G) % grpStr2 G = grpC2 G j ∧
    grpKIdx G j / (grpStr1 G * grpStr2 G) = grpC3 G j := by
  obtain ⟨hc1, hc2, _, _⟩ := grpC_bounds h hj
  have hs1 := (grpStr1_ge h).1; have hs2 := (grpStr2_ge h).1
  unfold grpKIdx
  exact grp_coords_of_pack (lt_of_lt_of_le hc1 hs1) (lt_of_lt_of_le hc2 hs2)

theorem grpKIdx_lt {G : GrpDesc} (h : GrpOK G) {j : ℕ} (hj : j < G.phi) :
    grpKIdx G j < grpM G := by
  obtain ⟨hc1, hc2, hc3, _⟩ := grpC_bounds h hj
  have hs1 := (grpStr1_ge h).1; have hs2 := (grpStr2_ge h).1
  unfold grpKIdx grpM
  set s1 := grpStr1 G; set s2 := grpStr2 G
  have h1 : grpC2 G j + s2 * grpC3 G j < s2 * G.m3 := by
    have hle : s2 * (grpC3 G j + 1) ≤ s2 * G.m3 := Nat.mul_le_mul_left s2 (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle; omega
  have h2 : grpC1 G j + s1 * (grpC2 G j + s2 * grpC3 G j) < s1 * (s2 * G.m3) := by
    have hle : s1 * (grpC2 G j + s2 * grpC3 G j + 1) ≤ s1 * (s2 * G.m3) := Nat.mul_le_mul_left s1 (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle; omega
  rwa [Nat.mul_assoc]

theorem grpIsCanon_grpKIdx {G : GrpDesc} (h : GrpOK G) {j : ℕ} (hj : j < G.phi) :
    grpIsCanon G (grpKIdx G j) = true := by
  obtain ⟨hc1, hc2, hc3, _⟩ := grpC_bounds h hj
  obtain ⟨k1, k2, k3⟩ := grpKIdx_coords h hj
  unfold grpIsCanon; dsimp only; rw [k1, k2, k3]
  simp only [Bool.and_eq_true, Nat.blt_eq]; exact ⟨⟨hc1, hc2⟩, hc3⟩

theorem grpJOfK_grpKIdx {G : GrpDesc} (h : GrpOK G) {j : ℕ} (hj : j < G.phi) :
    grpJOfK G (grpKIdx G j) = j := by
  obtain ⟨_, _, _, heq⟩ := grpC_bounds h hj
  obtain ⟨k1, k2, k3⟩ := grpKIdx_coords h hj
  unfold grpJOfK; dsimp only; rw [k1, k2, k3]; exact heq.symm

theorem grpKIdx_grpJOfK {G : GrpDesc} (h : GrpOK G) {k : ℕ} (hc : grpIsCanon G k = true) :
    grpKIdx G (grpJOfK G k) = k ∧ grpJOfK G k < G.phi := by
  unfold grpIsCanon at hc; dsimp only at hc
  simp only [Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  set s1 := grpStr1 G; set s2 := grpStr2 G
  have hs10 := (grpStr1_ge h).2; have hs20 := (grpStr2_ge h).2
  have hco := grp_coords_of_pack (a := k % s1) (b := (k / s1) % s2) (c := k / (s1 * s2)) h1 h2
  have hjlt : grpJOfK G k < G.phi := by
    unfold grpJOfK; dsimp only; rw [h.2.2.2.2.1]
    have ha : (k / s1) % s2 + G.m2 * (k / (s1 * s2)) < G.m2 * G.m3 := by
      have hle : G.m2 * (k / (s1 * s2) + 1) ≤ G.m2 * G.m3 := Nat.mul_le_mul_left G.m2 (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    have hb : k % s1 + G.m1 * ((k / s1) % s2 + G.m2 * (k / (s1 * s2))) < G.m1 * (G.m2 * G.m3) := by
      have hle : G.m1 * ((k / s1) % s2 + G.m2 * (k / (s1 * s2)) + 1) ≤ G.m1 * (G.m2 * G.m3) := Nat.mul_le_mul_left G.m1 (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    rwa [Nat.mul_assoc]
  refine ⟨?_, hjlt⟩
  unfold grpKIdx grpC1 grpC2 grpC3 grpJOfK; dsimp only
  rw [hco.1, hco.2.1, hco.2.2]
  have d1 := Nat.div_add_mod k s1
  have d2 := Nat.div_add_mod (k / s1) s2
  rw [Nat.div_div_eq_div_mul] at d2
  have hmul : s1 * (s2 * (k / (s1 * s2)) + (k / s1) % s2) = s1 * (k / s1) := by rw [d2]
  linarith

theorem grpKIdx_inj {G : GrpDesc} (h : GrpOK G) {j1 j2 : ℕ} (hj1 : j1 < G.phi) (hj2 : j2 < G.phi)
    (heq : grpKIdx G j1 = grpKIdx G j2) : j1 = j2 := by
  have h1 := grpJOfK_grpKIdx h hj1; have h2 := grpJOfK_grpKIdx h hj2
  rw [heq] at h1; exact h1.symm.trans h2

theorem grpAdd_lt {G : GrpDesc} (h : GrpOK G) (j1 j2 : ℕ) : grpAdd G j1 j2 < G.phi := by
  have hm1 := h.2.1; have hm2 := h.2.2.1; have hm3 := h.2.2.2.1
  have h1 := Nat.mod_lt (grpC1 G j1 + grpC1 G j2) hm1
  have h2 := Nat.mod_lt (grpC2 G j1 + grpC2 G j2) hm2
  have h3 := Nat.mod_lt (grpC3 G j1 + grpC3 G j2) hm3
  unfold grpAdd; rw [h.2.2.2.2.1]
  have ha : (grpC2 G j1 + grpC2 G j2) % G.m2 + G.m2 * ((grpC3 G j1 + grpC3 G j2) % G.m3) < G.m2 * G.m3 := by
    have hle : G.m2 * ((grpC3 G j1 + grpC3 G j2) % G.m3 + 1) ≤ G.m2 * G.m3 := Nat.mul_le_mul_left G.m2 (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle; omega
  have hb : (grpC1 G j1 + grpC1 G j2) % G.m1 + G.m1 * ((grpC2 G j1 + grpC2 G j2) % G.m2 + G.m2 * ((grpC3 G j1 + grpC3 G j2) % G.m3)) < G.m1 * (G.m2 * G.m3) := by
    have hle : G.m1 * ((grpC2 G j1 + grpC2 G j2) % G.m2 + G.m2 * ((grpC3 G j1 + grpC3 G j2) % G.m3) + 1) ≤ G.m1 * (G.m2 * G.m3) := Nat.mul_le_mul_left G.m1 (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle; omega
  rwa [Nat.mul_assoc]

theorem grpAdd_comm (G : GrpDesc) (j1 j2 : ℕ) : grpAdd G j1 j2 = grpAdd G j2 j1 := by
  unfold grpAdd; rw [Nat.add_comm (grpC1 G j1), Nat.add_comm (grpC2 G j1), Nat.add_comm (grpC3 G j1)]

theorem grpAdd_coords {G : GrpDesc} (h : GrpOK G) (j1 j2 : ℕ) :
    grpC1 G (grpAdd G j1 j2) = (grpC1 G j1 + grpC1 G j2) % G.m1 ∧
    grpC2 G (grpAdd G j1 j2) = (grpC2 G j1 + grpC2 G j2) % G.m2 ∧
    grpC3 G (grpAdd G j1 j2) = (grpC3 G j1 + grpC3 G j2) % G.m3 := by
  unfold grpC1 grpC2 grpC3 grpAdd
  exact grp_coords_of_pack (Nat.mod_lt _ h.2.1) (Nat.mod_lt _ h.2.2.1)

theorem grpSub_lt {G : GrpDesc} (h : GrpOK G) (j j2 : ℕ) : grpSub G j j2 < G.phi := by
  have hm1 := h.2.1; have hm2 := h.2.2.1; have hm3 := h.2.2.2.1
  have h1 := Nat.mod_lt (grpC1 G j + G.m1 - grpC1 G j2) hm1
  have h2 := Nat.mod_lt (grpC2 G j + G.m2 - grpC2 G j2) hm2
  have h3 := Nat.mod_lt (grpC3 G j + G.m3 - grpC3 G j2) hm3
  unfold grpSub; rw [h.2.2.2.2.1]
  have ha : (grpC2 G j + G.m2 - grpC2 G j2) % G.m2 + G.m2 * ((grpC3 G j + G.m3 - grpC3 G j2) % G.m3) < G.m2 * G.m3 := by
    have hle : G.m2 * ((grpC3 G j + G.m3 - grpC3 G j2) % G.m3 + 1) ≤ G.m2 * G.m3 := Nat.mul_le_mul_left G.m2 (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle; omega
  have hb : (grpC1 G j + G.m1 - grpC1 G j2) % G.m1 + G.m1 * ((grpC2 G j + G.m2 - grpC2 G j2) % G.m2 + G.m2 * ((grpC3 G j + G.m3 - grpC3 G j2) % G.m3)) < G.m1 * (G.m2 * G.m3) := by
    have hle : G.m1 * ((grpC2 G j + G.m2 - grpC2 G j2) % G.m2 + G.m2 * ((grpC3 G j + G.m3 - grpC3 G j2) % G.m3) + 1) ≤ G.m1 * (G.m2 * G.m3) := Nat.mul_le_mul_left G.m1 (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle; omega
  rwa [Nat.mul_assoc]

theorem grpAdd_eq_iff {G : GrpDesc} (h : GrpOK G) {j1 j2 j : ℕ}
    (hj1 : j1 < G.phi) (hj2 : j2 < G.phi) (hj : j < G.phi) :
    grpAdd G j1 j2 = j ↔ j1 = grpSub G j j2 := by
  obtain ⟨a1, a2, a3, ha⟩ := grpC_bounds h hj1
  obtain ⟨b1, b2, b3, _⟩ := grpC_bounds h hj2
  obtain ⟨c1, c2, c3, hc⟩ := grpC_bounds h hj
  have hmod_iff : ∀ {m x y z : ℕ}, x < m → y < m → z < m → ((x + y) % m = z ↔ x = (z + m - y) % m) := by
    intro m x y z hx hy hz
    constructor
    · intro hxy
      by_cases hlt : x + y < m
      · rw [Nat.mod_eq_of_lt hlt] at hxy; rw [← hxy, show x + y + m - y = x + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · have hm : (x + y) % m = x + y - m := by
          have : (x + y - m) + m = x + y := by omega
          conv_lhs => rw [← this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm] at hxy; rw [← hxy, show x + y - m + m - y = x by omega, Nat.mod_eq_of_lt hx]
    · intro hzx
      rw [hzx, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show z + m - y + y = z + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  constructor
  · intro he
    have hco := grpAdd_coords h j1 j2
    have e1 : (grpC1 G j1 + grpC1 G j2) % G.m1 = grpC1 G j := by rw [← hco.1, he]
    have e2 : (grpC2 G j1 + grpC2 G j2) % G.m2 = grpC2 G j := by rw [← hco.2.1, he]
    have e3 : (grpC3 G j1 + grpC3 G j2) % G.m3 = grpC3 G j := by rw [← hco.2.2, he]
    unfold grpSub
    rw [← (hmod_iff a1 b1 c1).mp e1, ← (hmod_iff a2 b2 c2).mp e2, ← (hmod_iff a3 b3 c3).mp e3]
    exact ha
  · intro he
    have hs := grp_coords_of_pack (a := (grpC1 G j + G.m1 - grpC1 G j2) % G.m1)
      (b := (grpC2 G j + G.m2 - grpC2 G j2) % G.m2) (c := (grpC3 G j + G.m3 - grpC3 G j2) % G.m3)
      (Nat.mod_lt _ h.2.1) (Nat.mod_lt _ h.2.2.1)
    have s1 : grpC1 G j1 = (grpC1 G j + G.m1 - grpC1 G j2) % G.m1 := by rw [he]; exact hs.1
    have s2 : grpC2 G j1 = (grpC2 G j + G.m2 - grpC2 G j2) % G.m2 := by rw [he]; exact hs.2.1
    have s3 : grpC3 G j1 = (grpC3 G j + G.m3 - grpC3 G j2) % G.m3 := by rw [he]; exact hs.2.2
    unfold grpAdd
    rw [(hmod_iff a1 b1 c1).mpr s1, (hmod_iff a2 b2 c2).mpr s2, (hmod_iff a3 b3 c3).mpr s3]
    exact hc.symm

theorem grpRes_grpAdd {G : GrpDesc} (h : GrpOK G) (j1 j2 : ℕ) :
    grpRes G (grpAdd G j1 j2) = (grpRes G j1 * grpRes G j2) % G.q := by
  have hq2 := h.1
  have hpow_mod : ∀ (g m e : ℕ), 0 < m → g ^ m % G.q = 1 → g ^ (e % m) % G.q = g ^ e % G.q := by
    intro g m e _ hg
    have hdiv := Nat.div_add_mod e m
    have h1 : g ^ (m * (e / m)) % G.q = 1 := by
      rw [pow_mul, Nat.pow_mod, hg, one_pow, Nat.mod_eq_of_lt (by omega)]
    conv_rhs => rw [← hdiv]
    rw [pow_add, Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod]
  obtain ⟨hco1, hco2, hco3⟩ := grpAdd_coords h j1 j2
  unfold grpRes; rw [hco1, hco2, hco3]
  rw [Nat.mul_mod (G.g1 ^ _ * _), Nat.mul_mod (G.g1 ^ _),
    hpow_mod G.g1 G.m1 _ h.2.1 h.2.2.2.2.2.1,
    hpow_mod G.g2 G.m2 _ h.2.2.1 h.2.2.2.2.2.2.1,
    hpow_mod G.g3 G.m3 _ h.2.2.2.1 h.2.2.2.2.2.2.2,
    ← Nat.mul_mod (G.g1 ^ _), ← Nat.mul_mod (G.g1 ^ _ * _),
    Nat.mul_mod ((G.g1 ^ _ * _ * _) % G.q), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
  congr 1; rw [pow_add, pow_add, pow_add]; ring

theorem liftGrp_grpKIdx {G : GrpDesc} (h : GrpOK G) (f : ℕ → ℕ → ℕ) {t j : ℕ} (hj : j < G.phi) :
    liftGrp G f t (grpKIdx G j) = f t j := by
  unfold liftGrp; rw [grpIsCanon_grpKIdx h hj, if_pos rfl, grpJOfK_grpKIdx h hj]

noncomputable def binRoughCountRange (sMin sMax R b0 : ℕ) (G : GrpDesc) (t j : ℕ) : ℕ :=
  ((Finset.Ico sMin sMax).filter fun m =>
    cutoff < (val6 0 m).minFac ∧ logBin R (val6 0 m) = b0 + t ∧ val6 0 m % G.q = grpRes G j).card
def binSlotModCount (s0 s1 q r : ℕ) : ℕ :=
  ((Finset.Ico s0 s1).filter fun m =>
    cutoff < (val6 0 m).minFac ∧ m % (2 * q) = r).card

def rcmSlotOf (dLane kMain r : ℕ) : ℕ :=
  if r < dLane * kMain then kMain * (r % dLane) + r / dLane else r

def rcmBitPos (dLane kMain r : ℕ) : ℕ :=
  dLane * rcmSlotOf dLane kMain r

def rcmInv (dLane kMain slot : ℕ) : ℕ :=
  if slot < dLane * kMain then slot / kMain + dLane * (slot % kMain) else slot

theorem rcmSlotOf_lt {dLane kMain r P : ℕ} (hd : 0 < dLane) (hk : dLane * kMain ≤ P) (hr : r < P) :
    rcmSlotOf dLane kMain r < P := by
  unfold rcmSlotOf
  split_ifs with h
  · have hq : r / dLane < kMain := Nat.div_lt_of_lt_mul h
    have hm : r % dLane < dLane := Nat.mod_lt r hd
    have h1 : kMain * (r % dLane) + r / dLane < kMain * (r % dLane + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : kMain * (r % dLane + 1) ≤ kMain * dLane := Nat.mul_le_mul_left kMain (by omega)
    have h3 : kMain * dLane = dLane * kMain := Nat.mul_comm _ _
    omega
  · exact hr

theorem rcmInv_lt {dLane kMain slot P : ℕ} (hk0 : 0 < kMain) (hk : dLane * kMain ≤ P) (hs : slot < P) :
    rcmInv dLane kMain slot < P := by
  unfold rcmInv
  split_ifs with h
  · have hq : slot / kMain < dLane := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
    have hm : slot % kMain < kMain := Nat.mod_lt slot hk0
    have h1 : slot / kMain + dLane * (slot % kMain) < dLane * (slot % kMain + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : dLane * (slot % kMain + 1) ≤ dLane * kMain := Nat.mul_le_mul_left dLane (by omega)
    omega
  · exact hs

theorem rcmInv_rcmSlotOf {dLane kMain r : ℕ} (hd : 0 < dLane) (hk0 : 0 < kMain) :
    rcmInv dLane kMain (rcmSlotOf dLane kMain r) = r := by
  unfold rcmSlotOf rcmInv
  by_cases h : r < dLane * kMain
  · simp only [h, ite_true]
    have hq : r / dLane < kMain := Nat.div_lt_of_lt_mul h
    have hm : r % dLane < dLane := Nat.mod_lt r hd
    have hlt : kMain * (r % dLane) + r / dLane < dLane * kMain := by
      have h1 : kMain * (r % dLane) + r / dLane < kMain * (r % dLane + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : kMain * (r % dLane + 1) ≤ kMain * dLane := Nat.mul_le_mul_left kMain (by omega)
      have h3 : kMain * dLane = dLane * kMain := Nat.mul_comm _ _
      omega
    simp only [hlt, ite_true]
    rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt hq, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hq, Nat.add_comm]
    exact Nat.div_add_mod r dLane
  · simp only [h, ite_false]

theorem rcmSlotOf_rcmInv {dLane kMain slot : ℕ} (hd : 0 < dLane) (hk0 : 0 < kMain) :
    rcmSlotOf dLane kMain (rcmInv dLane kMain slot) = slot := by
  unfold rcmInv rcmSlotOf
  by_cases h : slot < dLane * kMain
  · simp only [h, ite_true]
    have hq : slot / kMain < dLane := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
    have hm : slot % kMain < kMain := Nat.mod_lt slot hk0
    have hlt : slot / kMain + dLane * (slot % kMain) < dLane * kMain := by
      have h1 : slot / kMain + dLane * (slot % kMain) < dLane * (slot % kMain + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : dLane * (slot % kMain + 1) ≤ dLane * kMain := Nat.mul_le_mul_left dLane (by omega)
      omega
    simp only [hlt, ite_true]
    have hm1 : (slot / kMain + dLane * (slot % kMain)) % dLane = slot / kMain := by
      rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    have hd1 : (slot / kMain + dLane * (slot % kMain)) / dLane = slot % kMain := by
      rw [Nat.add_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hq, Nat.add_zero]
    rw [hm1, hd1]
    exact Nat.div_add_mod slot kMain
  · simp only [h, ite_false]

def slotOfRaw (E : ℕ) : ℕ :=
  Nat.add (Nat.mul (nat_lit 2) (Nat.div E (nat_lit 6)))
    (Bool.rec (motive := fun _ => ℕ) (nat_lit 0) (nat_lit 1) (Nat.ble (nat_lit 2) (Nat.mod E (nat_lit 6))))

theorem slotOfRaw_eq (E : ℕ) : slotOfRaw E = slotOf E := by
  unfold slotOfRaw slotOf
  by_cases h : 2 ≤ E % 6
  · have hb : Nat.ble 2 (Nat.mod E 6) = true := Nat.ble_eq.mpr h
    rw [hb]; simp [h]; rfl
  · have hb : Nat.ble 2 (Nat.mod E 6) = false := by
      cases hc : Nat.ble 2 (Nat.mod E 6) with
      | false => rfl | true => exact absurd (Nat.ble_eq.mp hc) h
    rw [hb]; simp [h]; rfl

def minRaw (a b : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) b a (Nat.ble a b)

theorem minRaw_eq (a b : ℕ) : minRaw a b = min a b := by
  unfold minRaw
  cases h : Nat.ble a b
  · have hgt : b < a := by
      have : ¬ (a ≤ b) := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.noConfusion h
      omega
    simp [Nat.min_eq_right hgt.le]
  · have hle : a ≤ b := Nat.ble_eq.mp h
    simp [Nat.min_eq_left hle]

def allBitsRaw (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft (nat_lit 1) n) (nat_lit 1)

theorem allBitsRaw_eq (n : ℕ) : allBitsRaw n = allBits n := rfl

noncomputable def foldRcmMain (comb modP wPass : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, off, bAl, acc =>
    forceNat (Nat.mod (Nat.land (Nat.shiftRight bAl off) comb) modP) fun u =>
    forceNat (Nat.add acc (Nat.shiftLeft u (Nat.mul wPass off))) fun acc' =>
      foldRcmMain comb modP wPass n (Nat.add off (nat_lit 1)) bAl acc'

noncomputable def foldRcmTail (comb1 modP dLane baseOff baseBit : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, j, bAl, acc =>
    forceNat (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add baseOff j)) comb1) modP) fun u =>
    forceNat (Nat.add acc (Nat.shiftLeft u (Nat.add baseBit (Nat.mul dLane j)))) fun acc' =>
      foldRcmTail comb1 modP dLane baseOff baseBit n (Nat.add j (nat_lit 1)) bAl acc'

set_option maxHeartbeats 600000 in
theorem rcm_pass_mod_eq {P dLane kMain nRep off s0 s1 q : ℕ} {bits : ℕ}
    (hq : 0 < q) (hP : P = 2 * q) (hd2 : 2 ≤ dLane) (hdk : dLane * kMain ≤ P)
    (hoff : ∀ m < kMain, off + dLane * m < P)
    (hs : s0 ≤ s1) (hlen : s1 - s0 < (2 ^ dLane - 2) * P)
    (hrep : s1 - s0 + P ≤ P * 2 ^ nRep)
    (hbits_lt : bits < 2 ^ (s1 - s0))
    (hbits_tb : ∀ i < s1 - s0, bits.testBit i = true ↔ cutoff < (val6 0 (s0 + i)).minFac) :
    let comb := repK nRep (packW dLane kMain (fun _ => 1)) P
    let bAl := bits <<< (s0 % P)
    (((bAl >>> off) &&& comb) % (2 ^ P - 1)) =
      packW dLane kMain (fun m => binSlotModCount s0 s1 q ((off + dLane * m) % P)) := by
  intro comb bAl
  have hd : 0 < dLane := by omega
  have hP0 : 0 < P := by omega
  have hL : s1 - s0 + s0 % P < P * 2 ^ nRep := by have := Nat.mod_lt s0 hP0; omega
  let bitOf : ℕ → ℕ → ℕ := fun t m =>
    if bAl.testBit (off + P * t + dLane * m) = true then 1 else 0
  have hcomb_lt : packW dLane kMain (fun _ => 1) < 2 ^ P := by
    have h1 : packW dLane kMain (fun _ => 1) < 2 ^ (dLane * kMain) :=
      packW_lt (fun _ _ => Nat.one_lt_two_pow (by omega))
    exact h1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hdk)
  have hmask_eq : ((bAl >>> off) &&& comb) =
      packW P (2 ^ nRep) (fun t => packW dLane kMain (bitOf t)) := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hcomb_tb : comb.testBit idx =
        (decide (idx / P < 2 ^ nRep) && decide (idx % P < dLane * kMain) && decide ((idx % P) % dLane = 0)) := by
      dsimp only [comb]
      have hrep_pk : repK nRep (packW dLane kMain (fun _ => 1)) P =
          packW P (2 ^ nRep) (fun _ => packW dLane kMain (fun _ => 1)) := by
        have h1 := repK_and_allBits_eq_packW (d := nRep) (w := P) (L := 2 ^ nRep) hP0 le_rfl hcomb_lt
        have hlt_r : repK nRep (packW dLane kMain (fun _ => 1)) P < 2 ^ (P * 2 ^ nRep) := by
          have hgen : ∀ d w v, v < 2 ^ w → repK d v w < 2 ^ (w * 2 ^ d) := by
            intro d; induction d with
            | zero => intro w v hv; simpa [repK_zero] using hv
            | succ d ih =>
              intro w v hv; rw [repK_succ]
              have hv2 : (v ||| (v <<< w)) < 2 ^ (w + w) := by
                apply lt_pow_two_of_testBit_eq_false; intro k hk
                rw [Nat.testBit_or, Nat.testBit_shiftLeft]
                have h1 := Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w ≤ k)))
                have h2 := Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w ≤ k - w)))
                simp [h1, h2]
              have h := ih (w + w) (v ||| (v <<< w)) hv2
              rwa [show (w + w) * 2 ^ d = w * 2 ^ (d + 1) by rw [pow_succ]; ring] at h
          exact hgen nRep P _ hcomb_lt
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_r] at h1
        exact h1
      rw [hrep_pk]
      by_cases ht : idx / P < 2 ^ nRep
      · have hidx_eq : idx = P * (idx / P) + idx % P := (Nat.div_add_mod idx P).symm
        have hrm : idx % P < P := Nat.mod_lt idx hP0
        have hg := packW_get (w := P) (L := 2 ^ nRep) ht (fun _ _ => hcomb_lt)
        have htb1 : (packW P (2 ^ nRep) (fun _ => packW dLane kMain (fun _ => 1))).testBit idx =
            (packW dLane kMain (fun _ => 1)).testBit (idx % P) := by
          conv_lhs => rw [hidx_eq]
          conv_rhs => rw [← hg]
          rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]; simp [hrm]
        rw [htb1]; simp only [ht, decide_true, Bool.true_and]
        by_cases hdkm : idx % P < dLane * kMain
        · simp only [hdkm, decide_true, Bool.true_and]
          have hm : (idx % P) / dLane < kMain := Nat.div_lt_of_lt_mul hdkm
          have hg2 := packW_get (w := dLane) (L := kMain) hm (fun _ _ => Nat.one_lt_two_pow (by omega))
          have hdm : idx % P = dLane * ((idx % P) / dLane) + (idx % P) % dLane := (Nat.div_add_mod _ _).symm
          have htb2 : (packW dLane kMain (fun _ => 1)).testBit (idx % P) = (1 : ℕ).testBit ((idx % P) % dLane) := by
            conv_lhs => rw [hdm]
            conv_rhs => rw [← hg2]
            rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
            simp [Nat.mod_lt (idx % P) hd]
          rw [htb2]
          by_cases hz : (idx % P) % dLane = 0
          · simp [hz]
          · rw [decide_eq_false hz]; exact Bool.eq_false_iff.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr hz)
        · simp only [hdkm, decide_false, Bool.false_and]
          exact Nat.testBit_lt_two_pow ((packW_lt (fun _ _ => Nat.one_lt_two_pow (by omega))).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
      · simp only [ht, decide_false, Bool.false_and]
        have hge : P * 2 ^ nRep ≤ idx := by
          by_contra hlt; exact ht (Nat.div_lt_of_lt_mul (by omega))
        exact Nat.testBit_lt_two_pow ((packW_lt (fun _ _ => hcomb_lt)).trans_le
          (Nat.pow_le_pow_right (by decide) hge))
    have hrhs_lt : ∀ t < 2 ^ nRep, packW dLane kMain (bitOf t) < 2 ^ P := fun t _ =>
      (packW_lt (fun m _ => by dsimp only [bitOf]; split_ifs; exact Nat.one_lt_two_pow (by omega); positivity)).trans_le
        (Nat.pow_le_pow_right (by decide) hdk)
    rw [hcomb_tb]
    by_cases ht : idx / P < 2 ^ nRep
    · have hidx_eq : idx = P * (idx / P) + idx % P := (Nat.div_add_mod idx P).symm
      have hrm : idx % P < P := Nat.mod_lt idx hP0
      have hg := packW_get (w := P) (L := 2 ^ nRep) ht hrhs_lt
      have htb1 : (packW P (2 ^ nRep) (fun t => packW dLane kMain (bitOf t))).testBit idx =
          (packW dLane kMain (bitOf (idx / P))).testBit (idx % P) := by
        conv_lhs => rw [hidx_eq]
        conv_rhs => rw [← hg]
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]; simp [hrm]
      rw [htb1]; simp only [ht, decide_true, Bool.true_and]
      by_cases hdkm : idx % P < dLane * kMain
      · simp only [hdkm, decide_true, Bool.true_and]
        have hm : (idx % P) / dLane < kMain := Nat.div_lt_of_lt_mul hdkm
        have hlt_b : ∀ m < kMain, bitOf (idx / P) m < 2 ^ dLane := fun m _ => by
          dsimp only [bitOf]; split_ifs; exact Nat.one_lt_two_pow (by omega); positivity
        have hg2 := packW_get (w := dLane) (L := kMain) hm hlt_b
        have hdm : idx % P = dLane * ((idx % P) / dLane) + (idx % P) % dLane := (Nat.div_add_mod _ _).symm
        have htb2 : (packW dLane kMain (bitOf (idx / P))).testBit (idx % P) =
            (bitOf (idx / P) ((idx % P) / dLane)).testBit ((idx % P) % dLane) := by
          conv_lhs => rw [hdm]
          conv_rhs => rw [← hg2]
          rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
          simp [Nat.mod_lt (idx % P) hd]
        rw [htb2]
        by_cases hz : (idx % P) % dLane = 0
        · simp only [hz, decide_true, Bool.and_true]
          have hdm0 : idx % P = dLane * ((idx % P) / dLane) := by omega
          have hsum_idx : off + idx = off + P * (idx / P) + dLane * ((idx % P) / dLane) := by omega
          rw [hsum_idx]; dsimp only [bitOf]
          cases bAl.testBit (off + P * (idx / P) + dLane * ((idx % P) / dLane)) <;> simp
        · simp only [hz, decide_false, Bool.and_false]
          dsimp only [bitOf]; split_ifs
          · symm; exact Bool.eq_false_iff.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr hz)
          · simp [Nat.zero_testBit]
      · simp only [hdkm, decide_false, Bool.false_and, Bool.and_false]
        symm; exact Nat.testBit_lt_two_pow ((packW_lt (fun m _ => by
          dsimp only [bitOf]; split_ifs; exact Nat.one_lt_two_pow (by omega); positivity)).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
    · simp only [ht, decide_false, Bool.false_and, Bool.and_false]
      have hge : P * 2 ^ nRep ≤ idx := by
        by_contra hlt; exact ht (Nat.div_lt_of_lt_mul (by omega))
      symm; exact Nat.testBit_lt_two_pow ((packW_lt hrhs_lt).trans_le
        (Nat.pow_le_pow_right (by decide) hge))
  rw [hmask_eq]
  have hsum_count : ∀ m < kMain,
      (∑ t ∈ Finset.range (2 ^ nRep), bitOf t m) = binSlotModCount s0 s1 q ((off + dLane * m) % P) := by
    intro m hm
    have hbit_eq : ∀ t, bitOf t m = if (s0 % P ≤ off + P * t + dLane * m ∧
        off + P * t + dLane * m - s0 % P < s1 - s0 ∧
        cutoff < (val6 0 (s0 + (off + P * t + dLane * m - s0 % P))).minFac) then 1 else 0 := fun t => by
      dsimp only [bitOf, bAl]
      rw [Nat.testBit_shiftLeft]
      by_cases hge : s0 % P ≤ off + P * t + dLane * m
      · simp only [hge, decide_true, Bool.true_and, true_and]
        set d := off + P * t + dLane * m - s0 % P
        by_cases hlt : d < s1 - s0
        · simp only [hlt, true_and]
          by_cases hr : cutoff < (val6 0 (s0 + d)).minFac
          · simp [(hbits_tb d hlt).mpr hr, hr]
          · have hf : bits.testBit d = false := by
              cases hb : bits.testBit d with | false => rfl | true => exact absurd ((hbits_tb d hlt).mp hb) hr
            simp [hf, hr]
        · have hf : bits.testBit d = false :=
            Nat.testBit_lt_two_pow (hbits_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hlt, hf]
      · simp [hge]
    simp_rw [hbit_eq, ← Finset.card_filter]
    unfold binSlotModCount
    refine Finset.card_bij (fun t _ => s0 + (off + P * t + dLane * m - s0 % P)) ?_ ?_ ?_
    · intro t ht
      obtain ⟨_, hge, hlt, hr⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hr, ?_⟩
      have hdiv := Nat.div_add_mod s0 P
      have heq : s0 + (off + P * t + dLane * m - s0 % P) = P * (s0 / P + t) + (off + dLane * m) := by
        have : P * (s0 / P + t) = P * (s0 / P) + P * t := Nat.mul_add _ _ _
        omega
      rw [← hP, heq, Nat.mul_add_mod]
    · intro t1 ht1 t2 ht2 he
      obtain ⟨_, hge1, _, _⟩ := Finset.mem_filter.mp ht1
      obtain ⟨_, hge2, _, _⟩ := Finset.mem_filter.mp ht2
      have : P * t1 = P * t2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hP0 this
    · intro s hs_mem
      obtain ⟨hsI, hr, hmod⟩ := Finset.mem_filter.mp hs_mem
      obtain ⟨hge_s, hlt_s⟩ := Finset.mem_Ico.mp hsI
      rw [← hP] at hmod
      have hoff_lt : off + dLane * m < P := hoff m hm
      have hmod_s : s % P = off + dLane * m := by rwa [Nat.mod_eq_of_lt hoff_lt] at hmod
      have hdiv_s := Nat.div_add_mod s P
      have hdiv_s0 := Nat.div_add_mod s0 P
      have hdiv_le : P * (s0 / P) ≤ P * (s / P) := Nat.mul_le_mul_left P (Nat.div_le_div_right hge_s)
      have hts : s - s0 + s0 % P = P * (s / P - s0 / P) + (off + dLane * m) := by
        have hmul : P * (s / P - s0 / P) = P * (s / P) - P * (s0 / P) := Nat.mul_sub _ _ _
        omega
      set tk := s / P - s0 / P
      have htk_lt : tk < 2 ^ nRep := by
        have h1 : P * tk ≤ s - s0 + s0 % P := by omega
        have h2 : P * tk < P * 2 ^ nRep := by omega
        exact Nat.lt_of_mul_lt_mul_left h2
      have hval_eq : off + P * tk + dLane * m = s - s0 + s0 % P := by omega
      refine ⟨tk, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htk_lt, by omega, by omega, ?_⟩, by omega⟩
      rwa [show s0 + (off + P * tk + dLane * m - s0 % P) = s by omega]
  have h2d4 : 4 ≤ 2 ^ dLane := Nat.pow_le_pow_right (by decide : 0 < 2) hd2
  have hcnt_lt : ∀ m < kMain, binSlotModCount s0 s1 q ((off + dLane * m) % P) < 2 ^ dLane - 1 := fun m _ => by
    unfold binSlotModCount
    set r := (off + dLane * m) % P
    have hr_lt : r < P := Nat.mod_lt _ hP0
    have hsub : ((Finset.Ico s0 s1).filter fun x => cutoff < (val6 0 x).minFac ∧ x % (2 * q) = r) ⊆
        (Finset.range (2 ^ dLane - 2)).image (fun u => s0 + (r + P - s0 % P) % P + P * u) := by
      intro x hx
      obtain ⟨hxI, _, hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hxI
      rw [← hP] at hxm
      set d := (r + P - s0 % P) % P
      have hd_lt : d < P := Nat.mod_lt _ hP0
      have hxs0_mod : (x - s0) % P = d := by
        have h1 : (s0 + (x - s0)) % P = r := by rwa [Nat.add_sub_cancel' hge]
        rw [Nat.add_mod] at h1
        have hs0m : s0 % P < P := Nat.mod_lt s0 hP0
        have hxm' : (x - s0) % P < P := Nat.mod_lt _ hP0
        dsimp only [d]
        by_cases hsum : s0 % P + (x - s0) % P < P
        · rw [Nat.mod_eq_of_lt hsum] at h1
          rw [← h1, show s0 % P + (x - s0) % P + P - s0 % P = (x - s0) % P + P by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hxm']
        · have h2 : (s0 % P + (x - s0) % P) % P = s0 % P + (x - s0) % P - P := by
            have : (s0 % P + (x - s0) % P - P) + P = s0 % P + (x - s0) % P := by omega
            conv_lhs => rw [← this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h2] at h1
          rw [← h1, show s0 % P + (x - s0) % P - P + P - s0 % P = (x - s0) % P by omega,
            Nat.mod_eq_of_lt hxm']
      refine Finset.mem_image.mpr ⟨(x - s0) / P, Finset.mem_range.mpr ?_, ?_⟩
      · have h2 : x - s0 < P * (2 ^ dLane - 2) := by rw [Nat.mul_comm]; omega
        exact Nat.div_lt_of_lt_mul h2
      · have hdm := Nat.div_add_mod (x - s0) P
        rw [hxs0_mod] at hdm; omega
    have hcard : ((Finset.Ico s0 s1).filter fun x => cutoff < (val6 0 x).minFac ∧ x % (2 * q) = r).card ≤ 2 ^ dLane - 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
    omega
  have hsum_val : (∑ t ∈ Finset.range (2 ^ nRep), packW dLane kMain (bitOf t)) =
      packW dLane kMain (fun m => binSlotModCount s0 s1 q ((off + dLane * m) % P)) := by
    unfold packW; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_mul, hsum_count m (Finset.mem_range.mp hm)]
  have hsum_lt_mod : (∑ t ∈ Finset.range (2 ^ nRep), packW dLane kMain (bitOf t)) < 2 ^ P - 1 := by
    rw [hsum_val]
    by_cases hkm0 : kMain = 0
    · subst hkm0; simp only [packW, Finset.sum_range_zero]
      have : 4 ≤ 2 ^ P := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ P by omega)
      omega
    · have hle : packW dLane kMain (fun m => binSlotModCount s0 s1 q ((off + dLane * m) % P)) + 1 < 2 ^ (dLane * kMain) := by
        unfold packW
        have hbound : (∑ m ∈ Finset.range kMain, binSlotModCount s0 s1 q ((off + dLane * m) % P) * (2 ^ dLane) ^ m) ≤
            ∑ m ∈ Finset.range kMain, (2 ^ dLane - 2) * (2 ^ dLane) ^ m :=
          Finset.sum_le_sum fun m hm => Nat.mul_le_mul_right _ (by have := hcnt_lt m (Finset.mem_range.mp hm); omega)
        have hgeom : ∀ n, (∑ m ∈ Finset.range n, (2 ^ dLane - 1) * (2 ^ dLane) ^ m) = (2 ^ dLane) ^ n - 1 := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, ihn, pow_succ, Nat.sub_mul, Nat.one_mul]
            have h1 : 1 ≤ (2 ^ dLane) ^ n := Nat.succ_le_of_lt (by positivity)
            have h2 : (2 ^ dLane) ^ n ≤ (2 ^ dLane) ^ n * 2 ^ dLane := Nat.le_mul_of_pos_right _ (by positivity)
            have h3 : (2 ^ dLane - 1) * (2 ^ dLane) ^ n = 2 ^ dLane * (2 ^ dLane) ^ n - (2 ^ dLane) ^ n := by
              rw [Nat.sub_mul, Nat.one_mul]
            have h4 : (2 ^ dLane) ^ n * 2 ^ dLane = 2 ^ dLane * (2 ^ dLane) ^ n := Nat.mul_comm _ _
            omega
        have hstrict : (∑ m ∈ Finset.range kMain, (2 ^ dLane - 2) * (2 ^ dLane) ^ m) + 1 ≤
            ∑ m ∈ Finset.range kMain, (2 ^ dLane - 1) * (2 ^ dLane) ^ m := by
          obtain ⟨k', rfl⟩ : ∃ k', kMain = k' + 1 := ⟨kMain - 1, by omega⟩
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hle' : (∑ m ∈ Finset.range k', (2 ^ dLane - 2) * (2 ^ dLane) ^ m) ≤
              ∑ m ∈ Finset.range k', (2 ^ dLane - 1) * (2 ^ dLane) ^ m :=
            Finset.sum_le_sum fun m _ => Nat.mul_le_mul_right _ (by omega)
          have hpow1 : 1 ≤ (2 ^ dLane) ^ k' := Nat.succ_le_of_lt (by positivity)
          have hlast : (2 ^ dLane - 2) * (2 ^ dLane) ^ k' + 1 ≤ (2 ^ dLane - 1) * (2 ^ dLane) ^ k' := by
            have : (2 ^ dLane - 1) * (2 ^ dLane) ^ k' = (2 ^ dLane - 2) * (2 ^ dLane) ^ k' + (2 ^ dLane) ^ k' := by
              have hsub : 2 ^ dLane - 1 = (2 ^ dLane - 2) + 1 := by omega
              rw [hsub, Nat.add_mul, Nat.one_mul]
            omega
          omega
        rw [hgeom kMain, ← pow_mul] at hstrict
        have hpos : 1 ≤ 2 ^ (dLane * kMain) := Nat.one_le_pow (dLane * kMain) 2 (by positivity)
        dsimp only at hbound ⊢
        omega
      have hpow_le : 2 ^ (dLane * kMain) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hdk
      omega
  have hmod_pack : ∀ (M : ℕ) (g : ℕ → ℕ), packW P M g % (2 ^ P - 1) = (∑ t ∈ Finset.range M, g t) % (2 ^ P - 1) := by
    intro M g; induction M with
    | zero => simp [packW]
    | succ M ih =>
      unfold packW at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ih]
      have hpow1 : (2 ^ P) ^ M % (2 ^ P - 1) = 1 % (2 ^ P - 1) := by
        rw [Nat.pow_mod]
        have h1 : 2 ^ P % (2 ^ P - 1) = 1 % (2 ^ P - 1) := by
          have h2 : 2 ^ P = (2 ^ P - 1) + 1 := by have : 1 ≤ 2 ^ P := Nat.one_le_pow _ _ (by decide); omega
          conv_lhs => arg 1; rw [h2]
          rw [Nat.add_mod_left]
        rw [h1, ← Nat.pow_mod, one_pow]
      rw [Nat.mul_mod, hpow1, ← Nat.mul_mod, Nat.mul_one, ← Nat.add_mod]
  rw [hmod_pack, Nat.mod_eq_of_lt hsum_lt_mod, hsum_val]


theorem foldRcmMain_eq {P dLane kMain nRep s0 s1 q : ℕ} {bits : ℕ}
    (hq : 0 < q) (hP : P = 2 * q) (hd2 : 2 ≤ dLane) (hdk : dLane * kMain ≤ P)
    (hs : s0 ≤ s1) (hlen : s1 - s0 < (2 ^ dLane - 2) * P)
    (hrep : s1 - s0 + P ≤ P * 2 ^ nRep)
    (hbits_lt : bits < 2 ^ (s1 - s0))
    (hbits_tb : ∀ i < s1 - s0, bits.testBit i = true ↔ cutoff < (val6 0 (s0 + i)).minFac) :
    let comb := repK nRep (packW dLane kMain (fun _ => 1)) P
    let bAl := bits <<< (s0 % P)
    let wPass := dLane * kMain
    ∀ n off acc, off + n ≤ dLane →
      foldRcmMain comb (2 ^ P - 1) wPass n off bAl acc =
        acc + ∑ k ∈ Finset.range n,
          packW dLane kMain (fun m => binSlotModCount s0 s1 q ((off + k) + dLane * m)) *
            2 ^ (wPass * (off + k)) := by
  intro comb bAl wPass n
  induction n with
  | zero => intro off acc _; simp [foldRcmMain]
  | succ n ih =>
    intro off acc hn
    unfold foldRcmMain; simp only [forceNat_eq]
    have hlt_off : off < dLane := by omega
    have hpass := rcm_pass_mod_eq (off := off) hq hP hd2 hdk
      (fun m hm => by
        have h1 : dLane * (m + 1) ≤ dLane * kMain := Nat.mul_le_mul_left dLane (by omega)
        have h2 : dLane * (m + 1) = dLane * m + dLane := by ring
        omega)
      hs hlen hrep hbits_lt hbits_tb
    rw [ih (off + 1) _ (by omega)]
    have hsh : Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl off) comb) (2 ^ P - 1)) (Nat.mul wPass off) =
        ((bAl >>> off &&& comb) % (2 ^ P - 1)) * 2 ^ (wPass * off) := by
      change ((bAl >>> off &&& comb) % (2 ^ P - 1)) <<< (wPass * off) = _; exact Nat.shiftLeft_eq _ _
    change Nat.add acc (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl off) comb) (2 ^ P - 1)) (Nat.mul wPass off)) + _ = _
    rw [hsh, hpass, show Nat.add acc _ = acc + _ from rfl, Finset.sum_range_succ', Nat.add_zero, Nat.add_assoc]
    congr 1; rw [Nat.add_comm]; congr 1
    · refine Finset.sum_congr rfl fun k _ => by rw [show off + 1 + k = off + (k + 1) by omega]
    · congr 1; unfold packW; refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      have hltP : off + dLane * m < P := by
        have h1 : dLane * (m + 1) ≤ dLane * kMain := Nat.mul_le_mul_left dLane (by omega)
        have h2 : dLane * (m + 1) = dLane * m + dLane := by ring
        omega
      dsimp only; rw [Nat.mod_eq_of_lt hltP, Nat.add_zero]

theorem foldRcmTail_eq {P dLane kMain nRep s0 s1 q : ℕ} {bits : ℕ}
    (hq : 0 < q) (hP : P = 2 * q) (hd2 : 2 ≤ dLane) (hk0 : 0 < kMain) (hdk : dLane * kMain ≤ P)
    (hs : s0 ≤ s1) (hlen : s1 - s0 < (2 ^ dLane - 2) * P)
    (hrep : s1 - s0 + P ≤ P * 2 ^ nRep)
    (hbits_lt : bits < 2 ^ (s1 - s0))
    (hbits_tb : ∀ i < s1 - s0, bits.testBit i = true ↔ cutoff < (val6 0 (s0 + i)).minFac) :
    let comb1 := repK nRep 1 P
    let bAl := bits <<< (s0 % P)
    let wPass := dLane * kMain
    ∀ n j acc, wPass + j + n ≤ P →
      foldRcmTail comb1 (2 ^ P - 1) dLane wPass (dLane * wPass) n j bAl acc =
        acc + ∑ k ∈ Finset.range n,
          binSlotModCount s0 s1 q (wPass + (j + k)) * 2 ^ (dLane * wPass + dLane * (j + k)) := by
  intro comb1 bAl wPass n
  induction n with
  | zero => intro j acc _; simp [foldRcmTail]
  | succ n ih =>
    intro j acc hn
    unfold foldRcmTail; simp only [forceNat_eq]
    have h1pk : (1 : ℕ) = packW dLane 1 (fun _ => 1) := by simp [packW]
    have hdk1 : dLane * 1 ≤ P := le_trans (Nat.mul_le_mul_left dLane hk0) hdk
    have hpass := rcm_pass_mod_eq (kMain := 1) (off := wPass + j) hq hP hd2 hdk1
      (fun m hm => by have hm0 : m = 0 := (by omega); rw [hm0, Nat.mul_zero, Nat.add_zero]; omega)
      hs hlen hrep hbits_lt hbits_tb
    rw [← h1pk] at hpass
    simp only [packW, Finset.sum_range_one, pow_zero, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hpass
    rw [ih (j + 1) _ (by omega)]
    have hsh : Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add wPass j)) comb1) (2 ^ P - 1))
          (Nat.add (dLane * wPass) (Nat.mul dLane j)) =
        ((bAl >>> (wPass + j) &&& comb1) % (2 ^ P - 1)) * 2 ^ (dLane * wPass + dLane * j) := by
      change ((bAl >>> (wPass + j) &&& comb1) % (2 ^ P - 1)) <<< (dLane * wPass + dLane * j) = _
      exact Nat.shiftLeft_eq _ _
    change Nat.add acc (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight bAl (Nat.add wPass j)) comb1) (2 ^ P - 1))
        (Nat.add (dLane * wPass) (Nat.mul dLane j))) + _ = _
    rw [hsh, hpass, Nat.mod_eq_of_lt (by omega : wPass + j < P), show Nat.add acc _ = acc + _ from rfl,
      Finset.sum_range_succ', Nat.add_zero, Nat.add_assoc]
    congr 1; rw [Nat.add_comm]; congr 1
    refine Finset.sum_congr rfl fun k _ => by rw [show j + 1 + k = j + (k + 1) by omega]

theorem foldRcm_eq {P dLane kMain remCnt nRep s0 s1 q : ℕ} {bits : ℕ}
    (hq : 0 < q) (hP : P = 2 * q) (hd2 : 2 ≤ dLane) (hk0 : 0 < kMain)
    (hrem : dLane * kMain + remCnt = P)
    (hs : s0 ≤ s1) (hlen : s1 - s0 < (2 ^ dLane - 2) * P)
    (hrep : s1 - s0 + P ≤ P * 2 ^ nRep)
    (hbits_lt : bits < 2 ^ (s1 - s0))
    (hbits_tb : ∀ i < s1 - s0, bits.testBit i = true ↔ cutoff < (val6 0 (s0 + i)).minFac) :
    let comb := repK nRep (packW dLane kMain (fun _ => 1)) P
    let comb1 := repK nRep 1 P
    let bAl := bits <<< (s0 % P)
    let wPass := dLane * kMain
    let r0 := foldRcmMain comb (2 ^ P - 1) wPass dLane 0 bAl 0
    foldRcmTail comb1 (2 ^ P - 1) dLane wPass (dLane * wPass) remCnt 0 bAl r0 =
      packW dLane P (fun slot => binSlotModCount s0 s1 q (rcmInv dLane kMain slot)) := by
  intro comb comb1 bAl wPass r0
  have hdk : dLane * kMain ≤ P := by omega
  have hr0 := foldRcmMain_eq hq hP hd2 hdk hs hlen hrep hbits_lt hbits_tb dLane 0 0 (by omega)
  have hr1 := foldRcmTail_eq hq hP hd2 hk0 hdk hs hlen hrep hbits_lt hbits_tb remCnt 0 r0 (by omega)
  rw [hr1]; dsimp only [r0]; rw [hr0, Nat.zero_add]
  have hpart1 : (∑ k ∈ Finset.range dLane,
      packW dLane kMain (fun m => binSlotModCount s0 s1 q (0 + k + dLane * m)) * 2 ^ (wPass * (0 + k))) =
      packW dLane (dLane * kMain) (fun slot => binSlotModCount s0 s1 q (rcmInv dLane kMain slot)) := by
    unfold packW
    simp_rw [Nat.zero_add, Finset.sum_mul, ← pow_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => kMain * p.1 + p.2) ?_ ?_ ?_ ?_
    · intro ⟨k, m⟩ hp
      obtain ⟨hk, hm⟩ := Finset.mem_product.mp hp
      have hk' := Finset.mem_range.mp hk; have hm' := Finset.mem_range.mp hm
      dsimp only
      apply Finset.mem_range.mpr
      have h1 : kMain * k + m < kMain * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : kMain * (k + 1) ≤ kMain * dLane := Nat.mul_le_mul_left kMain (by omega)
      have h3 : kMain * dLane = dLane * kMain := Nat.mul_comm _ _
      omega
    · intro ⟨k1, m1⟩ h1 ⟨k2, m2⟩ h2 he
      have hm1 := Finset.mem_range.mp (Finset.mem_product.mp h1).2
      have hm2 := Finset.mem_range.mp (Finset.mem_product.mp h2).2
      dsimp only at he
      have hq1 : (kMain * k1 + m1) / kMain = k1 := by rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt hm1, Nat.add_zero]
      have hq2 : (kMain * k2 + m2) / kMain = k2 := by rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt hm2, Nat.add_zero]
      have ek : k1 = k2 := by rw [← hq1, ← hq2, he]
      subst ek; exact Prod.ext rfl (by omega)
    · intro slot hs_m
      have hsl := Finset.mem_range.mp hs_m
      refine ⟨(slot / kMain, slot % kMain),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hsl)),
          Finset.mem_range.mpr (Nat.mod_lt slot hk0)⟩, Nat.div_add_mod slot kMain⟩
    · intro ⟨k, m⟩ hp
      obtain ⟨hk, hm⟩ := Finset.mem_product.mp hp
      have hk' := Finset.mem_range.mp hk; have hm' := Finset.mem_range.mp hm
      have hlt : kMain * k + m < dLane * kMain := by
        have h1 : kMain * k + m < kMain * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have h2 : kMain * (k + 1) ≤ kMain * dLane := Nat.mul_le_mul_left kMain (by omega)
        have h3 : kMain * dLane = dLane * kMain := Nat.mul_comm _ _
        omega
      have hinv : rcmInv dLane kMain (kMain * k + m) = k + dLane * m := by
        unfold rcmInv; simp only [hlt, ite_true]
        rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt hm', Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hm']
      rw [hinv, Nat.mul_assoc, ← pow_add]
      congr 2; dsimp only [wPass]; ring
  have hpart2 : (∑ k ∈ Finset.range remCnt,
      binSlotModCount s0 s1 q (wPass + (0 + k)) * 2 ^ (dLane * wPass + dLane * (0 + k))) =
      packW dLane remCnt (fun j => binSlotModCount s0 s1 q (wPass + j)) <<< (dLane * (dLane * kMain)) := by
    rw [Nat.shiftLeft_eq]; unfold packW; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.zero_add, ← pow_mul, Nat.mul_assoc, ← pow_add]; congr 2; dsimp only [wPass]; ring
  rw [hpart1, hpart2, packW_append, hrem]
  unfold packW; refine Finset.sum_congr rfl fun slot _ => ?_
  dsimp only; congr 1
  by_cases hlt : slot < dLane * kMain
  · simp [hlt]
  · simp only [hlt, ite_false]; unfold rcmInv; simp only [hlt, ite_false]
    congr 1; dsimp only [wPass]; omega

noncomputable def fTreeRcmP (q2 maxLen dLane remCnt wPass wBin comb comb1 modP sMin sCap : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Option ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Option ℕ)
    (fun B sStart bits =>
      Bool.rec (motive := fun _ => Option ℕ)
        (forceNat (Nat.max sMin (minRaw (slotOfRaw B) sCap)) fun sEnd =>
          Bool.rec (motive := fun _ => Option ℕ) none
            (Bool.rec (motive := fun _ => Option ℕ) none
              (forceNat (Nat.shiftLeft bits (Nat.mod sStart q2)) fun bAl =>
               forceNat (foldRcmMain comb modP wPass dLane (nat_lit 0) bAl (nat_lit 0)) fun r0 =>
               forceNat (foldRcmTail comb1 modP dLane wPass (Nat.mul dLane wPass) remCnt (nat_lit 0) bAl r0) fun r1 =>
                 some r1)
              (Nat.blt (Nat.sub sEnd sStart) maxLen))
            (Nat.ble sStart sEnd))
        (some (nat_lit 0)) (Nat.beq bits (nat_lit 0)))
    (fun d ih B sStart bits =>
      Bool.rec (motive := fun _ => Option ℕ)
        (forceNat (Nat.shiftLeft (nat_lit 1) d) fun half =>
         forceNat (Nat.mul (nat_lit 320) half) fun bBits =>
         forceNat (Nat.land B (allBitsRaw bBits)) fun BL =>
         forceNat (Nat.shiftRight B bBits) fun BR =>
         forceNat (Nat.max sMin (minRaw (slotOfRaw (Nat.shiftRight BL (Nat.sub bBits (nat_lit 320)))) sCap)) fun sMid =>
         Bool.rec (motive := fun _ => Option ℕ) none
           (forceNat (Nat.sub sMid sStart) fun nL =>
            forceNat (Nat.land bits (allBitsRaw nL)) fun bitsL =>
            forceNat (Nat.shiftRight bits nL) fun bitsR =>
            Option.rec (motive := fun _ => Option ℕ) none
              (fun rL =>
                Option.rec (motive := fun _ => Option ℕ) none
                  (fun rR =>
                    Bool.rec (motive := fun _ => Option ℕ)
                      (forceNat (Nat.add rL (Nat.shiftLeft rR (Nat.mul wBin half))) fun res => some res)
                      (some rL) (Nat.beq rR (nat_lit 0)))
                  (ih BR sMid bitsR))
              (ih BL sStart bitsL))
           (Nat.ble sStart sMid))
        (some (nat_lit 0)) (Nat.beq bits (nat_lit 0)))

theorem fTreeRcmP_zero (q2 maxLen dLane remCnt wPass wBin comb comb1 modP sMin sCap B sStart bits : ℕ) :
    fTreeRcmP q2 maxLen dLane remCnt wPass wBin comb comb1 modP sMin sCap 0 B sStart bits =
    Bool.rec (motive := fun _ => Option ℕ)
      (forceNat (Nat.max sMin (minRaw (slotOfRaw B) sCap)) fun sEnd =>
        Bool.rec (motive := fun _ => Option ℕ) none
          (Bool.rec (motive := fun _ => Option ℕ) none
            (forceNat (Nat.shiftLeft bits (Nat.mod sStart q2)) fun bAl =>
             forceNat (foldRcmMain comb modP wPass dLane (nat_lit 0) bAl (nat_lit 0)) fun r0 =>
             forceNat (foldRcmTail comb1 modP dLane wPass (Nat.mul dLane wPass) remCnt (nat_lit 0) bAl r0) fun r1 =>
               some r1)
            (Nat.blt (Nat.sub sEnd sStart) maxLen))
          (Nat.ble sStart sEnd))
      (some (nat_lit 0)) (Nat.beq bits (nat_lit 0)) := rfl

theorem fTreeRcmP_succ (q2 maxLen dLane remCnt wPass wBin comb comb1 modP sMin sCap r B sStart bits : ℕ) :
    fTreeRcmP q2 maxLen dLane remCnt wPass wBin comb comb1 modP sMin sCap (r + 1) B sStart bits =
    Bool.rec (motive := fun _ => Option ℕ)
      (forceNat (Nat.shiftLeft (nat_lit 1) r) fun half =>
       forceNat (Nat.mul (nat_lit 320) half) fun bBits =>
       forceNat (Nat.land B (allBitsRaw bBits)) fun BL =>
       forceNat (Nat.shiftRight B bBits) fun BR =>
       forceNat (Nat.max sMin (minRaw (slotOfRaw (Nat.shiftRight BL (Nat.sub bBits (nat_lit 320)))) sCap)) fun sMid =>
       Bool.rec (motive := fun _ => Option ℕ) none
         (forceNat (Nat.sub sMid sStart) fun nL =>
          forceNat (Nat.land bits (allBitsRaw nL)) fun bitsL =>
          forceNat (Nat.shiftRight bits nL) fun bitsR =>
          Option.rec (motive := fun _ => Option ℕ) none
            (fun rL =>
              Option.rec (motive := fun _ => Option ℕ) none
                (fun rR =>
                  Bool.rec (motive := fun _ => Option ℕ)
                    (forceNat (Nat.add rL (Nat.shiftLeft rR (Nat.mul wBin half))) fun res => some res)
                    (some rL) (Nat.beq rR (nat_lit 0)))
                (fTreeRcmP q2 maxLen dLane remCnt wPass wBin comb comb1 modP sMin sCap r BR sMid bitsR))
            (fTreeRcmP q2 maxLen dLane remCnt wPass wBin comb comb1 modP sMin sCap r BL sStart bitsL))
         (Nat.ble sStart sMid))
      (some (nat_lit 0)) (Nat.beq bits (nat_lit 0)) := rfl

theorem fTreeRcmP_sound {q dLane kMain remCnt nRep sMin sCap : ℕ}
    (hq : 0 < q) (hd2 : 2 ≤ dLane) (hkMain : 0 < kMain)
    (hrem : dLane * kMain + remCnt = 2 * q)
    (hrep : (2 ^ dLane - 2) * (2 * q) + 2 * q ≤ 2 * q * 2 ^ nRep)
    {E : ℕ → ℕ} (hE64 : ∀ k < 512, E k < 2 ^ 64)
    (hE_mono : ∀ i j, i ≤ j → j < 512 → E i ≤ E j) :
    let P := 2 * q
    let wPass := dLane * kMain
    let wBin := dLane * P
    let maxLen := (2 ^ dLane - 2) * P
    let comb := repK nRep (packW dLane kMain (fun _ => 1)) P
    let comb1 := repK nRep 1 P
    let clamp : ℕ → ℕ := fun e => max sMin (min (slotOf e) sCap)
    ∀ (d k0 sStart bits out : ℕ),
      k0 + 2 ^ d ≤ 512 →
      sStart ≤ clamp (E k0) →
      bits < 2 ^ (clamp (E (k0 + 2 ^ d - 1)) - sStart) →
      (∀ i < clamp (E (k0 + 2 ^ d - 1)) - sStart,
        bits.testBit i = true ↔ cutoff < (val6 0 (sStart + i)).minFac) →
      fTreeRcmP P maxLen dLane remCnt wPass wBin comb comb1 (2 ^ P - 1) sMin sCap d
        (packW 320 (2 ^ d) (fun k => E (k0 + k))) sStart bits = some out →
      out = packW wBin (2 ^ d) (fun k =>
        packW dLane P (fun slot =>
          binSlotModCount (if k = 0 then sStart else clamp (E (k0 + k - 1)))
            (clamp (E (k0 + k))) q (rcmInv dLane kMain slot))) ∧
      ∀ k < 2 ^ d, ∀ r < 2 * q,
        binSlotModCount (if k = 0 then sStart else clamp (E (k0 + k - 1)))
          (clamp (E (k0 + k))) q r < 2 ^ dLane - 1 := by
  intro P wPass wBin maxLen comb comb1 clamp d
  induction d with
  | zero =>
    intro k0 sStart bits out hk0 hle hbits_lt hbits_tb hok
    have hpk1 : packW 320 1 (fun k => E (k0 + k)) = E k0 := by simp [packW]
    rw [show (2 ^ 0 : ℕ) = 1 from rfl, hpk1, fTreeRcmP_zero] at hok
    simp only [Nat.pow_zero, Nat.add_sub_cancel] at hbits_lt hbits_tb ⊢
    by_cases hb0 : bits = 0
    · rw [hb0] at hok hbits_tb
      rw [show Nat.beq 0 0 = true from rfl] at hok; dsimp only at hok
      injection hok with hok; subst hok
      refine ⟨?_, ?_⟩
      · symm; simp only [packW, Finset.sum_range_one, pow_zero, Nat.mul_one, ite_true]
        apply Finset.sum_eq_zero; intro slot _
        have hz : binSlotModCount sStart (clamp (E k0)) q (rcmInv dLane kMain slot) = 0 := by
          unfold binSlotModCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro m hm hpair
          obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hm
          have htb := (hbits_tb (m - sStart) (by omega)).mpr (by rw [Nat.add_sub_cancel' hge]; exact hpair.1)
          rw [Nat.zero_testBit] at htb; exact Bool.noConfusion htb
        simp [hz]
      · intro k hk r _
        have hk0' : k = 0 := by omega
        subst hk0'; simp only [ite_true, Nat.add_zero]
        have hz : binSlotModCount sStart (clamp (E k0)) q r = 0 := by
          unfold binSlotModCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro m hm hpair
          obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hm
          have htb := (hbits_tb (m - sStart) (by omega)).mpr (by rw [Nat.add_sub_cancel' hge]; exact hpair.1)
          rw [Nat.zero_testBit] at htb; exact Bool.noConfusion htb
        have h4 : 4 ≤ 2 ^ dLane := Nat.pow_le_pow_right (by decide : 0 < 2) hd2
        rw [hz]; omega
    · have hbf : Nat.beq bits 0 = false := by
        cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
      rw [hbf] at hok; dsimp only at hok
      simp only [forceNat_eq, slotOfRaw_eq, minRaw_eq] at hok
      change (Bool.rec (motive := fun _ => Option ℕ) none
        (Bool.rec (motive := fun _ => Option ℕ) none _ (Nat.blt (clamp (E k0) - sStart) maxLen))
        (Nat.ble sStart (clamp (E k0)))) = some out at hok
      rw [Nat.ble_eq.mpr hle] at hok; dsimp only at hok
      cases hlt_len : Nat.blt (clamp (E k0) - sStart) maxLen with
      | false => rw [hlt_len] at hok; simp at hok
      | true =>
        rw [hlt_len] at hok; dsimp only at hok; simp only [forceNat_eq, Option.some.injEq] at hok
        have hlen : clamp (E k0) - sStart < (2 ^ dLane - 2) * P := Nat.blt_eq.mp hlt_len
        have hrep' : clamp (E k0) - sStart + P ≤ P * 2 ^ nRep := by
          dsimp only [P] at hlen ⊢; omega
        have hfr := foldRcm_eq (nRep := nRep) hq rfl hd2 hkMain hrem hle hlen hrep' hbits_lt hbits_tb
        refine ⟨?_, ?_⟩
        · rw [← hok]
          change foldRcmTail comb1 (2 ^ P - 1) dLane wPass (dLane * wPass) remCnt 0 (bits <<< (sStart % P))
              (foldRcmMain comb (2 ^ P - 1) wPass dLane 0 (bits <<< (sStart % P)) 0) = _
          simpa [packW, comb, comb1, wPass, P] using hfr
        · intro k hk r hr
          have hk0' : k = 0 := by omega
          subst hk0'; simp only [ite_true, Nat.add_zero]
          unfold binSlotModCount
          have hP0 : 0 < 2 * q := by omega
          have hsub : ((Finset.Ico sStart (clamp (E k0))).filter fun x => cutoff < (val6 0 x).minFac ∧ x % (2 * q) = r) ⊆
              (Finset.range (2 ^ dLane - 2)).image (fun u => sStart + (r + 2 * q - sStart % (2 * q)) % (2 * q) + 2 * q * u) := by
            intro x hx
            obtain ⟨hxI, _, hxm⟩ := Finset.mem_filter.mp hx
            obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hxI
            set d := (r + 2 * q - sStart % (2 * q)) % (2 * q)
            have hxs0_mod : (x - sStart) % (2 * q) = d := by
              have h1 : (sStart + (x - sStart)) % (2 * q) = r := by rwa [Nat.add_sub_cancel' hge]
              rw [Nat.add_mod] at h1
              have hs0m : sStart % (2 * q) < 2 * q := Nat.mod_lt sStart hP0
              have hxm' : (x - sStart) % (2 * q) < 2 * q := Nat.mod_lt _ hP0
              dsimp only [d]
              by_cases hsum : sStart % (2 * q) + (x - sStart) % (2 * q) < 2 * q
              · rw [Nat.mod_eq_of_lt hsum] at h1
                rw [← h1, show sStart % (2 * q) + (x - sStart) % (2 * q) + 2 * q - sStart % (2 * q) = (x - sStart) % (2 * q) + 2 * q by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hxm']
              · have h2 : (sStart % (2 * q) + (x - sStart) % (2 * q)) % (2 * q) = sStart % (2 * q) + (x - sStart) % (2 * q) - 2 * q := by
                  have : (sStart % (2 * q) + (x - sStart) % (2 * q) - 2 * q) + 2 * q = sStart % (2 * q) + (x - sStart) % (2 * q) := by omega
                  conv_lhs => rw [← this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h2] at h1
                rw [← h1, show sStart % (2 * q) + (x - sStart) % (2 * q) - 2 * q + 2 * q - sStart % (2 * q) = (x - sStart) % (2 * q) by omega,
                  Nat.mod_eq_of_lt hxm']
            refine Finset.mem_image.mpr ⟨(x - sStart) / (2 * q), Finset.mem_range.mpr ?_, ?_⟩
            · have h2 : x - sStart < 2 * q * (2 ^ dLane - 2) := by rw [Nat.mul_comm]; dsimp [P] at hlen; omega
              exact Nat.div_lt_of_lt_mul h2
            · have hdm := Nat.div_add_mod (x - sStart) (2 * q); rw [hxs0_mod] at hdm; omega
          have hcard : ((Finset.Ico sStart (clamp (E k0))).filter fun x => cutoff < (val6 0 x).minFac ∧ x % (2 * q) = r).card ≤ 2 ^ dLane - 2 :=
            (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
          have h4 : 4 ≤ 2 ^ dLane := Nat.pow_le_pow_right (by decide : 0 < 2) hd2
          omega
  | succ r ih =>
    intro k0 sStart bits out hk0 hle0 hbits_lt hbits_tb hok
    have hpow2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    have hle : sStart ≤ clamp (E (k0 + 2 ^ (r + 1) - 1)) := by
      have hEm := hE_mono k0 (k0 + 2 ^ (r + 1) - 1) (by omega) (by omega)
      have hsm := slotOf_mono hEm
      dsimp only [clamp] at hle0 ⊢; omega
    have hE320 : ∀ k < 2 ^ (r + 1), E (k0 + k) < 2 ^ 320 := fun k hk =>
      (hE64 (k0 + k) (by omega)).trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
    by_cases hb0 : bits = 0
    · rw [hb0] at hok hbits_tb
      have hstep : fTreeRcmP P maxLen dLane remCnt wPass wBin comb comb1 (2 ^ P - 1) sMin sCap (r + 1)
          (packW 320 (2 ^ (r + 1)) (fun k => E (k0 + k))) sStart 0 = some 0 := by
        simp [fTreeRcmP]
      rw [hstep, Option.some.injEq] at hok; subst hok
      have hz_all : ∀ k < 2 ^ (r + 1), ∀ res,
          binSlotModCount (if k = 0 then sStart else clamp (E (k0 + k - 1))) (clamp (E (k0 + k))) q res = 0 := by
        intro k hk' res
        unfold binSlotModCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m hm hpair
        obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hm
        have hge_s : sStart ≤ m := by
          by_cases hk0' : k = 0
          · simpa [hk0'] using hge
          · simp only [hk0', ite_false] at hge
            have hEm := hE_mono k0 (k0 + k - 1) (by omega) (by omega)
            have hsm := slotOf_mono hEm
            dsimp only [clamp] at hle0 hge; omega
        have hlt_e : m < clamp (E (k0 + 2 ^ (r + 1) - 1)) := by
          have hm_mono : clamp (E (k0 + k)) ≤ clamp (E (k0 + 2 ^ (r + 1) - 1)) := by
            dsimp only [clamp]
            have hEm := hE_mono (k0 + k) (k0 + 2 ^ (r + 1) - 1) (by omega) (by omega)
            have hsm := slotOf_mono hEm
            omega
          omega
        have htb := (hbits_tb (m - sStart) (by omega)).mpr (by rw [Nat.add_sub_cancel' hge_s]; exact hpair.1)
        rw [Nat.zero_testBit] at htb; exact Bool.noConfusion htb
      refine ⟨?_, ?_⟩
      · symm; unfold packW; apply Finset.sum_eq_zero; intro k hk
        have hk' := Finset.mem_range.mp hk
        have hzero_inner : packW dLane P (fun slot => binSlotModCount (if k = 0 then sStart else clamp (E (k0 + k - 1)))
            (clamp (E (k0 + k))) q (rcmInv dLane kMain slot)) = 0 := by
          unfold packW; apply Finset.sum_eq_zero; intro slot _
          simp [hz_all k hk']
        dsimp only; change packW dLane P _ * _ = 0
        rw [hzero_inner, Nat.zero_mul]
      · intro k hk' res _
        have h4 : 4 ≤ 2 ^ dLane := Nat.pow_le_pow_right (by decide : 0 < 2) hd2
        rw [hz_all k hk' res]; omega
    · have hbf : Nat.beq bits 0 = false := by
        cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
      have hhalf : Nat.shiftLeft 1 r = 2 ^ r := by change 1 <<< r = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hsp := packW_split (w := 320) (A := 2 ^ r) (B := 2 ^ r) (f := fun k => E (k0 + k))
        (fun k hk => hE320 k (by omega))
      rw [← hpow2] at hsp
      have hBL : Nat.land (packW 320 (2 ^ (r + 1)) (fun k => E (k0 + k))) (allBitsRaw (320 * 2 ^ r)) =
          packW 320 (2 ^ r) (fun k => E (k0 + k)) := by
        rw [allBitsRaw_eq, allBits_eq]; exact hsp.1
      have hBR : Nat.shiftRight (packW 320 (2 ^ (r + 1)) (fun k => E (k0 + k))) (320 * 2 ^ r) =
          packW 320 (2 ^ r) (fun k => E (k0 + 2 ^ r + k)) := by
        have h1 := hsp.2; simpa [Nat.add_assoc] using h1
      have hlast : Nat.shiftRight (packW 320 (2 ^ r) (fun k => E (k0 + k))) (320 * 2 ^ r - 320) = E (k0 + 2 ^ r - 1) := by
        have hsub : 320 * 2 ^ r - 320 = 320 * (2 ^ r - 1) := by
          have : 320 * (2 ^ r - 1) + 320 = 320 * (2 ^ r - 1 + 1) := by ring
          rw [show 2 ^ r - 1 + 1 = 2 ^ r by omega] at this; omega
        rw [hsub]
        have hg := packW_get (w := 320) (L := 2 ^ r) (show 2 ^ r - 1 < 2 ^ r by omega)
          (fun k hk => hE320 k (by omega))
        have hlt_top : packW 320 (2 ^ r) (fun k => E (k0 + k)) < 2 ^ (320 * (2 ^ r - 1) + 320) := by
          rw [show 320 * (2 ^ r - 1) + 320 = 320 * 2 ^ r by omega]
          exact packW_lt (fun k hk => hE320 k (by omega))
        have hsr_lt : packW 320 (2 ^ r) (fun k => E (k0 + k)) >>> (320 * (2 ^ r - 1)) < 2 ^ 320 := by
          rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact hlt_top
        change packW 320 (2 ^ r) (fun k => E (k0 + k)) >>> (320 * (2 ^ r - 1)) = _
        rw [← Nat.mod_eq_of_lt hsr_lt, ← Nat.and_two_pow_sub_one_eq_mod, hg]
        exact congrArg E (by omega)
      rw [fTreeRcmP_succ, hbf] at hok; dsimp only at hok
      rw [forceNat_eq, hhalf, forceNat_eq, show Nat.mul 320 (2 ^ r) = 320 * 2 ^ r from rfl,
        forceNat_eq, hBL, forceNat_eq, hBR,
        show Nat.sub (320 * 2 ^ r) 320 = 320 * 2 ^ r - 320 from rfl,
        hlast, slotOfRaw_eq, minRaw_eq, forceNat_eq] at hok
      set sMid := clamp (E (k0 + 2 ^ r - 1))
      cases hble : Nat.ble sStart sMid with
      | false =>
        rw [hble] at hok; dsimp only at hok; cases hok
      | true =>
        rw [hble] at hok; dsimp only at hok
        rw [forceNat_eq, forceNat_eq, forceNat_eq] at hok
        have hle_mid : sStart ≤ sMid := Nat.ble_eq.mp hble
        have hmid_le_end : sMid ≤ clamp (E (k0 + 2 ^ (r + 1) - 1)) := by
          dsimp only [sMid, clamp]
          have hEm := hE_mono (k0 + 2 ^ r - 1) (k0 + 2 ^ (r + 1) - 1) (by omega) (by omega)
          have hsm := slotOf_mono hEm
          omega
        set nL := sMid - sStart
        set bitsL := Nat.land bits (allBitsRaw nL)
        set bitsR := Nat.shiftRight bits nL
        have hbitsL_lt : bitsL < 2 ^ nL := by
          dsimp only [bitsL]; rw [allBitsRaw_eq]; exact subF_lt
        have hbitsR_lt : bitsR < 2 ^ (clamp (E (k0 + 2 ^ (r + 1) - 1)) - sMid) := by
          dsimp only [bitsR]; change bits >>> nL < _; rw [Nat.shiftRight_eq_div_pow]
          apply Nat.div_lt_of_lt_mul; rw [← pow_add, show nL + (clamp (E (k0 + 2 ^ (r + 1) - 1)) - sMid) =
            clamp (E (k0 + 2 ^ (r + 1) - 1)) - sStart by omega]; exact hbits_lt
        have hbitsL_tb : ∀ i < nL, bitsL.testBit i = true ↔ cutoff < (val6 0 (sStart + i)).minFac := fun i hi => by
          dsimp only [bitsL]; change (bits &&& allBits nL).testBit i = true ↔ _
          rw [allBits_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
          exact hbits_tb i (by omega)
        have hbitsR_tb : ∀ i < clamp (E (k0 + 2 ^ (r + 1) - 1)) - sMid,
            bitsR.testBit i = true ↔ cutoff < (val6 0 (sMid + i)).minFac := fun i hi => by
          dsimp only [bitsR]; change (bits >>> nL).testBit i = true ↔ _
          rw [Nat.testBit_shiftRight, show sMid + i = sStart + (nL + i) by omega]
          exact hbits_tb (nL + i) (by omega)
        change Option.rec none
          (fun rL => Option.rec none
            (fun rR => Bool.rec (forceNat (rL.add (rR.shiftLeft (wBin.mul (2 ^ r)))) fun res => some res) (some rL) (rR.beq 0))
            (fTreeRcmP P maxLen dLane remCnt wPass wBin comb comb1 (2 ^ P - 1) sMin sCap r
              (packW 320 (2 ^ r) fun k => E (k0 + 2 ^ r + k)) sMid bitsR))
          (fTreeRcmP P maxLen dLane remCnt wPass wBin comb comb1 (2 ^ P - 1) sMin sCap r
            (packW 320 (2 ^ r) fun k => E (k0 + k)) sStart bitsL) = some out at hok
        cases hL : fTreeRcmP P maxLen dLane remCnt wPass wBin comb comb1 (2 ^ P - 1) sMin sCap r
            (packW 320 (2 ^ r) (fun k => E (k0 + k))) sStart bitsL with
        | none => rw [hL] at hok; dsimp only at hok; cases hok
        | some rL =>
          rw [hL] at hok; dsimp only at hok
          cases hR : fTreeRcmP P maxLen dLane remCnt wPass wBin comb comb1 (2 ^ P - 1) sMin sCap r
              (packW 320 (2 ^ r) (fun k => E (k0 + 2 ^ r + k))) sMid bitsR with
          | none => rw [hR] at hok; dsimp only at hok; cases hok
          | some rR =>
            rw [hR] at hok; dsimp only at hok
            obtain ⟨hL_val, hL_cnt⟩ := ih k0 sStart bitsL rL (by omega) hle0 hbitsL_lt hbitsL_tb hL
            have hmid_le_k0 : sMid ≤ clamp (E (k0 + 2 ^ r)) := by
              dsimp only [sMid, clamp]
              have hEm := hE_mono (k0 + 2 ^ r - 1) (k0 + 2 ^ r) (by omega) (by omega)
              have hsm := slotOf_mono hEm; omega
            obtain ⟨hR_val, hR_cnt⟩ := ih (k0 + 2 ^ r) sMid bitsR rR (by omega) hmid_le_k0
              (by simpa [show k0 + 2 ^ r + 2 ^ r - 1 = k0 + 2 ^ (r + 1) - 1 by omega] using hbitsR_lt)
              (by simpa [show k0 + 2 ^ r + 2 ^ r - 1 = k0 + 2 ^ (r + 1) - 1 by omega] using hbitsR_tb) hR
            have hout_eq : out = rL + (rR <<< (wBin * 2 ^ r)) := by
              by_cases hrR0 : rR = 0
              · rw [hrR0] at hok ⊢
                rw [show Nat.beq 0 0 = true from rfl] at hok; dsimp only at hok
                cases hok; simp
              · have hrf : Nat.beq rR 0 = false := by
                  cases h : Nat.beq rR 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hrR0
                rw [hrf] at hok; dsimp only at hok; rw [forceNat_eq] at hok
                cases hok; rfl
            refine ⟨?_, ?_⟩
            · rw [hout_eq, hL_val, hR_val, packW_append, ← hpow2]
              unfold packW; refine Finset.sum_congr rfl fun k hk => ?_
              have hk' := Finset.mem_range.mp hk
              dsimp only; refine congrArg (· * (2 ^ wBin) ^ k) ?_
              by_cases hkr : k < 2 ^ r
              · simp only [hkr, ite_true]
              · simp only [hkr, ite_false]
                by_cases hk2r : k = 2 ^ r
                · subst hk2r
                  have hne : 2 ^ r ≠ 0 := by positivity
                  simp only [hne, ite_false, Nat.sub_self, ite_true, Nat.add_zero, sMid]
                · have hne1 : k ≠ 0 := by omega
                  have hne2 : k - 2 ^ r ≠ 0 := by omega
                  simp only [hne1, hne2, ite_false]
                  rw [show k0 + 2 ^ r + (k - 2 ^ r) - 1 = k0 + k - 1 by omega,
                    show k0 + 2 ^ r + (k - 2 ^ r) = k0 + k by omega]
            · intro k hk' res hres
              by_cases hkr : k < 2 ^ r
              · exact hL_cnt k hkr res hres
              · have hc := hR_cnt (k - 2 ^ r) (by omega) res hres
                by_cases hk2r : k = 2 ^ r
                · subst hk2r
                  have hne : 2 ^ r ≠ 0 := by positivity
                  simpa [hne, sMid] using hc
                · have hne1 : k ≠ 0 := by omega
                  have hne2 : k - 2 ^ r ≠ 0 := by omega
                  simp only [hne2, ite_false] at hc
                  simp only [hne1, ite_false]
                  simpa [show k0 + 2 ^ r + (k - 2 ^ r) - 1 = k0 + k - 1 by omega,
                    show k0 + 2 ^ r + (k - 2 ^ r) = k0 + k by omega] using hc


/-! ### Part 3B: `validDlog`, `remapCompactGo`, and `dlog_foldl_eq_binRoughCountRange` (General `GrpDesc`!) -/

def validDlog (G : GrpDesc) (dlog : List (ℕ × ℕ)) : Bool :=
  Nat.blt 2 G.q && Nat.ble G.q 105 &&
  Nat.blt 0 G.m1 && Nat.blt 0 G.m2 && Nat.blt 0 G.m3 &&
  Nat.beq G.phi (Nat.mul (Nat.mul G.m1 G.m2) G.m3) &&
  Nat.beq (Nat.mod (G.g1 ^ G.m1) G.q) 1 &&
  Nat.beq (Nat.mod (G.g2 ^ G.m2) G.q) 1 &&
  Nat.beq (Nat.mod (G.g3 ^ G.m3) G.q) 1 &&
  Nat.ble dlog.length (Nat.mul 2 G.q) &&
  dlog.all (fun p => Nat.blt p.1 (Nat.mul 2 G.q) && Nat.blt p.2 G.phi &&
    Nat.beq (Nat.mod (val6 0 p.1) G.q) (grpRes G p.2) &&
    Nat.beq (Nat.gcd (val6 0 p.1) G.q) 1) &&
  natEvery (fun r =>
    if Nat.beq (Nat.gcd (val6 0 r) G.q) 1 then
      Nat.beq (dlog.countP (fun p => Nat.beq p.1 r)) 1
    else true) (Nat.mul 2 G.q) 0 &&
  natEvery (fun j1 =>
    natEvery (fun j2 =>
      Nat.beq j1 j2 || !(Nat.beq (grpRes G j1) (grpRes G j2))) G.phi 0) G.phi 0 &&
  natEvery (fun j => Nat.beq (Nat.gcd (grpRes G j) G.q) 1) G.phi 0 &&
  natEvery (fun a =>
    if Nat.beq (Nat.gcd a G.q) 1 then
      natAny (fun j => Nat.beq (grpRes G j) a) G.phi 0
    else true) G.q 0

theorem validDlog_facts {G : GrpDesc} {dlog : List (ℕ × ℕ)} (hv : validDlog G dlog = true) :
    GrpOK G ∧ G.q ≤ 105 ∧
    (∀ p ∈ dlog, p.1 < 2 * G.q ∧ p.2 < G.phi ∧ val6 0 p.1 % G.q = grpRes G p.2 ∧ Nat.Coprime (val6 0 p.1) G.q) ∧
    (∀ r < 2 * G.q, Nat.Coprime (val6 0 r) G.q → dlog.countP (fun p => Nat.beq p.1 r) = 1) ∧
    (∀ j1 < G.phi, ∀ j2 < G.phi, grpRes G j1 = grpRes G j2 → j1 = j2) ∧
    (∀ j < G.phi, Nat.Coprime (grpRes G j) G.q) ∧
    (∀ a < G.q, Nat.Coprime a G.q → ∃ j < G.phi, grpRes G j = a) := by
  unfold validDlog at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, List.all_eq_true, Bool.not_eq_true'] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq2, hq105⟩, hm1⟩, hm2⟩, hm3⟩, hphi⟩, hg1⟩, hg2⟩, hg3⟩, _⟩, hall⟩, huniq⟩, hinj⟩, hcop⟩, hsurj⟩ := hv
  refine ⟨⟨hq2, hm1, hm2, hm3, hphi, hg1, hg2, hg3⟩, hq105, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h := hall p hp
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · intro r hr hcopr
    have h := natEvery_cover _ (2 * G.q) 0 huniq r (Nat.zero_le _) (by omega)
    dsimp only at h
    have h1 : Nat.gcd (val6 0 r) G.q = 1 := hcopr
    rw [if_pos h1] at h; exact Nat.eq_of_beq_eq_true h
  · intro j1 hj1 j2 hj2 hmod
    have h1 := natEvery_cover _ G.phi 0 hinj j1 (Nat.zero_le _) (by omega)
    have h2 := natEvery_cover _ G.phi 0 h1 j2 (Nat.zero_le _) (by omega)
    dsimp only at h2
    simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h2
    rcases h2 with h | h
    · exact h
    · have h' : Nat.beq (grpRes G j1) (grpRes G j2) = true := Nat.beq_eq.mpr hmod
      rw [h'] at h; exact Bool.noConfusion h
  · intro j hj
    have h := natEvery_cover _ G.phi 0 hcop j (Nat.zero_le _) (by omega)
    dsimp only at h; exact Nat.eq_of_beq_eq_true h
  · intro a ha hcopa
    have h := natEvery_cover _ G.q 0 hsurj a (Nat.zero_le _) (by omega)
    dsimp only at h
    have h1 : Nat.gcd a G.q = 1 := hcopa
    rw [if_pos h1] at h
    obtain ⟨j, _, hjlt, hjeq⟩ := (natAny_iff _ G.phi 0).mp h
    exact ⟨j, by omega, Nat.eq_of_beq_eq_true hjeq⟩

theorem validDlog_surj {G : GrpDesc} {dlog : List (ℕ × ℕ)} (hv : validDlog G dlog = true)
    {a : ℕ} (haq : a < G.q) (hcop : a.Coprime G.q) :
    ∃ j < G.phi, grpRes G j = a :=
  (validDlog_facts hv).2.2.2.2.2.2 a haq hcop

noncomputable def remapCompactGo (maskLaneRaw : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | (srcBit, dstBit) :: rest, Btree, acc =>
    forceNat (Nat.land (Nat.shiftRight Btree srcBit) maskLaneRaw) fun ext =>
    forceNat (Nat.add acc (Nat.shiftLeft ext dstBit)) fun acc' =>
      remapCompactGo maskLaneRaw rest Btree acc'

theorem remapCompactGo_eq {G : GrpDesc} {dLane kMain N : ℕ}
    (hG : GrpOK G) (hd : 0 < dLane) (hk0 : 0 < kMain) (hdk : dLane * kMain ≤ 2 * G.q)
    (hN : N ≤ 512) (h8w : 8 * grpM G ≤ dLane * (2 * G.q))
    {cnt : ℕ → ℕ → ℕ} (hcnt : ∀ k < N, ∀ r < 2 * G.q, cnt k r < 2 ^ dLane) :
    let wBin := dLane * (2 * G.q)
    let M := grpM G
    let Btree := packW wBin N (fun k => packW dLane (2 * G.q) (fun slot => cnt k (rcmInv dLane kMain slot)))
    ∀ (dlog : List (ℕ × ℕ)) (accFn : ℕ → ℕ → ℕ),
      (∀ p ∈ dlog, p.1 < 2 * G.q ∧ p.2 < G.phi) →
      (∀ k < N, ∀ j < M, accFn k j + (dlog.filter (fun p => grpKIdx G p.2 == j)).foldl (fun s p => s + cnt k p.1) 0 < 2 ^ 8) →
      remapCompactGo (repK 9 (2 ^ dLane - 1) wBin)
        (dlog.map fun p => (rcmBitPos dLane kMain p.1, 8 * grpKIdx G p.2))
        Btree (packW wBin N (fun k => packW 8 M (accFn k))) =
        packW wBin N (fun k => packW 8 M (fun j =>
          accFn k j + (dlog.filter (fun p => grpKIdx G p.2 == j)).foldl (fun s p => s + cnt k p.1) 0)) := by
  have hq : 0 < G.q := by have := hG.1; omega
  intro wBin M Btree dlog
  induction dlog with
  | nil => intro accFn _ _; simp [remapCompactGo]
  | cons p rest ih =>
    rcases p with ⟨r, j0⟩
    intro accFn hp hlt
    have hr : r < 2 * G.q := (hp (r, j0) List.mem_cons_self).1
    have hj0_phi : j0 < G.phi := (hp (r, j0) List.mem_cons_self).2
    have hk0_M : grpKIdx G j0 < M := grpKIdx_lt hG hj0_phi
    have hslot_lt : rcmSlotOf dLane kMain r < 2 * G.q := rcmSlotOf_lt hd hdk hr
    have hB_lt : ∀ k < N, packW dLane (2 * G.q) (fun slot => cnt k (rcmInv dLane kMain slot)) < 2 ^ wBin := fun k hk =>
      packW_lt (fun slot hs => hcnt k hk _ (rcmInv_lt hk0 hdk hs))
    have hch : Nat.land (Nat.shiftRight Btree (rcmBitPos dLane kMain r)) (repK 9 (2 ^ dLane - 1) wBin) =
        packW wBin N (fun k => cnt k r) := by
      have hpos_le : rcmBitPos dLane kMain r + dLane ≤ wBin := by
        unfold rcmBitPos; dsimp only [wBin]
        have h1 : dLane * (rcmSlotOf dLane kMain r + 1) ≤ dLane * (2 * G.q) := Nat.mul_le_mul_left dLane (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1; exact h1
      change ((Btree >>> rcmBitPos dLane kMain r) &&& repK 9 (2 ^ dLane - 1) wBin) = _
      rw [packW_shiftRight_and_repK_eq (by dsimp [wBin]; positivity) hpos_le (by omega) hB_lt]
      unfold packW; refine Finset.sum_congr rfl fun k hk => ?_
      congr 1; unfold rcmBitPos
      have hg := packW_get (w := dLane) (L := 2 * G.q) hslot_lt
        (fun slot hs => hcnt k (Finset.mem_range.mp hk) _ (rcmInv_lt hk0 hdk hs))
      dsimp only; change (packW dLane (2 * G.q) fun slot => cnt k (rcmInv dLane kMain slot)) >>> (dLane * rcmSlotOf dLane kMain r) &&& 2 ^ dLane - 1 = _
      rw [hg, rcmInv_rcmSlotOf hd hk0]
    have hsh : Nat.shiftLeft (packW wBin N (fun k => cnt k r)) (8 * grpKIdx G j0) =
        packW wBin N (fun k => packW 8 M (fun j => if j = grpKIdx G j0 then cnt k r else 0)) := by
      change (packW wBin N (fun k => cnt k r) <<< (8 * grpKIdx G j0)) = _
      rw [Nat.shiftLeft_eq]; unfold packW; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsingle : (∑ j ∈ Finset.range M, (if j = grpKIdx G j0 then cnt k r else 0) * (2 ^ 8) ^ j) =
          cnt k r * (2 ^ 8) ^ (grpKIdx G j0) := by
        rw [Finset.sum_eq_single (grpKIdx G j0)]
        · simp
        · intro j _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk0_M) hnot
      dsimp only; rw [hsingle, ← pow_mul, Nat.mul_right_comm, pow_mul]
    simp only [List.map_cons, remapCompactGo, forceNat_eq]
    rw [hch, hsh]
    change remapCompactGo (repK 9 (2 ^ dLane - 1) wBin)
      (rest.map fun p => (rcmBitPos dLane kMain p.1, 8 * grpKIdx G p.2)) Btree
      (packW wBin N (fun k => packW 8 M (accFn k)) +
       packW wBin N (fun k => packW 8 M (fun j => if j = grpKIdx G j0 then cnt k r else 0))) = _
    rw [packW_add]
    have hinner : packW wBin N (fun k => packW 8 M (accFn k) +
        packW 8 M (fun j => if j = grpKIdx G j0 then cnt k r else 0)) =
        packW wBin N (fun k => packW 8 M (fun j => accFn k j + if j = grpKIdx G j0 then cnt k r else 0)) := by
      change ∑ k ∈ Finset.range N, _ = ∑ k ∈ Finset.range N, _
      refine Finset.sum_congr rfl fun k _ => by dsimp only; rw [packW_add]
    rw [hinner]
    have hfold_add : ∀ (l : List (ℕ × ℕ)) (a b : ℕ) (f : ℕ × ℕ → ℕ),
        l.foldl (fun s x => s + f x) (a + b) = a + l.foldl (fun s x => s + f x) b := by
      intro l; induction l with
      | nil => intros; rfl
      | cons x xs ihl => intro a b f; simp only [List.foldl_cons, Nat.add_assoc]; exact ihl a (b + f x) f
    have hstep_eq : ∀ k j, (accFn k j + if j = grpKIdx G j0 then cnt k r else 0) +
        (rest.filter (fun p => grpKIdx G p.2 == j)).foldl (fun s p => s + cnt k p.1) 0 =
        accFn k j + (((r, j0) :: rest).filter (fun p => grpKIdx G p.2 == j)).foldl (fun s p => s + cnt k p.1) 0 := by
      intro k j
      by_cases hjj : j = grpKIdx G j0
      · subst hjj
        simp only [ite_true, List.filter_cons, beq_self_eq_true, cond_true, List.foldl_cons, Nat.zero_add]
        have hfa := hfold_add (rest.filter (fun p => grpKIdx G p.2 == grpKIdx G j0)) (cnt k r) 0 (fun p => cnt k p.1)
        rw [Nat.add_zero] at hfa; rw [hfa, Nat.add_assoc]
      · have hbeq : (grpKIdx G j0 == j) = false := beq_false_of_ne (Ne.symm hjj)
        simp [hjj, hbeq]
    rw [ih (fun k j => accFn k j + if j = grpKIdx G j0 then cnt k r else 0)
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun k hk j hj => by rw [hstep_eq k j]; exact hlt k hk j hj)]
    unfold packW; refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; exact hstep_eq k j

theorem foldl_add_eq_sum_map {α : Type} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f x), Nat.add_assoc]

theorem list_sum_map_of_countP {α : Type} (l : List α) (f : α → ℕ) (S : Finset ℕ) (key : α → ℕ)
    (hmem : ∀ x ∈ l, key x ∈ S)
    (huniq : ∀ k ∈ S, l.countP (fun x => Nat.beq (key x) k) = 1)
    (hf : ∀ x ∈ l, ∀ y ∈ l, key x = key y → f x = f y)
    (g : ℕ → ℕ) (hg : ∀ x ∈ l, f x = g (key x)) :
    (l.map f).sum = ∑ k ∈ S, g k := by
  have hnodup : (l.map key).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro k
    by_cases hk : k ∈ S
    · have hc := huniq k hk
      have heq_gen : ∀ l' : List α, List.count k (l'.map key) = l'.countP (fun x => Nat.beq (key x) k) := by
        intro l'; induction l' with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.count_cons, List.countP_cons]
          by_cases h : key a = k
          · simp [h, ih]
          · have h1 : (key a == k) = false := beq_false_of_ne h
            have h2 : (k == key a) = false := beq_false_of_ne (Ne.symm h)
            have h3 : (key a).beq k = false := by
              cases hb : (key a).beq k
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true hb) h
            simp [h1, h2, h3, ih]
      rw [heq_gen l, hc]
    · have : k ∉ l.map key := by
        intro h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact hk (hmem x hx)
      rw [List.count_eq_zero.mpr this]; omega
  have hset : (l.map key).toFinset = S := by
    ext k; rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hmem x hx
    · intro hk
      have hc := huniq k hk
      have hpos : 0 < l.countP (fun x => Nat.beq (key x) k) := by omega
      obtain ⟨x, hx, hbeq⟩ := List.countP_pos_iff.mp hpos
      exact ⟨x, hx, Nat.eq_of_beq_eq_true hbeq⟩
  have hmap : l.map f = (l.map key).map g := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => hg x hx
  rw [hmap, ← hset, List.sum_toFinset _ hnodup]

theorem dlog_foldl_eq_binRoughCountRange {sMin sMax R b0 t j E0 E1 : ℕ} {G : GrpDesc} {dlog : List (ℕ × ℕ)}
    (hR : 0 < R) (hsm : sMin ≤ sMax) (hv : validDlog G dlog = true) (hj : j < G.phi)
    (h0a : ((E0 - 1 : ℕ) : ℝ) < Real.exp (((b0 + t : ℕ) : ℝ) / (R : ℝ)))
    (h0b : Real.exp (((b0 + t : ℕ) : ℝ) / (R : ℝ)) < (E0 : ℝ))
    (h1a : ((E1 - 1 : ℕ) : ℝ) < Real.exp (((b0 + t + 1 : ℕ) : ℝ) / (R : ℝ)))
    (h1b : Real.exp (((b0 + t + 1 : ℕ) : ℝ) / (R : ℝ)) < (E1 : ℝ)) :
    let s0 := max sMin (min (slotOf E0) sMax)
    let s1 := max sMin (min (slotOf E1) sMax)
    (dlog.filter (fun p => p.2 == j)).foldl (fun s p => s + binSlotModCount s0 s1 G.q p.1) 0 =
      binRoughCountRange sMin sMax R b0 G t j := by
  intro s0 s1
  obtain ⟨hG, _, hp_ok, hr_uniq, hinj, hcop_j, _⟩ := validDlog_facts hv
  have hq2 := hG.1
  let S_r : Finset ℕ := (Finset.range (2 * G.q)).filter fun r => val6 0 r % G.q = grpRes G j
  have hsum_list : (dlog.filter (fun p => p.2 == j)).foldl (fun s p => s + binSlotModCount s0 s1 G.q p.1) 0 =
      ∑ r ∈ S_r, binSlotModCount s0 s1 G.q r := by
    rw [foldl_add_eq_sum_map, Nat.zero_add]
    refine list_sum_map_of_countP (dlog.filter fun p => p.2 == j) (fun p => binSlotModCount s0 s1 G.q p.1)
      S_r Prod.fst ?_ ?_ (fun _ _ _ _ h => by rw [h]) (binSlotModCount s0 s1 G.q) (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hpd, hpe⟩ := List.mem_filter.mp hp
      have hpj : p.2 = j := eq_of_beq hpe
      obtain ⟨hr2q, _, hmod, _⟩ := hp_ok p hpd
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2q, by rw [hmod, hpj]⟩
    · intro r hr
      obtain ⟨hr2q, hmod⟩ := Finset.mem_filter.mp hr
      have hrlt := Finset.mem_range.mp hr2q
      have hcopr : Nat.Coprime (val6 0 r) G.q := by
        have h1 := hcop_j j hj
        rw [← hmod] at h1
        unfold Nat.Coprime at h1 ⊢; rw [Nat.gcd_comm, Nat.gcd_rec]; exact h1
      have hc1 := hr_uniq r hrlt hcopr
      have hcount_eq : (dlog.filter fun p => p.2 == j).countP (fun p => Nat.beq p.1 r) =
          dlog.countP (fun p => Nat.beq p.1 r) := by
        have hsub : ∀ l : List (ℕ × ℕ),
            (∀ p ∈ l, p.2 < G.phi ∧ val6 0 p.1 % G.q = grpRes G p.2) →
            (l.filter fun p => p.2 == j).countP (fun p => Nat.beq p.1 r) =
            l.countP (fun p => Nat.beq p.1 r) := by
          intro l; induction l with
          | nil => intros; rfl
          | cons y ys ihl =>
            intro hy
            have hy0 := hy y List.mem_cons_self
            have hys := ihl fun p hp => hy p (List.mem_cons_of_mem _ hp)
            simp only [List.filter_cons, List.countP_cons]
            by_cases hyr : y.1 = r
            · have hyj : y.2 = j := hinj y.2 hy0.1 j hj (by rw [← hy0.2, hyr, hmod])
              simp [hyj, hyr, Nat.beq_eq, hys]
            · have hbf : Nat.beq y.1 r = false := by
                cases h : Nat.beq y.1 r with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hyr
              by_cases hyj : (y.2 == j) = true <;> simp [hyj, hbf, hys]
        exact hsub dlog (fun p hp => ⟨(hp_ok p hp).2.1, (hp_ok p hp).2.2.1⟩)
      rw [hcount_eq, hc1]
  rw [hsum_list]
  have hval6_mod : ∀ m, val6 0 m % G.q = val6 0 (m % (2 * G.q)) % G.q := fun m => by
    have hdiv := Nat.div_add_mod m (2 * G.q)
    have hpar : m % 2 = (m % (2 * G.q)) % 2 := (Nat.mod_mod_of_dvd m ⟨G.q, rfl⟩).symm
    have hv' : val6 0 m = val6 0 (m % (2 * G.q)) + 6 * G.q * (m / (2 * G.q)) := by
      unfold val6; rw [hpar]
      have h3 : 3 * m = 3 * (2 * G.q * (m / (2 * G.q)) + m % (2 * G.q)) := congrArg (3 * ·) hdiv.symm
      rw [h3]; ring
    rw [hv', show 6 * G.q * (m / (2 * G.q)) = G.q * (6 * (m / (2 * G.q))) by ring, Nat.add_mul_mod_self_left]
  have hcard_union : (∑ r ∈ S_r, binSlotModCount s0 s1 G.q r) =
      ((Finset.Ico s0 s1).filter fun m => cutoff < (val6 0 m).minFac ∧ val6 0 m % G.q = grpRes G j).card := by
    unfold binSlotModCount
    rw [← Finset.card_biUnion]
    · congr 1; ext m
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, S_r]
      constructor
      · rintro ⟨r, ⟨_, hrm⟩, hmI, hrough, hmr⟩
        exact ⟨hmI, hrough, by rw [hval6_mod m, hmr, hrm]⟩
      · rintro ⟨hmI, hrough, hmq⟩
        exact ⟨m % (2 * G.q), ⟨Nat.mod_lt m (by omega), by rw [← hval6_mod m, hmq]⟩, hmI, hrough, rfl⟩
    · intro r1 _ r2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro m h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  rw [hcard_union]; unfold binRoughCountRange
  congr 1; ext m
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hge, hlt⟩, hrough, hmod⟩
    have hm_ge_min : sMin ≤ m := le_trans (Nat.le_max_left _ _) hge
    have hm_lt_max : m < sMax := lt_of_lt_of_le hlt (max_le hsm (Nat.min_le_right _ _))
    have hm_ge_E0 : slotOf E0 ≤ m := by
      have : min (slotOf E0) sMax ≤ m := le_trans (Nat.le_max_right _ _) hge
      omega
    have hm_lt_E1 : m < slotOf E1 := by
      have : m < max sMin (min (slotOf E1) sMax) := hlt
      by_contra hge1
      have hmin1 : min (slotOf E1) sMax ≤ m := le_trans (Nat.min_le_left _ _) (by omega)
      have : max sMin (min (slotOf E1) sMax) ≤ m := max_le hm_ge_min hmin1
      omega
    have hv_ge : E0 ≤ val6 0 m := by
      by_contra hlt0; exact absurd ((val6_lt_iff_slotOf m E0).mp (by omega)) (by omega)
    have hv_lt : val6 0 m < E1 := (val6_lt_iff_slotOf m E1).mpr hm_lt_E1
    have hv1 : 1 ≤ val6 0 m := by unfold val6; omega
    exact ⟨⟨hm_ge_min, hm_lt_max⟩, hrough, (logBin_eq_iff hR hv1 h0a h0b h1a h1b).mpr ⟨hv_ge, hv_lt⟩, hmod⟩
  · rintro ⟨⟨hge_min, hlt_max⟩, hrough, hbin, hmod⟩
    have hv1 : 1 ≤ val6 0 m := by unfold val6; omega
    obtain ⟨hv_ge, hv_lt⟩ := (logBin_eq_iff hR hv1 h0a h0b h1a h1b).mp hbin
    have hm_ge_E0 : slotOf E0 ≤ m := by
      by_contra hlt0; have := (val6_lt_iff_slotOf m E0).mpr (by omega); omega
    have hm_lt_E1 : m < slotOf E1 := (val6_lt_iff_slotOf m E1).mp hv_lt
    exact ⟨⟨by dsimp only [s0]; omega, by dsimp only [s1]; omega⟩, hrough, hmod⟩

end TA31D
