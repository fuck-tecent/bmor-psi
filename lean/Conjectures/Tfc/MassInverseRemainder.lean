import Mathlib

private theorem massPowGap {w v r : ℝ} (hw : 0 < w) (hv : 0 < v) (hr : 1 ≤ r) :
    v ^ r - w ^ r ≤ r * (v - w) * v ^ (r - 1) := by
  have hs : -1 ≤ w / v - 1 := by linarith only [div_pos hw hv]
  have h := one_add_mul_self_le_rpow_one_add hs hr
  rw [show 1 + (w / v - 1) = w / v by ring, Real.div_rpow hw.le hv.le] at h
  have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hv r)).mp h
  have he : (1 + r * (w / v - 1)) * v ^ r =
      v ^ r - r * (v - w) * (v ^ r / v) := by
    field_simp
    ring
  rw [he] at hmul
  rw [Real.rpow_sub_one hv.ne']
  linarith only [hmul]

set_option maxHeartbeats 800000 in
theorem Conjectures.Tfc.MassInverseRemainder : (by
    classical
    exact
    ∀ p q : ℝ, 1 < p → p < 2 → 2 < q → q < p+1 →
    let a := 2-p;
    let b := q-p;
    let β := p/b;
    let η := (q-2)/b;
    let ν := β-η;
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
      let v := u^a+u^b;
      let d := p*u^(p-1)/(a*u^(a-1)+b*u^(b-1));
      |u^p-v^β| ≤ C*v^ν ∧ |d-β*v^(β-1)| ≤ C*v^(ν-1)) := by
  intro p q hp hp' hq hq' a b β η ν
  have ha : 0 < a := sub_pos.mpr hp'
  have hab : a ≤ b := by dsimp [a, b]; linarith only [hq]
  have hb : 0 < b := ha.trans_le hab
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hβ : 1 ≤ β := (one_le_div hb).mpr (by dsimp [b]; linarith only [hp, hq'])
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hbp : b * β = p := mul_div_cancel₀ _ hb.ne'
  have hba : b * (1 - η) = a := by
    dsimp [η]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hb.ne']
    dsimp [a, b]
    ring
  have ht : 0 ≤ 1 - η := nonneg_of_mul_nonneg_right (by rw [hba]; exact ha.le) hb
  refine ⟨β * β, mul_pos hβ0 hβ0, ?_⟩
  intro u hu v d
  have hw : 0 < u ^ b := Real.rpow_pos_of_pos hu _
  have hz : 0 < u ^ a := Real.rpow_pos_of_pos hu _
  have hv : 0 < v := add_pos hz hw
  have hwv : u ^ b ≤ v := le_add_of_nonneg_left hz.le
  have hpow : u ^ p = (u ^ b) ^ β := by rw [← Real.rpow_mul hu.le, hbp]
  have hpv : u ^ p ≤ v ^ β := hpow.trans_le (Real.rpow_le_rpow hw.le hwv hβ0.le)
  have hsmall : v - u ^ b ≤ v ^ (1 - η) := by
    calc
      v - u ^ b = u ^ a := add_sub_cancel_right _ _
      _ = (u ^ b) ^ (1 - η) := by rw [← Real.rpow_mul hu.le, hba]
      _ ≤ v ^ (1 - η) := Real.rpow_le_rpow hw.le hwv ht
  have hgap : v ^ β - u ^ p ≤ β * v ^ ν := by
    rw [hpow]
    calc
      _ ≤ β * (v - u ^ b) * v ^ (β - 1) := massPowGap hw hv hβ
      _ ≤ β * v ^ (1 - η) * v ^ (β - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hβ0.le)
          (Real.rpow_pos_of_pos hv _).le
      _ = β * v ^ ν := by
        rw [mul_assoc, ← Real.rpow_add hv, show 1 - η + (β - 1) = ν by dsimp [ν]; ring]
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr hpv), neg_sub]
    exact hgap.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hβ0.le hβ)
      (Real.rpow_pos_of_pos hv _).le)
  have hd : d = p * u ^ p / (a * u ^ a + b * u ^ b) := by
    dsimp [d]
    rw [Real.rpow_sub_one hu.ne' p, Real.rpow_sub_one hu.ne' a,
      Real.rpow_sub_one hu.ne' b, ← mul_div_assoc, ← mul_div_assoc,
      ← mul_div_assoc, ← add_div, div_div_div_cancel_right₀ hu.ne']
  have hn : 0 ≤ p * u ^ p := (mul_pos hp0 (Real.rpow_pos_of_pos hu _)).le
  have hlow : β * (u ^ p / v) ≤ d := by
    rw [hd]
    calc
      _ = p * u ^ p / (b * v) := (mul_div_mul_comm p (u ^ p) b v).symm
      _ ≤ _ := div_le_div_of_nonneg_left hn (add_pos (mul_pos ha hz) (mul_pos hb hw))
        (by dsimp [v]; rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hab hz.le) le_rfl)
  have hupp : d ≤ β * v ^ (β - 1) := by
    rw [hd]
    calc
      _ ≤ p * u ^ p / (b * u ^ b) := div_le_div_of_nonneg_left hn (mul_pos hb hw)
        (le_add_of_nonneg_left (mul_pos ha hz).le)
      _ = β * (u ^ b) ^ (β - 1) := by
        rw [mul_div_mul_comm, hpow, Real.rpow_sub_one hw.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.le hwv (sub_nonneg.mpr hβ)) hβ0.le
  rw [abs_of_nonpos (sub_nonpos.mpr hupp), neg_sub, Real.rpow_sub_one hv.ne' β,
    Real.rpow_sub_one hv.ne' ν]
  calc
    _ ≤ β * (v ^ β / v) - β * (u ^ p / v) := sub_le_sub_left hlow _
    _ = β * ((v ^ β - u ^ p) / v) := by rw [sub_div, mul_sub]
    _ ≤ β * ((β * v ^ ν) / v) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgap hv.le) hβ0.le
    _ = β * β * (v ^ ν / v) := by rw [mul_div_assoc, mul_assoc]
