import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine4

open scoped BigOperators

namespace TA31D

/-! ### Part 5A: `laneValCubic`, `roundsW`, `treeW`, `spanValW`, `Exp64Ctx32`, `roundsW_val_sparse` -/

theorem log_cubic_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 64) :
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) ∧
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have _ := hx1
  have hf_lo : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4) := by
    intro t ht
    let g : ℝ → ℝ := fun u => Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)
    have h0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (u ^ 4 / (1 + u)) u := by
      intro u hu
      have hu0 : (0 : ℝ) < 1 + u := by linarith [hu.1]
      have hd1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + u)) u := by
        simpa using (hasDerivAt_id u |>.const_add 1).log hu0.ne'
      have hd2 : HasDerivAt (fun u => u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) (1 - u + u ^ 2 - u ^ 3) u := by
        have h1 := hasDerivAt_id u
        have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u := by
          simpa [show (2 : ℝ) * u ^ 1 / 2 = u by ring] using (hasDerivAt_pow 2 u).div_const 2
        have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (u ^ 2) u := by
          simpa [show (3 : ℝ) * u ^ 2 / 3 = u ^ 2 by ring] using (hasDerivAt_pow 3 u).div_const 3
        have h4 : HasDerivAt (fun u : ℝ => u ^ 4 / 4) (u ^ 3) u := by
          simpa [show (4 : ℝ) * u ^ 3 / 4 = u ^ 3 by ring] using (hasDerivAt_pow 4 u).div_const 4
        exact ((h1.sub h2).add h3).sub h4
      have heq : 1 / (1 + u) - (1 - u + u ^ 2 - u ^ 3) = u ^ 4 / (1 + u) := by
        field_simp [hu0.ne']; ring
      rw [← heq]; exact hd1.sub hd2
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu1 : (0 : ℝ) ≤ u := (interior_subset hu).1
        have hu0 : (0 : ℝ) < 1 + u := by linarith
        rw [(hderiv u (interior_subset hu)).deriv]; positivity)
    have hle := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    dsimp only [g] at h0 hle; linarith
  have hf_hi : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t) := by
    intro t ht
    let g : ℝ → ℝ := fun u => (u - u ^ 2 / 2 + u ^ 3 / 3) - Real.log (1 + u)
    have h0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (u ^ 3 / (1 + u)) u := by
      intro u hu
      have hu0 : (0 : ℝ) < 1 + u := by linarith [hu.1]
      have hd1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + u)) u := by
        simpa using (hasDerivAt_id u |>.const_add 1).log hu0.ne'
      have hd2 : HasDerivAt (fun u => u - u ^ 2 / 2 + u ^ 3 / 3) (1 - u + u ^ 2) u := by
        have h1 := hasDerivAt_id u
        have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u := by
          simpa [show (2 : ℝ) * u ^ 1 / 2 = u by ring] using (hasDerivAt_pow 2 u).div_const 2
        have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (u ^ 2) u := by
          simpa [show (3 : ℝ) * u ^ 2 / 3 = u ^ 2 by ring] using (hasDerivAt_pow 3 u).div_const 3
        exact (h1.sub h2).add h3
      have heq : (1 - u + u ^ 2) - 1 / (1 + u) = u ^ 3 / (1 + u) := by
        field_simp [hu0.ne']; ring
      rw [← heq]; exact hd2.sub hd1
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu1 : (0 : ℝ) ≤ u := (interior_subset hu).1
        have hu0 : (0 : ℝ) < 1 + u := by linarith
        rw [(hderiv u (interior_subset hu)).deriv]; positivity)
    have hle := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    dsimp only [g] at h0 hle; linarith
  exact ⟨by linarith [hf_lo x hx0], by linarith [hf_hi x hx0]⟩


def posE (i : ℕ) : ℕ := 3 * i + 1 + i % 2

theorem val6_block (L w i : ℕ) (hL2 : L % 2 = 0) :
    val6 0 (L * w + i) = 3 * L * w + posE i := by
  unfold val6 posE
  have hpar : (L * w + i) % 2 = i % 2 := by
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hL2
    rw [show 2 * k * w + i = i + 2 * (k * w) by ring, Nat.add_mul_mod_self_left]
  rw [hpar]; ring


def laneValCubic (s2 s3 l p0 e : ℕ) : ℕ :=
  let c1 := 2 ^ 48 / p0
  let c2 := (2 ^ (47 + s2) + p0 * p0 - 1) / (p0 * p0)
  let c3 := 2 ^ (48 + s3) / (3 * p0 * p0 * p0)
  let e2 := (e * e + 2 ^ s2 - 1) / 2 ^ s2
  let e3 := (e * e * e) / 2 ^ s3
  l + c1 * e + c3 * e3 - c2 * e2 - 4194304

set_option maxHeartbeats 1200000 in
theorem laneValCubic_bounds {s2 s3 p0 e : ℕ}
    (hp0_lo : 6144 ≤ p0) (hp0_hi : p0 ≤ upper)
    (he : 64 * e ≤ p0) (he_cap : e ≤ 10000)
    (herr2 : ((e * e + 2 ^ s2 - 1) / 2 ^ s2) + (2 ^ (47 + s2) + p0 * p0 - 1) / (p0 * p0) ≤ 5000000)
    (herr3 : ((e * e * e) / 2 ^ s3) + 2 ^ (48 + s3) / (3 * p0 * p0 * p0) ≤ 2000000) :
    let l := (fastLog p0).1
    (laneValCubic s2 s3 l p0 e : ℝ) ≤ (logScale : ℝ) * Real.log ((p0 + e : ℕ) : ℝ) ∧
    (logScale : ℝ) * Real.log ((p0 + e : ℕ) : ℝ) ≤ (laneValCubic s2 s3 l p0 e : ℝ) + 16000000 := by
  intro l
  have hp0_pos : (0 : ℝ) < p0 := by exact_mod_cast (show 0 < p0 by omega)
  have he_nonneg : (0 : ℝ) ≤ e := by positivity
  set x : ℝ := (e : ℝ) / (p0 : ℝ)
  have hx0 : 0 ≤ x := div_nonneg he_nonneg hp0_pos.le
  have hx64 : x ≤ 1 / 64 := by
    dsimp only [x]; rw [div_le_div_iff₀ hp0_pos (by norm_num : (0 : ℝ) < 64)]
    have : (64 : ℝ) * (e : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast he
    linarith
  have hlog_add : Real.log ((p0 + e : ℕ) : ℝ) = Real.log (p0 : ℝ) + Real.log (1 + x) := by
    have h1 : ((p0 + e : ℕ) : ℝ) = (p0 : ℝ) * (1 + x) := by
      push_cast; dsimp only [x]; field_simp [hp0_pos.ne']
    rw [h1, Real.log_mul hp0_pos.ne' (by linarith)]
  have hcub := log_cubic_bounds hx0 hx64
  have hfl := fastLog_gap (show 1 ≤ p0 by omega) hp0_hi
  have hls : (logScale : ℝ) = (2 ^ 48 : ℝ) := by unfold logScale; norm_num
  set c1 := 2 ^ 48 / p0
  set c2 := (2 ^ (47 + s2) + p0 * p0 - 1) / (p0 * p0)
  set c3 := 2 ^ (48 + s3) / (3 * p0 * p0 * p0)
  set e2 := (e * e + 2 ^ s2 - 1) / 2 ^ s2
  set e3 := (e * e * e) / 2 ^ s3
  have ht1_hi : ((c1 * e : ℕ) : ℝ) ≤ (2 ^ 48 : ℝ) * x := by
    have h1R : (c1 : ℝ) * (p0 : ℝ) ≤ (2 ^ 48 : ℝ) := by exact_mod_cast Nat.div_mul_le_self (2 ^ 48) p0
    dsimp only [x]; rw [Nat.cast_mul, mul_div_assoc', le_div_iff₀ hp0_pos]; nlinarith
  have ht1_lo : (2 ^ 48 : ℝ) * x - (e : ℝ) ≤ ((c1 * e : ℕ) : ℝ) := by
    have h1R : (2 ^ 48 : ℝ) < ((c1 : ℝ) + 1) * (p0 : ℝ) := by
      exact_mod_cast nat_lt_succ_div_mul (2 ^ 48) p0 (by omega)
    dsimp only [x]; rw [Nat.cast_mul, mul_div_assoc', sub_le_iff_le_add, div_le_iff₀ hp0_pos]; nlinarith
  have hp2_pos : (0 : ℝ) < (p0 : ℝ) * (p0 : ℝ) := by positivity
  have h2s2_pos : (0 : ℝ) < ((2 ^ s2 : ℕ) : ℝ) := by positivity
  have hc2_lo : (2 ^ (47 + s2) : ℝ) ≤ (c2 : ℝ) * ((p0 : ℝ) * (p0 : ℝ)) := by
    have h1R : ((2 ^ (47 + s2) : ℕ) : ℝ) ≤ ((c2 * (p0 * p0) : ℕ) : ℝ) := by
      exact_mod_cast nat_le_ceilDiv_mul (2 ^ (47 + s2)) (p0 * p0) (by positivity)
    simpa [Nat.cast_pow, Nat.cast_mul] using h1R
  have hc2_hi : (c2 : ℝ) * ((p0 : ℝ) * (p0 : ℝ)) ≤ (2 ^ (47 + s2) : ℝ) + (p0 : ℝ) * (p0 : ℝ) := by
    have h1R : ((c2 * (p0 * p0) : ℕ) : ℝ) ≤ ((2 ^ (47 + s2) + p0 * p0 : ℕ) : ℝ) := by
      exact_mod_cast nat_ceilDiv_mul_le (2 ^ (47 + s2)) (p0 * p0)
    simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_mul] using h1R
  have he2_lo : (e : ℝ) * (e : ℝ) ≤ (e2 : ℝ) * ((2 ^ s2 : ℕ) : ℝ) := by
    exact_mod_cast nat_le_ceilDiv_mul (e * e) (2 ^ s2) (by positivity)
  have he2_hi : (e2 : ℝ) * ((2 ^ s2 : ℕ) : ℝ) ≤ (e : ℝ) * (e : ℝ) + ((2 ^ s2 : ℕ) : ℝ) := by
    exact_mod_cast nat_ceilDiv_mul_le (e * e) (2 ^ s2)
  have ht2_lo : (2 ^ 48 : ℝ) * (x ^ 2 / 2) ≤ ((c2 * e2 : ℕ) : ℝ) := by
    have hpow : (2 ^ (47 + s2) : ℝ) = (2 ^ 47 : ℝ) * ((2 ^ s2 : ℕ) : ℝ) := by push_cast; rw [pow_add]
    have hmul : (2 ^ (47 + s2) : ℝ) * ((e : ℝ) * (e : ℝ)) ≤
        ((c2 : ℝ) * ((p0 : ℝ) * (p0 : ℝ))) * ((e2 : ℝ) * ((2 ^ s2 : ℕ) : ℝ)) :=
      mul_le_mul hc2_lo he2_lo (by positivity) (by positivity)
    rw [hpow] at hmul
    have h1 : (2 ^ 47 : ℝ) * ((e : ℝ) * (e : ℝ)) ≤ (c2 : ℝ) * (e2 : ℝ) * ((p0 : ℝ) * (p0 : ℝ)) := by
      nlinarith [h2s2_pos]
    dsimp only [x]; rw [Nat.cast_mul]
    have hsq : (2 ^ 48 : ℝ) * (((e : ℝ) / (p0 : ℝ)) ^ 2 / 2) = (2 ^ 47 : ℝ) * ((e : ℝ) * (e : ℝ)) / ((p0 : ℝ) * (p0 : ℝ)) := by
      field_simp [hp0_pos.ne']
    rw [hsq, div_le_iff₀ hp2_pos]; linarith
  have ht2_hi : ((c2 * e2 : ℕ) : ℝ) ≤ (2 ^ 48 : ℝ) * (x ^ 2 / 2) + (e2 : ℝ) + (c2 : ℝ) := by
    have hpow : (2 ^ (47 + s2) : ℝ) = (2 ^ 47 : ℝ) * ((2 ^ s2 : ℕ) : ℝ) := by push_cast; rw [pow_add]
    have hc2_div : (c2 : ℝ) ≤ (2 ^ (47 + s2) : ℝ) / ((p0 : ℝ) * (p0 : ℝ)) + 1 := by
      rw [← div_self hp2_pos.ne', ← add_div, le_div_iff₀ hp2_pos]; linarith [hc2_hi]
    have he2_div : (e2 : ℝ) ≤ ((e : ℝ) * (e : ℝ)) / ((2 ^ s2 : ℕ) : ℝ) + 1 := by
      rw [← div_self h2s2_pos.ne', ← add_div, le_div_iff₀ h2s2_pos]; linarith [he2_hi]
    have h3 : (c2 : ℝ) * (e2 : ℝ) ≤ (c2 : ℝ) * (((e : ℝ) * (e : ℝ)) / ((2 ^ s2 : ℕ) : ℝ)) + (c2 : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (c2 : ℝ) by positivity, he2_div]
    have h4 : (c2 : ℝ) * (((e : ℝ) * (e : ℝ)) / ((2 ^ s2 : ℕ) : ℝ)) ≤
        ((2 ^ (47 + s2) : ℝ) / ((p0 : ℝ) * (p0 : ℝ)) + 1) * (((e : ℝ) * (e : ℝ)) / ((2 ^ s2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hc2_div (by positivity)
    have h5 : ((e : ℝ) * (e : ℝ)) / ((2 ^ s2 : ℕ) : ℝ) ≤ (e2 : ℝ) := by rw [div_le_iff₀ h2s2_pos]; exact he2_lo
    have h6 : (2 ^ (47 + s2) : ℝ) / ((p0 : ℝ) * (p0 : ℝ)) * (((e : ℝ) * (e : ℝ)) / ((2 ^ s2 : ℕ) : ℝ)) =
        (2 ^ 48 : ℝ) * (x ^ 2 / 2) := by
      rw [hpow]; dsimp only [x]; field_simp [hp0_pos.ne', h2s2_pos.ne']
    rw [Nat.cast_mul]; linarith
  have hp3_pos : (0 : ℝ) < 3 * (p0 : ℝ) * (p0 : ℝ) * (p0 : ℝ) := by positivity
  have h2s3_pos : (0 : ℝ) < ((2 ^ s3 : ℕ) : ℝ) := by positivity
  have hc3_hi : (c3 : ℝ) * (3 * (p0 : ℝ) * (p0 : ℝ) * (p0 : ℝ)) ≤ (2 ^ (48 + s3) : ℝ) := by
    have h1R : ((c3 * (3 * p0 * p0 * p0) : ℕ) : ℝ) ≤ ((2 ^ (48 + s3) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2 ^ (48 + s3)) (3 * p0 * p0 * p0)
    simpa [Nat.cast_mul, Nat.cast_pow] using h1R
  have hc3_lo : (2 ^ (48 + s3) : ℝ) ≤ ((c3 : ℝ) + 1) * (3 * (p0 : ℝ) * (p0 : ℝ) * (p0 : ℝ)) := by
    have h1R : ((2 ^ (48 + s3) : ℕ) : ℝ) ≤ (((c3 + 1) * (3 * p0 * p0 * p0) : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt (nat_lt_succ_div_mul (2 ^ (48 + s3)) (3 * p0 * p0 * p0) (by positivity))
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h1R
  have he3_hi : (e3 : ℝ) * ((2 ^ s3 : ℕ) : ℝ) ≤ (e : ℝ) * (e : ℝ) * (e : ℝ) := by
    have h1R : ((e3 * 2 ^ s3 : ℕ) : ℝ) ≤ ((e * e * e : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (e * e * e) (2 ^ s3)
    simpa [Nat.cast_mul] using h1R
  have he3_lo : (e : ℝ) * (e : ℝ) * (e : ℝ) ≤ ((e3 : ℝ) + 1) * ((2 ^ s3 : ℕ) : ℝ) := by
    have h1R : ((e * e * e : ℕ) : ℝ) ≤ (((e3 + 1) * 2 ^ s3 : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt (nat_lt_succ_div_mul (e * e * e) (2 ^ s3) (by positivity))
    simpa [Nat.cast_add, Nat.cast_mul] using h1R
  have ht3_hi : ((c3 * e3 : ℕ) : ℝ) ≤ (2 ^ 48 : ℝ) * (x ^ 3 / 3) := by
    have hpow : (2 ^ (48 + s3) : ℝ) = (2 ^ 48 : ℝ) * ((2 ^ s3 : ℕ) : ℝ) := by push_cast; rw [pow_add]
    have h1 : ((c3 : ℝ) * (3 * (p0 : ℝ) * (p0 : ℝ) * (p0 : ℝ))) * ((e3 : ℝ) * ((2 ^ s3 : ℕ) : ℝ)) ≤
        (2 ^ (48 + s3) : ℝ) * ((e : ℝ) * (e : ℝ) * (e : ℝ)) :=
      mul_le_mul hc3_hi he3_hi (by positivity) (by positivity)
    rw [hpow] at h1
    have h2 : (c3 : ℝ) * (e3 : ℝ) * (3 * (p0 : ℝ) * (p0 : ℝ) * (p0 : ℝ)) ≤ (2 ^ 48 : ℝ) * ((e : ℝ) * (e : ℝ) * (e : ℝ)) := by
      nlinarith [h2s3_pos]
    dsimp only [x]; rw [Nat.cast_mul]
    have hcb : (2 ^ 48 : ℝ) * (((e : ℝ) / (p0 : ℝ)) ^ 3 / 3) =
        (2 ^ 48 : ℝ) * ((e : ℝ) * (e : ℝ) * (e : ℝ)) / (3 * (p0 : ℝ) * (p0 : ℝ) * (p0 : ℝ)) := by
      field_simp [hp0_pos.ne']
    rw [hcb, le_div_iff₀ hp3_pos]; linarith
  have ht3_lo : (2 ^ 48 : ℝ) * (x ^ 3 / 3) - (e3 : ℝ) - (c3 : ℝ) - 1 ≤ ((c3 * e3 : ℕ) : ℝ) := by
    have hpow : (2 ^ (48 + s3) : ℝ) = (2 ^ 48 : ℝ) * ((2 ^ s3 : ℕ) : ℝ) := by push_cast; rw [pow_add]
    have h1 : (2 ^ (48 + s3) : ℝ) * ((e : ℝ) * (e : ℝ) * (e : ℝ)) ≤
        (((c3 : ℝ) + 1) * (3 * (p0 : ℝ) * (p0 : ℝ) * (p0 : ℝ))) * (((e3 : ℝ) + 1) * ((2 ^ s3 : ℕ) : ℝ)) :=
      mul_le_mul hc3_lo he3_lo (by positivity) (by positivity)
    rw [hpow] at h1
    have h2 : (2 ^ 48 : ℝ) * ((e : ℝ) * (e : ℝ) * (e : ℝ)) ≤
        ((c3 : ℝ) + 1) * ((e3 : ℝ) + 1) * (3 * (p0 : ℝ) * (p0 : ℝ) * (p0 : ℝ)) := by
      nlinarith [h2s3_pos]
    dsimp only [x]; rw [Nat.cast_mul]
    have hcb : (2 ^ 48 : ℝ) * (((e : ℝ) / (p0 : ℝ)) ^ 3 / 3) =
        (2 ^ 48 : ℝ) * ((e : ℝ) * (e : ℝ) * (e : ℝ)) / (3 * (p0 : ℝ) * (p0 : ℝ) * (p0 : ℝ)) := by
      field_simp [hp0_pos.ne']
    rw [hcb]; have h3 : (2 ^ 48 : ℝ) * ((e : ℝ) * (e : ℝ) * (e : ℝ)) / (3 * (p0 : ℝ) * (p0 : ℝ) * (p0 : ℝ)) ≤
        ((c3 : ℝ) + 1) * ((e3 : ℝ) + 1) := by rw [div_le_iff₀ hp3_pos]; linarith
    linarith
  have hx4 : (2 ^ 48 : ℝ) * (x ^ 4 / 4) ≤ 4194304 := by
    have h1 : x ^ 4 ≤ (1 / 64 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx64 4
    nlinarith [show (2 ^ 48 : ℝ) * ((1 / 64 : ℝ) ^ 4 / 4) = 4194304 by norm_num]
  have he_le_cap : (e : ℝ) ≤ 10000 := by exact_mod_cast he_cap
  have herr2R : (e2 : ℝ) + (c2 : ℝ) ≤ 5000000 := by exact_mod_cast herr2
  have herr3R : (e3 : ℝ) + (c3 : ℝ) ≤ 2000000 := by exact_mod_cast herr3
  have hlvc_eq : laneValCubic s2 s3 l p0 e = l + c1 * e + c3 * e3 - (c2 * e2 + 4194304) := by
    unfold laneValCubic; exact Nat.sub_sub _ _ _
  have hcast_sub : (laneValCubic s2 s3 l p0 e : ℝ) ≤ (l : ℝ) + ((c1 * e : ℕ) : ℝ) + ((c3 * e3 : ℕ) : ℝ) - ((c2 * e2 : ℕ) : ℝ) - 4194304 ∨
      laneValCubic s2 s3 l p0 e = 0 := by
    rw [hlvc_eq]
    by_cases hge : c2 * e2 + 4194304 ≤ l + c1 * e + c3 * e3
    · left; rw [Nat.cast_sub hge]; push_cast; linarith
    · right; omega
  have hcast_ge : (l : ℝ) + ((c1 * e : ℕ) : ℝ) + ((c3 * e3 : ℕ) : ℝ) - ((c2 * e2 : ℕ) : ℝ) - 4194304 ≤ (laneValCubic s2 s3 l p0 e : ℝ) := by
    rw [hlvc_eq]
    by_cases hge : c2 * e2 + 4194304 ≤ l + c1 * e + c3 * e3
    · rw [Nat.cast_sub hge]; push_cast; linarith
    · have hlt : l + c1 * e + c3 * e3 < c2 * e2 + 4194304 := by omega
      have hltR : ((l + c1 * e + c3 * e3 : ℕ) : ℝ) < ((c2 * e2 + 4194304 : ℕ) : ℝ) := by exact_mod_cast hlt
      have h0 : (0 : ℝ) ≤ ((l + c1 * e + c3 * e3 - (c2 * e2 + 4194304) : ℕ) : ℝ) := by positivity
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat] at hltR; linarith
  rw [hlog_add, mul_add]
  have hcub1 : (2 ^ 48 : ℝ) * (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4) ≤ (2 ^ 48 : ℝ) * Real.log (1 + x) :=
    mul_le_mul_of_nonneg_left hcub.1 (by positivity)
  have hcub2 : (2 ^ 48 : ℝ) * Real.log (1 + x) ≤ (2 ^ 48 : ℝ) * (x - x ^ 2 / 2 + x ^ 3 / 3) :=
    mul_le_mul_of_nonneg_left hcub.2 (by positivity)
  constructor
  · rcases hcast_sub with hle_c | hz
    · rw [hls] at hfl ⊢
      linarith [hfl.1, hcub1, ht1_hi, ht2_lo, ht3_hi, hx4, hle_c]
    · rw [hz, Nat.cast_zero, ← mul_add, ← hlog_add]
      have h1 : (1 : ℝ) ≤ ((p0 + e : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p0 + e by omega)
      exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  · rw [hls] at hfl ⊢
    linarith [hfl.2, hcub2, ht1_lo, ht2_hi, ht3_lo, he_le_cap, herr2R, herr3R, hcast_ge]


noncomputable def packVec2PowGo (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, off => f off
  | d + 1, off =>
    let h := Nat.shiftLeft 1 d
    forceNat (packVec2PowGo w f d off) fun lo =>
    forceNat (packVec2PowGo w f d (Nat.add off h)) fun hi =>
      Nat.add lo (Nat.shiftLeft hi (Nat.mul w h))

theorem packVec2PowGo_eq (w : ℕ) (f : ℕ → ℕ) : ∀ d off,
    packVec2PowGo w f d off = packW w (2 ^ d) (fun i => f (off + i)) := by
  intro d; induction d with
  | zero => intro off; simp [packVec2PowGo, packW]
  | succ d ih =>
    intro off; unfold packVec2PowGo; simp only [forceNat_eq]
    have hsh : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hsh, ih off, show Nat.add off (2 ^ d) = off + 2 ^ d from rfl, ih (off + 2 ^ d)]
    change packW w (2 ^ d) _ + (packW w (2 ^ d) _ <<< (w * 2 ^ d)) = _
    rw [packW_append, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by rw [pow_succ]; ring]
    unfold packW; refine Finset.sum_congr rfl fun i _ => ?_; congr 1; dsimp only
    by_cases hi : i < 2 ^ d
    · simp [hi]
    · simp [hi, show off + 2 ^ d + (i - 2 ^ d) = off + i by omega]


theorem packW_and_packW {W n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2 ^ W) (hg : ∀ i < n, g i < 2 ^ W) :
    packW W n f &&& packW W n g = packW W n (fun i => f i &&& g i) := by
  by_cases hW : W = 0
  · subst hW; simp only [pow_zero] at hf hg
    have hf0 : ∀ i < n, f i = 0 := fun i hi => by have := hf i hi; omega
    have hg0 : ∀ i < n, g i = 0 := fun i hi => by have := hg i hi; omega
    have h1 : packW 0 n f = 0 := by unfold packW; apply Finset.sum_eq_zero; intro i hi; simp [hf0 i (Finset.mem_range.mp hi)]
    have h2 : packW 0 n (fun i => f i &&& g i) = 0 := by
      unfold packW; apply Finset.sum_eq_zero; intro i hi; simp [hf0 i (Finset.mem_range.mp hi)]
    rw [h1, h2]; simp
  · have hW0 : 0 < W := Nat.pos_of_ne_zero hW
    have hfg : ∀ i < n, (f i &&& g i) < 2 ^ W := fun i hi => Nat.and_lt_two_pow _ (hg i hi)
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
    by_cases hi : k / W < n
    · have htb : ∀ (h : ℕ → ℕ), (∀ i < n, h i < 2 ^ W) → (packW W n h).testBit k = (h (k / W)).testBit (k % W) := fun h hh => by
        rw [← packW_get (w := W) (L := n) hi hh, Nat.testBit_and, Nat.testBit_shiftRight,
          Nat.testBit_two_pow_sub_one, Nat.div_add_mod k W]; simp [Nat.mod_lt k hW0]
      rw [htb f hf, htb g hg, htb _ hfg, Nat.testBit_and]
    · have hge : W * n ≤ k := by
        have := Nat.div_add_mod k W; have := Nat.mul_le_mul_left W (show n ≤ k / W by omega); omega
      rw [Nat.testBit_lt_two_pow ((packW_lt hf).trans_le (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow ((packW_lt hfg).trans_le (Nat.pow_le_pow_right (by decide) hge)), Bool.false_and]

theorem packW_xor_packW {W n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2 ^ W) (hg : ∀ i < n, g i < 2 ^ W) :
    packW W n f ^^^ packW W n g = packW W n (fun i => f i ^^^ g i) := by
  by_cases hW : W = 0
  · subst hW; simp only [pow_zero] at hf hg
    have hf0 : ∀ i < n, f i = 0 := fun i hi => by have := hf i hi; omega
    have hg0 : ∀ i < n, g i = 0 := fun i hi => by have := hg i hi; omega
    have h1 : packW 0 n f = 0 := by unfold packW; apply Finset.sum_eq_zero; intro i hi; simp [hf0 i (Finset.mem_range.mp hi)]
    have h2 : packW 0 n g = 0 := by unfold packW; apply Finset.sum_eq_zero; intro i hi; simp [hg0 i (Finset.mem_range.mp hi)]
    have h3 : packW 0 n (fun i => f i ^^^ g i) = 0 := by
      unfold packW; apply Finset.sum_eq_zero; intro i hi; simp [hf0 i (Finset.mem_range.mp hi), hg0 i (Finset.mem_range.mp hi)]
    rw [h1, h2, h3]; simp
  · have hW0 : 0 < W := Nat.pos_of_ne_zero hW
    have hfg : ∀ i < n, (f i ^^^ g i) < 2 ^ W := fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi)
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_xor]
    by_cases hi : k / W < n
    · have htb : ∀ (h : ℕ → ℕ), (∀ i < n, h i < 2 ^ W) → (packW W n h).testBit k = (h (k / W)).testBit (k % W) := fun h hh => by
        rw [← packW_get (w := W) (L := n) hi hh, Nat.testBit_and, Nat.testBit_shiftRight,
          Nat.testBit_two_pow_sub_one, Nat.div_add_mod k W]; simp [Nat.mod_lt k hW0]
      rw [htb f hf, htb g hg, htb _ hfg, Nat.testBit_xor]
    · have hge : W * n ≤ k := by
        have := Nat.div_add_mod k W; have := Nat.mul_le_mul_left W (show n ≤ k / W by omega); omega
      rw [Nat.testBit_lt_two_pow ((packW_lt hf).trans_le (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow ((packW_lt hg).trans_le (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow ((packW_lt hfg).trans_le (Nat.pow_le_pow_right (by decide) hge))]; rfl

theorem packW_or_packW {W n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2 ^ W) (hg : ∀ i < n, g i < 2 ^ W) :
    packW W n f ||| packW W n g = packW W n (fun i => f i ||| g i) := by
  by_cases hW : W = 0
  · subst hW; simp only [pow_zero] at hf hg
    have hf0 : ∀ i < n, f i = 0 := fun i hi => by have := hf i hi; omega
    have hg0 : ∀ i < n, g i = 0 := fun i hi => by have := hg i hi; omega
    have h1 : packW 0 n f = 0 := by unfold packW; apply Finset.sum_eq_zero; intro i hi; simp [hf0 i (Finset.mem_range.mp hi)]
    have h2 : packW 0 n g = 0 := by unfold packW; apply Finset.sum_eq_zero; intro i hi; simp [hg0 i (Finset.mem_range.mp hi)]
    have h3 : packW 0 n (fun i => f i ||| g i) = 0 := by
      unfold packW; apply Finset.sum_eq_zero; intro i hi; simp [hf0 i (Finset.mem_range.mp hi), hg0 i (Finset.mem_range.mp hi)]
    rw [h1, h2, h3]; simp
  · have hW0 : 0 < W := Nat.pos_of_ne_zero hW
    have hfg : ∀ i < n, (f i ||| g i) < 2 ^ W := fun i hi => Nat.or_lt_two_pow (hf i hi) (hg i hi)
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_or]
    by_cases hi : k / W < n
    · have htb : ∀ (h : ℕ → ℕ), (∀ i < n, h i < 2 ^ W) → (packW W n h).testBit k = (h (k / W)).testBit (k % W) := fun h hh => by
        rw [← packW_get (w := W) (L := n) hi hh, Nat.testBit_and, Nat.testBit_shiftRight,
          Nat.testBit_two_pow_sub_one, Nat.div_add_mod k W]; simp [Nat.mod_lt k hW0]
      rw [htb f hf, htb g hg, htb _ hfg, Nat.testBit_or]
    · have hge : W * n ≤ k := by
        have := Nat.div_add_mod k W; have := Nat.mul_le_mul_left W (show n ≤ k / W by omega); omega
      rw [Nat.testBit_lt_two_pow ((packW_lt hf).trans_le (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow ((packW_lt hg).trans_le (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow ((packW_lt hfg).trans_le (Nat.pow_le_pow_right (by decide) hge))]; rfl

theorem packW_shr_lanes {W n s : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ W) :
    packW W n f >>> (W * s) = packW W n (fun i => if i + s < n then f (i + s) else 0) := by
  by_cases hW : W = 0
  · subst hW; simp only [pow_zero] at hf
    have hf0 : ∀ i < n, f i = 0 := fun i hi => by have := hf i hi; omega
    have h1 : packW 0 n f = 0 := by unfold packW; apply Finset.sum_eq_zero; intro i hi; simp [hf0 i (Finset.mem_range.mp hi)]
    have h2 : packW 0 n (fun i => if i + s < n then f (i + s) else 0) = 0 := by
      unfold packW; apply Finset.sum_eq_zero; intro i _; dsimp only; split_ifs with h; simp [hf0 _ h]; simp
    rw [h1, h2]; simp
  · have hW0 : 0 < W := Nat.pos_of_ne_zero hW
    have hrhs : ∀ i < n, (if i + s < n then f (i + s) else 0) < 2 ^ W := fun i _ => by
      split_ifs with h; exact hf _ h; positivity
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_shiftRight]
    have htb : ∀ (h : ℕ → ℕ) (m : ℕ), (∀ i < n, h i < 2 ^ W) →
        (packW W n h).testBit m = if m / W < n then (h (m / W)).testBit (m % W) else false := fun h m hh => by
      by_cases hi : m / W < n
      · simp only [hi, ite_true]
        rw [← packW_get (w := W) (L := n) hi hh, Nat.testBit_and, Nat.testBit_shiftRight,
          Nat.testBit_two_pow_sub_one, Nat.div_add_mod m W]; simp [Nat.mod_lt m hW0]
      · simp only [hi, ite_false]
        have hge : W * n ≤ m := by
          have := Nat.div_add_mod m W; have := Nat.mul_le_mul_left W (show n ≤ m / W by omega); omega
        exact Nat.testBit_lt_two_pow ((packW_lt hh).trans_le (Nat.pow_le_pow_right (by decide) hge))
    rw [htb f (W * s + k) hf, htb _ k hrhs]
    have hdiv : (W * s + k) / W = k / W + s := by rw [Nat.mul_add_div hW0, Nat.add_comm]
    have hmod : (W * s + k) % W = k % W := Nat.mul_add_mod W s k
    rw [hdiv, hmod]
    by_cases h1 : k / W + s < n
    · have h2 : k / W < n := by omega
      simp [h1, h2]
    · by_cases h2 : k / W < n <;> simp [h1, h2]

theorem packW_sub_packW {W n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) :
    packW W n f - packW W n g = packW W n (fun i => f i - g i) := by
  have hadd : packW W n (fun i => f i - g i) + packW W n g = packW W n f := by
    rw [packW_add]; unfold packW; refine Finset.sum_congr rfl fun i hi => ?_
    congr 1; exact Nat.sub_add_cancel (h i (Finset.mem_range.mp hi))
  omega

theorem packW_mul_const_lane {W n c : ℕ} (f : ℕ → ℕ) :
    packW W n f * c = packW W n (fun i => f i * c) := by
  unfold packW; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring

theorem packW_round_mask {W n b : ℕ} {mm : ℕ → ℕ}
    (hb : b < W) (hm : ∀ i < n, mm i < 2 ^ W) :
    ((packW W n mm >>> b) &&& packW W n (fun _ => 1)) * (2 ^ W - 1) =
      packW W n (fun i => (mm i / 2 ^ b % 2) * (2 ^ W - 1)) := by
  have hW0 : 0 < W := by omega
  have h1lt : ∀ i < n, (1 : ℕ) < 2 ^ W := fun _ _ => Nat.one_lt_two_pow (by omega)
  have hbit : ((packW W n mm >>> b) &&& packW W n (fun _ => 1)) = packW W n (fun i => mm i / 2 ^ b % 2) := by
    have hrhs_lt : ∀ i < n, mm i / 2 ^ b % 2 < 2 ^ W := fun _ _ =>
      lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 2)) (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ W by omega))
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have htb : ∀ (h : ℕ → ℕ) (m : ℕ), (∀ i < n, h i < 2 ^ W) →
        (packW W n h).testBit m = if m / W < n then (h (m / W)).testBit (m % W) else false := fun h m hh => by
      by_cases hi : m / W < n
      · simp only [hi, ite_true]
        rw [← packW_get (w := W) (L := n) hi hh, Nat.testBit_and, Nat.testBit_shiftRight,
          Nat.testBit_two_pow_sub_one, Nat.div_add_mod m W]; simp [Nat.mod_lt m hW0]
      · simp only [hi, ite_false]
        have hge : W * n ≤ m := by
          have := Nat.div_add_mod m W; have := Nat.mul_le_mul_left W (show n ≤ m / W by omega); omega
        exact Nat.testBit_lt_two_pow ((packW_lt hh).trans_le (Nat.pow_le_pow_right (by decide) hge))
    rw [htb mm (b + k) hm, htb _ k h1lt, htb _ k hrhs_lt]
    by_cases hi : k / W < n
    · simp only [hi, ite_true]
      by_cases hrem : k % W = 0
      · have hbk_div : (b + k) / W = k / W := by
          have := Nat.div_add_mod k W
          have : b + k = W * (k / W) + b := by omega
          rw [this, Nat.mul_add_div hW0, Nat.div_eq_of_lt hb, Nat.add_zero]
        have hbk_mod : (b + k) % W = b := by
          have := Nat.div_add_mod k W
          have : b + k = W * (k / W) + b := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        rw [hrem, hbk_div, hbk_mod]; simp only [hi, ite_true, show Nat.testBit 1 0 = true from rfl, Bool.and_true]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one,
          Nat.mod_mod]
      · have h1f : Nat.testBit 1 (k % W) = false :=
          Bool.eq_false_iff.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr hrem)
        have h2f : (mm (k / W) / 2 ^ b % 2).testBit (k % W) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 2))
            (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k % W by omega)))
        rw [h1f, h2f, Bool.and_false]
    · simp [hi]
  rw [hbit, packW_mul_const_lane]


def posAtW (a : ℕ → ℕ) (b j : ℕ) : ℕ := j - a j % 2 ^ b

noncomputable def roundsW (W maskW V0 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, X, _ => X
  | k + 1, b, X, M =>
    forceNat (Nat.mul (Nat.land (Nat.shiftRight M b) V0) maskW) fun K =>
    forceNat (Nat.land X K) fun XK =>
    forceNat (Nat.land M K) fun MK =>
    forceNat (Nat.shiftLeft W b) fun sh =>
    forceNat (Nat.add (Nat.xor X XK) (Nat.shiftRight XK sh)) fun X' =>
    forceNat (Nat.lor (Nat.xor M MK) (Nat.shiftRight MK sh)) fun M' =>
      roundsW W maskW V0 k (Nat.add b 1) X' M'

noncomputable def roundMapXW (K sh : ℕ) : List ℕ → List ℕ
  | [] => []
  | X :: rest =>
    forceNat (Nat.land X K) fun XK =>
    forceNat (Nat.add (Nat.xor X XK) (Nat.shiftRight XK sh)) fun X' =>
      X' :: roundMapXW K sh rest

theorem roundMapXW_eq (K sh : ℕ) (Xs : List ℕ) :
    roundMapXW K sh Xs = Xs.map (fun X => (X ^^^ (X &&& K)) + ((X &&& K) >>> sh)) := by
  induction Xs with
  | nil => rfl
  | cons X rest ih => unfold roundMapXW; simp only [forceNat_eq, ih]; rfl

noncomputable def forceList {α : Sort*} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => forceNat x fun x' => forceList xs fun xs' => k (x' :: xs')

theorem forceList_eq {α : Sort*} (xs : List ℕ) (k : List ℕ → α) : forceList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => unfold forceList; rw [forceNat_eq, ih]

noncomputable def roundsWList (W maskW V0 : ℕ) : ℕ → ℕ → List ℕ → ℕ → List ℕ
  | 0, _, Xs, _ => Xs
  | k + 1, b, Xs, M =>
    forceNat (Nat.mul (Nat.land (Nat.shiftRight M b) V0) maskW) fun K =>
    forceNat (Nat.land M K) fun MK =>
    forceNat (Nat.shiftLeft W b) fun sh =>
    forceList (roundMapXW K sh Xs) fun Xs' =>
    forceNat (Nat.lor (Nat.xor M MK) (Nat.shiftRight MK sh)) fun M' =>
      roundsWList W maskW V0 k (Nat.add b 1) Xs' M'

theorem roundsWList_eq (W maskW V0 : ℕ) : ∀ k b Xs M,
    roundsWList W maskW V0 k b Xs M = Xs.map (fun X => roundsW W maskW V0 k b X M) := by
  intro k; induction k with
  | zero => intro b Xs M; simp [roundsWList, roundsW]
  | succ k ih =>
    intro b Xs M
    unfold roundsWList; simp only [forceNat_eq, forceList_eq, roundMapXW_eq]
    rw [ih, List.map_map]; apply List.map_congr_left; intro X _
    conv_rhs => unfold roundsW
    simp only [forceNat_eq]; rfl


theorem spreadList_bits_eq {W k : ℕ} (hW : 1 ≤ W) (bits : ℕ) (hbits : bits < 2 ^ (2 ^ k)) :
    spreadList (mkSpreadList 1 W k k) bits =
      packW W (2 ^ k) (fun i => if bits.testBit i = true then 1 else 0) := by
  have hpk1 : bits = packW 1 (2 ^ k) (fun i => if bits.testBit i = true then 1 else 0) := by
    have hlt1 : ∀ i < 2 ^ k, (if bits.testBit i = true then 1 else 0) < 2 ^ 1 := fun _ _ => by split_ifs <;> decide
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 2 ^ k
    · have hg := packW_get (w := 1) (L := 2 ^ k) hi hlt1
      have htb : (packW 1 (2 ^ k) (fun j => if bits.testBit j = true then 1 else 0)).testBit i =
          (if bits.testBit i = true then 1 else 0).testBit 0 := by
        conv_rhs => rw [← hg]
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]; simp
      rw [htb]; cases bits.testBit i <;> rfl
    · rw [Nat.testBit_lt_two_pow (hbits.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow ((packW_lt hlt1).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  conv_lhs => rw [hpk1]
  exact spreadList_eq (w := 1) (S := W) (D := k) (by decide) hW (fun _ _ => by split_ifs <;> decide)


def spanValW (W x : ℕ) : ℕ := (x >>> 32) <<< (W * (x &&& 4294967295))

noncomputable def mergeSpanW (W a b : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ)
      (forceNat (Nat.land a 4294967295) fun oa =>
       forceNat (Nat.land b 4294967295) fun ob =>
       forceNat (Nat.shiftRight a 32) fun pa =>
       forceNat (Nat.shiftRight b 32) fun pb =>
       if Nat.ble oa ob then
         forceNat (Nat.add pa (Nat.shiftLeft pb (Nat.mul W (Nat.sub ob oa)))) fun p =>
           Nat.add (Nat.shiftLeft p 32) oa
       else
         forceNat (Nat.add pb (Nat.shiftLeft pa (Nat.mul W (Nat.sub oa ob)))) fun p =>
           Nat.add (Nat.shiftLeft p 32) ob)
      a (Nat.beq b 0))
    b (Nat.beq a 0)

theorem spanValW_zero (W : ℕ) : spanValW W 0 = 0 := by simp [spanValW]

theorem spanValW_mk (W p off : ℕ) (ho : off < 4294967296) :
    spanValW W ((p <<< 32) + off) = p <<< (W * off) := by
  unfold spanValW
  have h1 : ((p <<< 32) + off) >>> 32 = p := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt ho, Nat.zero_add]
  have h2 : ((p <<< 32) + off) &&& 4294967295 = off := by
    rw [show (4294967295 : ℕ) = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftLeft_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]
  rw [h1, h2]

theorem spanValW_merge (W a b : ℕ) : spanValW W (mergeSpanW W a b) = spanValW W a + spanValW W b := by
  by_cases ha : a = 0
  · subst ha; unfold mergeSpanW; rw [show Nat.beq 0 0 = true from rfl]; simp [spanValW_zero]
  · have haf : Nat.beq a 0 = false := by
      cases h : Nat.beq a 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) ha
    by_cases hb : b = 0
    · subst hb; unfold mergeSpanW; rw [haf, show Nat.beq 0 0 = true from rfl]; simp [spanValW_zero]
    · have hbf : Nat.beq b 0 = false := by
        cases h : Nat.beq b 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb
      unfold mergeSpanW; rw [haf, hbf]; dsimp only; simp only [forceNat_eq]
      set oa := a &&& 4294967295; set ob := b &&& 4294967295
      have hoa : oa < 4294967296 := by
        dsimp [oa]; rw [show (4294967295 : ℕ) = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
      have hob : ob < 4294967296 := by
        dsimp [ob]; rw [show (4294967295 : ℕ) = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
      split_ifs with hle
      · have hle' : oa ≤ ob := Nat.ble_eq.mp hle
        change spanValW W (((a >>> 32 + ((b >>> 32) <<< (W * (ob - oa)))) <<< 32) + oa) = _
        rw [spanValW_mk W _ oa hoa]; unfold spanValW
        simp only [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, ← pow_add]
        congr 2; rw [← Nat.mul_add, Nat.sub_add_cancel hle']
      · have hgt : ob < oa := by
          have : ¬ (oa ≤ ob) := fun h => hle (Nat.ble_eq.mpr h)
          omega
        change spanValW W (((b >>> 32 + ((a >>> 32) <<< (W * (oa - ob)))) <<< 32) + ob) = _
        rw [spanValW_mk W _ ob hob]; unfold spanValW
        simp only [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, ← pow_add]
        rw [Nat.add_comm]; congr 2; rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hgt)]

noncomputable def mergeSpanWList (W : ℕ) : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys =>
    forceNat (mergeSpanW W x y) fun z => z :: mergeSpanWList W xs ys
  | _, _ => []

theorem mergeSpanWList_eq (W : ℕ) (xs ys : List ℕ) :
    mergeSpanWList W xs ys = List.zipWith (mergeSpanW W) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => unfold mergeSpanWList; rw [forceNat_eq, ih]; rfl

noncomputable def treeW (W : ℕ) (leaf : ℕ → ℕ → ℕ) (L : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, w, bits => if Nat.beq bits 0 then 0 else leaf w bits
  | d + 1, w, bits =>
    if Nat.beq bits 0 then 0
    else
      let half := Nat.mul L (Nat.shiftLeft 1 d)
      forceNat (Nat.land bits (allBitsRaw half)) fun b0 =>
      forceNat (treeW W leaf L d w b0) fun x =>
      forceNat (Nat.shiftRight bits half) fun b1 =>
      forceNat (treeW W leaf L d (Nat.add w (Nat.shiftLeft 1 d)) b1) fun y =>
        mergeSpanW W x y

noncomputable def treeWList (W G : ℕ) (leaf : ℕ → ℕ → List ℕ) (L : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, w, bits => if Nat.beq bits 0 then List.replicate G 0 else leaf w bits
  | d + 1, w, bits =>
    if Nat.beq bits 0 then List.replicate G 0
    else
      let half := Nat.mul L (Nat.shiftLeft 1 d)
      forceNat (Nat.land bits (allBitsRaw half)) fun b0 =>
      forceList (treeWList W G leaf L d w b0) fun xs =>
      forceNat (Nat.shiftRight bits half) fun b1 =>
      forceList (treeWList W G leaf L d (Nat.add w (Nat.shiftLeft 1 d)) b1) fun ys =>
        mergeSpanWList W xs ys

theorem treeWList_eq {α : Type*} (W : ℕ) (us : List α) (leaf1 : α → ℕ → ℕ → ℕ) (L d : ℕ) :
    ∀ w bits, treeWList W us.length (fun w bits => us.map fun u => leaf1 u w bits) L d w bits =
      us.map (fun u => treeW W (leaf1 u) L d w bits) := by
  have hrep : List.replicate us.length 0 = us.map (fun _ => 0) := by
    induction us with | nil => rfl | cons _ _ ih => rw [List.length_cons, List.replicate_succ, List.map_cons, ih]
  induction d with
  | zero =>
    intro w bits; unfold treeWList; by_cases h0 : Nat.beq bits 0 = true
    · simp only [h0, ite_true, hrep]; apply List.map_congr_left; intro u _; conv_rhs => unfold treeW
      simp [h0]
    · simp only [h0, ite_false]; apply List.map_congr_left; intro u _; conv_rhs => unfold treeW
      simp [h0]
  | succ d ih =>
    intro w bits; unfold treeWList; by_cases h0 : Nat.beq bits 0 = true
    · simp only [h0, ite_true, hrep]; apply List.map_congr_left; intro u _; conv_rhs => unfold treeW
      simp [h0]
    · have hbf : Nat.beq bits 0 = false := by cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd h h0
      simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq, forceList_eq, mergeSpanWList_eq, ih]
      have hdiag : ∀ (f g : α → ℕ) (ls : List α), List.zipWith (mergeSpanW W) (ls.map f) (ls.map g) =
          ls.map (fun a => mergeSpanW W (f a) (g a)) := by
        intro f g ls; induction ls with | nil => rfl | cons a ls ih' => simp [ih']
      rw [hdiag]; apply List.map_congr_left; intro u _; conv_rhs => unfold treeW
      simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq]

def mkTagVecW (W q L : ℕ) (tagFn : ℕ → ℕ) : ℕ :=
  packW W (L + 2 * q) (fun i => tagFn (val6 0 i % q))

theorem val6_mod_periodic (q s : ℕ) (hq : 0 < q) :
    val6 0 s % q = val6 0 (s % (2 * q)) % q := by
  have hdiv := Nat.div_add_mod s (2 * q)
  have hpar : s % 2 = (s % (2 * q)) % 2 := (Nat.mod_mod_of_dvd s ⟨q, rfl⟩).symm
  have hv' : val6 0 s = val6 0 (s % (2 * q)) + 6 * q * (s / (2 * q)) := by
    unfold val6; rw [hpar]
    have h3 : 3 * s = 3 * (2 * q * (s / (2 * q)) + s % (2 * q)) := congrArg (3 * ·) hdiv.symm
    rw [h3]; ring
  rw [hv', show 6 * q * (s / (2 * q)) = q * (6 * (s / (2 * q))) by ring, Nat.add_mul_mod_self_left]

theorem mkTagVecW_lane {W q L : ℕ} {tagFn : ℕ → ℕ}
    (hW : 0 < W) (hq : 0 < q) (htag : ∀ r < q, tagFn r < 2 ^ W) (s0 : ℕ) :
    ((mkTagVecW W q L tagFn >>> (W * (s0 % (2 * q)))) &&& (2 ^ (W * L) - 1)) =
      packW W L (fun i => tagFn (val6 0 (s0 + i) % q)) := by
  set r0 := s0 % (2 * q)
  have hr0 : r0 < 2 * q := Nat.mod_lt s0 (by omega)
  have hlt_all : ∀ i < L + 2 * q, tagFn (val6 0 i % q) < 2 ^ W := fun i _ => htag _ (Nat.mod_lt _ hq)
  have hrhs_lt : ∀ i < L, tagFn (val6 0 (s0 + i) % q) < 2 ^ W := fun i _ => htag _ (Nat.mod_lt _ hq)
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < W * L
  · simp only [decide_eq_true hk, Bool.and_true]
    have hi : k / W < L := Nat.div_lt_of_lt_mul hk
    have hi_all : r0 + k / W < L + 2 * q := by omega
    have hidx : W * r0 + k = W * (r0 + k / W) + k % W := by have := Nat.div_add_mod k W; rw [Nat.mul_add]; omega
    have htb_lhs : (mkTagVecW W q L tagFn).testBit (W * r0 + k) =
        (tagFn (val6 0 (r0 + k / W) % q)).testBit (k % W) := by
      unfold mkTagVecW; rw [hidx, ← packW_get (w := W) (L := L + 2 * q) hi_all hlt_all,
        Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]; simp [Nat.mod_lt k hW]
    have htb_rhs : (packW W L (fun i => tagFn (val6 0 (s0 + i) % q))).testBit k =
        (tagFn (val6 0 (s0 + k / W) % q)).testBit (k % W) := by
      rw [← packW_get (w := W) (L := L) hi hrhs_lt, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_two_pow_sub_one, Nat.div_add_mod k W]; simp [Nat.mod_lt k hW]
    rw [htb_lhs, htb_rhs]
    have hmod_eq : val6 0 (r0 + k / W) % q = val6 0 (s0 + k / W) % q := by
      rw [val6_mod_periodic q (r0 + k / W) hq, val6_mod_periodic q (s0 + k / W) hq]
      congr 2; dsimp [r0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_eq]
  · simp only [decide_eq_false hk, Bool.and_false]
    exact (Nat.testBit_lt_two_pow ((packW_lt hrhs_lt).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm


structure Exp64Ctx32 where
  phi : ℕ
  S : ℕ
  binSpread : List (ℕ × ℕ × ℕ)
  sp12 : List (ℕ × ℕ × ℕ)
  sp24 : List (ℕ × ℕ × ℕ)
  sp48 : List (ℕ × ℕ × ℕ)
  sp816 : List (ℕ × ℕ × ℕ)
  sp1632 : List (ℕ × ℕ × ℕ)

noncomputable def mkExp64Ctx32 (phi d_phi : ℕ) : Exp64Ctx32 :=
  let S := Nat.mul 64 phi
  { phi, S,
    binSpread := mkSpreadList 64 S 9 9,
    sp12 := mkLaneSpread 1 9 S phi d_phi,
    sp24 := mkLaneSpread 2 9 S phi d_phi,
    sp48 := mkLaneSpread 4 9 S phi d_phi,
    sp816 := mkLaneSpread 8 9 S phi d_phi,
    sp1632 := mkLaneSpread 16 9 S phi d_phi }

noncomputable def expandOne64Tile32 (ctx : Exp64Ctx32) (tile64 : ℕ) : ℕ :=
  if Nat.beq tile64 0 then 0
  else
    forceNat (spreadList ctx.binSpread tile64) fun t1 =>
    forceNat (spreadLanePre ctx.sp12 t1) fun t2 =>
    forceNat (spreadLanePre ctx.sp24 t2) fun t4 =>
    forceNat (spreadLanePre ctx.sp48 t4) fun t8 =>
    forceNat (spreadLanePre ctx.sp816 t8) fun t16 =>
      spreadLanePre ctx.sp1632 t16

noncomputable def expandOne64Range32 (ctx : Exp64Ctx32) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, x => expandOne64Tile32 ctx (Nat.land x (allBitsRaw 32768))
  | n + 2, fuel, x =>
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
      if Nat.beq x 0 then 0
      else
        let m := Nat.div (n + 2) 2
        let r := Nat.sub (n + 2) m
        let shIn := Nat.mul 32768 m
        forceNat (Nat.land x (allBitsRaw shIn)) fun xL =>
        forceNat (Nat.shiftRight x shIn) fun xR =>
        forceNat (expandOne64Range32 ctx m fuel' xL) fun yL =>
        forceNat (expandOne64Range32 ctx r fuel' xR) fun yR =>
          Nat.add yL (Nat.shiftLeft yR (Nat.mul ctx.S (Nat.mul 512 m)))

theorem expandOne64Tile32_eq {phi d_phi : ℕ} {f : ℕ → ℕ → ℕ}
    (hphi2 : 2 ≤ phi) (hphi64 : phi ≤ 64) (hdphi : phi ≤ 2 ^ d_phi)
    (hf : ∀ t < 512, ∀ j < phi, f t j < 2) :
    expandOne64Tile32 (mkExp64Ctx32 phi d_phi) (packW 64 512 (fun t => packW 1 phi (f t))) =
      packW (64 * phi) 512 (fun t => packW 32 phi (f t)) := by
  have hphi0 : 0 < phi := by omega
  unfold expandOne64Tile32
  by_cases hz : packW 64 512 (fun t => packW 1 phi (f t)) = 0
  · rw [hz]; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
    symm; unfold packW; apply Finset.sum_eq_zero; intro t ht
    have ht' := Finset.mem_range.mp ht
    have hbin0 : packW 1 phi (f t) = 0 := by
      have hg := packW_get (w := 64) (L := 512) ht' (fun k hk => (packW_lt (w := 1) (L := phi) (hf k hk)).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [hz] at hg; simpa using hg.symm
    have hinner0 : packW 32 phi (f t) = 0 := by
      unfold packW; apply Finset.sum_eq_zero; intro j hj
      have hgj := packW_get (w := 1) (L := phi) (Finset.mem_range.mp hj) (hf t ht')
      rw [hbin0] at hgj; have : f t j = 0 := by simpa using hgj.symm
      simp [this]
    change packW 32 phi (f t) * _ = 0; simp [hinner0]
  · have hbf : Nat.beq (packW 64 512 (fun t => packW 1 phi (f t))) 0 = false := by
      cases h : Nat.beq (packW 64 512 (fun t => packW 1 phi (f t))) 0 with
      | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
    simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq, mkExp64Ctx32]
    have hlt64 : ∀ t < 512, packW 1 phi (f t) < 2 ^ 64 := fun t ht =>
      (packW_lt (w := 1) (L := phi) (hf t ht)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hsp0 := spreadList_eq (w := 64) (S := 64 * phi) (D := 9) (f := fun t => packW 1 phi (f t)) (by decide) (by omega) hlt64
    have hsp1 := spreadLanePre_eq (wLane := 1) (D := 9) (S := 64 * phi) (phi := phi) (d_phi := d_phi) (f := f)
      (by decide) hphi0 hdphi (by omega) hf
    have hsp2 := spreadLanePre_eq (wLane := 2) (D := 9) (S := 64 * phi) (phi := phi) (d_phi := d_phi) (f := f)
      (by decide) hphi0 hdphi (by omega) (fun t ht j hj => (hf t ht j hj).trans (by decide))
    have hsp4 := spreadLanePre_eq (wLane := 4) (D := 9) (S := 64 * phi) (phi := phi) (d_phi := d_phi) (f := f)
      (by decide) hphi0 hdphi (by omega) (fun t ht j hj => (hf t ht j hj).trans (by decide))
    have hsp8 := spreadLanePre_eq (wLane := 8) (D := 9) (S := 64 * phi) (phi := phi) (d_phi := d_phi) (f := f)
      (by decide) hphi0 hdphi (by omega) (fun t ht j hj => (hf t ht j hj).trans (by decide))
    have hsp16 := spreadLanePre_eq (wLane := 16) (D := 9) (S := 64 * phi) (phi := phi) (d_phi := d_phi) (f := f)
      (by decide) hphi0 hdphi (by omega) (fun t ht j hj => (hf t ht j hj).trans (by decide))
    rw [show (2 ^ 9 : ℕ) = 512 by rfl] at hsp0 hsp1 hsp2 hsp4 hsp8 hsp16
    rw [show Nat.mul 64 phi = 64 * phi from rfl, hsp0, hsp1, hsp2, hsp4, hsp8, hsp16]

theorem expandOne64Range32_eq {phi d_phi : ℕ}
    (hphi2 : 2 ≤ phi) (hphi64 : phi ≤ 64) (hdphi : phi ≤ 2 ^ d_phi) :
    ∀ fuel n (f : ℕ → ℕ → ℕ),
      n ≤ 2 ^ fuel →
      (∀ t < 512 * n, ∀ j < phi, f t j < 2) →
      expandOne64Range32 (mkExp64Ctx32 phi d_phi) n fuel (packW 64 (512 * n) (fun t => packW 1 phi (f t))) =
        packW (64 * phi) (512 * n) (fun t => packW 32 phi (f t)) := by
  intro fuel; induction fuel with
  | zero =>
    intro n f hn hf
    match n with
    | 0 => simp [expandOne64Range32, packW]
    | 1 =>
      unfold expandOne64Range32
      have hlt : packW 64 (512 * 1) (fun t => packW 1 phi (f t)) < 2 ^ 32768 := by
        simpa using packW_lt (w := 64) (L := 512) (fun t ht =>
          (packW_lt (hf t (by omega))).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have hand : Nat.land (packW 64 (512 * 1) (fun t => packW 1 phi (f t))) (allBitsRaw 32768) =
          packW 64 512 (fun t => packW 1 phi (f t)) := by
        rw [allBitsRaw_eq]; change (_ &&& allBits 32768) = _
        rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt, Nat.mul_one]
      rw [hand, Nat.mul_one]
      exact expandOne64Tile32_eq hphi2 hphi64 hdphi (fun t ht j hj => hf t (by omega) j hj)
    | n + 2 => simp at hn
  | succ fuel' ih =>
    intro n f hn hf
    match n with
    | 0 => simp [expandOne64Range32, packW]
    | 1 =>
      unfold expandOne64Range32
      have hlt : packW 64 (512 * 1) (fun t => packW 1 phi (f t)) < 2 ^ 32768 := by
        simpa using packW_lt (w := 64) (L := 512) (fun t ht =>
          (packW_lt (hf t (by omega))).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have hand : Nat.land (packW 64 (512 * 1) (fun t => packW 1 phi (f t))) (allBitsRaw 32768) =
          packW 64 512 (fun t => packW 1 phi (f t)) := by
        rw [allBitsRaw_eq]; change (_ &&& allBits 32768) = _
        rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt, Nat.mul_one]
      rw [hand, Nat.mul_one]
      exact expandOne64Tile32_eq hphi2 hphi64 hdphi (fun t ht j hj => hf t (by omega) j hj)
    | n + 2 =>
      unfold expandOne64Range32
      by_cases hz : packW 64 (512 * (n + 2)) (fun t => packW 1 phi (f t)) = 0
      · rw [hz]; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
        symm; unfold packW; apply Finset.sum_eq_zero; intro t ht
        have ht' := Finset.mem_range.mp ht
        have hbin0 : packW 1 phi (f t) = 0 := by
          have hg := packW_get (w := 64) (L := 512 * (n + 2)) ht' (fun k hk =>
            (packW_lt (w := 1) (L := phi) (hf k hk)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          rw [hz] at hg; simpa using hg.symm
        have hinner0 : packW 32 phi (f t) = 0 := by
          unfold packW; apply Finset.sum_eq_zero; intro j hj
          have hgj := packW_get (w := 1) (L := phi) (Finset.mem_range.mp hj) (hf t ht')
          rw [hbin0] at hgj; have : f t j = 0 := by simpa using hgj.symm
          simp [this]
        change packW 32 phi (f t) * _ = 0; simp [hinner0]
      · have hbf : Nat.beq (packW 64 (512 * (n + 2)) (fun t => packW 1 phi (f t))) 0 = false := by
          cases h : Nat.beq (packW 64 (512 * (n + 2)) (fun t => packW 1 phi (f t))) 0 with
          | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
        simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq]
        set m := (n + 2) / 2; set r := (n + 2) - m
        have hmr : m + r = n + 2 := by dsimp [m, r]; omega
        have hm_le : m ≤ 2 ^ fuel' := by
          have : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by rw [pow_succ']
          dsimp [m]; omega
        have hr_le : r ≤ 2 ^ fuel' := by
          have : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by rw [pow_succ']
          dsimp [m, r]; omega
        have h512 : 512 * (n + 2) = 512 * m + 512 * r := by omega
        have hsp := packW_split (w := 64) (A := 512 * m) (B := 512 * r) (f := fun t => packW 1 phi (f t))
          (fun t ht => (packW_lt (w := 1) (L := phi) (hf t (by omega))).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [← h512] at hsp
        have h32k : 32768 * m = 64 * (512 * m) := by ring
        have hxL : Nat.land (packW 64 (512 * (n + 2)) fun t => packW 1 phi (f t)) (allBitsRaw (32768 * m)) =
            packW 64 (512 * m) (fun t => packW 1 phi (f t)) := by
          rw [allBitsRaw_eq, h32k]; change (_ &&& allBits (64 * (512 * m))) = _
          rw [allBits_eq]; exact hsp.1
        have hxR : Nat.shiftRight (packW 64 (512 * (n + 2)) fun t => packW 1 phi (f t)) (32768 * m) =
            packW 64 (512 * r) (fun t => packW 1 phi (f (512 * m + t))) := by
          rw [h32k]; exact hsp.2
        have hm_eq : (n + 2).div 2 = m := rfl
        have hr_eq : (n + 2).sub m = r := rfl
        rw [hm_eq, hr_eq, show Nat.mul 32768 m = 32768 * m from rfl, hxL, hxR]
        rw [ih m f hm_le (fun t ht j hj => hf t (by omega) j hj),
          ih r (fun t => f (512 * m + t)) hr_le (fun t ht j hj => hf (512 * m + t) (by omega) j hj)]
        change packW (64 * phi) (512 * m) _ + (packW (64 * phi) (512 * r) _ <<< (64 * phi * (512 * m))) = _
        rw [packW_append, ← h512]
        unfold packW; refine Finset.sum_congr rfl fun t _ => ?_
        refine congrArg (· * _) ?_; dsimp only; by_cases htm : t < 512 * m
        · simp [htm]
        · simp [htm, show 512 * m + (t - 512 * m) = t by omega]


noncomputable def forceList3 : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → ℕ) → ℕ
  | [], k => k []
  | (a, b, c) :: rest, k =>
    forceNat a fun a' => forceNat b fun b' => forceNat c fun c' =>
      forceList3 rest fun rest' => k ((a', b', c') :: rest')

theorem forceList3_eq : ∀ (l : List (ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ) → ℕ), forceList3 l k = k l
  | [], _ => rfl
  | (_, _, _) :: rest, k => by unfold forceList3; simp only [forceNat_eq]; exact forceList3_eq rest _

/-- Refined `treeW_val` where `hleaf` receives the exact slice of `bits`. -/
theorem treeW_val_bits {W L d : ℕ} {leaf : ℕ → ℕ → ℕ} {val : ℕ → ℕ} :
    ∀ w bits,
      (∀ w', w ≤ w' → w' < w + 2 ^ d →
        let b := (bits >>> (L * (w' - w))) &&& allBits L
        spanValW W (leaf w' b) =
          ∑ i ∈ Finset.range L, if b.testBit i = true then val (L * w' + i) else 0) →
      bits < 2 ^ (L * 2 ^ d) →
      spanValW W (treeW W leaf L d w bits) =
        ∑ i ∈ Finset.range (L * 2 ^ d), if bits.testBit i = true then val (L * w + i) else 0 := by
  induction d with
  | zero =>
    intro w bits hleaf hlt
    unfold treeW
    by_cases h0 : bits = 0
    · subst h0; simp only [show Nat.beq 0 0 = true from rfl, ite_true, spanValW_zero]
      symm; apply Finset.sum_eq_zero; intro i _; simp [Nat.zero_testBit]
    · have hf : Nat.beq bits 0 = false := by
        cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) h0
      simp only [hf, Bool.false_eq_true, ite_false, pow_zero, Nat.mul_one] at hlt ⊢
      have hb_eq : (bits >>> (L * (w - w))) &&& allBits L = bits := by
        rw [Nat.sub_self, Nat.mul_zero, Nat.shiftRight_zero, allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
      have hl := hleaf w le_rfl (by omega)
      dsimp only at hl; rw [hb_eq] at hl; exact hl
  | succ d ih =>
    intro w bits hleaf hlt
    unfold treeW
    by_cases h0 : bits = 0
    · subst h0; simp only [show Nat.beq 0 0 = true from rfl, ite_true, spanValW_zero]
      symm; apply Finset.sum_eq_zero; intro i _; simp [Nat.zero_testBit]
    · have hf : Nat.beq bits 0 = false := by
        cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) h0
      have hsh1 : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
      simp only [hf, Bool.false_eq_true, ite_false, forceNat_eq, hsh1]
      rw [spanValW_merge]
      have h2d : L * 2 ^ (d + 1) = L * 2 ^ d + L * 2 ^ d := by rw [pow_succ]; ring
      have hb0_lt : Nat.land bits (allBitsRaw (L * 2 ^ d)) < 2 ^ (L * 2 ^ d) := by rw [allBitsRaw_eq]; exact subF_lt
      have hb1_lt : Nat.shiftRight bits (L * 2 ^ d) < 2 ^ (L * 2 ^ d) := by
        change bits >>> (L * 2 ^ d) < _; rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul; rw [← pow_add, ← h2d]; exact hlt
      have hL_sl : ∀ w', w ≤ w' → w' < w + 2 ^ d →
          ((Nat.land bits (allBitsRaw (L * 2 ^ d))) >>> (L * (w' - w))) &&& allBits L =
            (bits >>> (L * (w' - w))) &&& allBits L := fun w' h1 h2 => by
        apply Nat.eq_of_testBit_eq; intro k
        change (((bits &&& allBitsRaw (L * 2 ^ d)) >>> (L * (w' - w))) &&& allBits L).testBit k = _
        rw [allBitsRaw_eq, allBits_eq, allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight,
            Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
            Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
        by_cases hk : k < L
        · have hle : L * (w' - w) + k < L * 2 ^ d := by
            have : w' - w + 1 ≤ 2 ^ d := by omega
            calc L * (w' - w) + k < L * (w' - w) + L := Nat.add_lt_add_left hk _
              _ = L * (w' - w + 1) := by ring
              _ ≤ L * 2 ^ d := Nat.mul_le_mul_left L this
          simp [hk, hle]
        · simp [hk]
      have hR_sl : ∀ w', w + 2 ^ d ≤ w' → w' < w + 2 ^ d + 2 ^ d →
          ((Nat.shiftRight bits (L * 2 ^ d)) >>> (L * (w' - (w + 2 ^ d)))) &&& allBits L =
            (bits >>> (L * (w' - w))) &&& allBits L := fun w' h1 h2 => by
        change ((bits >>> (L * 2 ^ d)) >>> (L * (w' - (w + 2 ^ d)))) &&& allBits L = _
        rw [← Nat.shiftRight_add, show L * 2 ^ d + L * (w' - (w + 2 ^ d)) = L * (w' - w) by
          rw [← Nat.mul_add]; congr 1; omega]
      change spanValW W (treeW W leaf L d w (Nat.land bits (allBitsRaw (L * 2 ^ d)))) +
          spanValW W (treeW W leaf L d (w + 2 ^ d) (Nat.shiftRight bits (L * 2 ^ d))) = _
      rw [ih w _ (fun w' h1 h2 => by dsimp only; rw [hL_sl w' h1 h2]; exact hleaf w' h1 (by omega)) hb0_lt,
          ih (w + 2 ^ d) _ (fun w' h1 h2 => by dsimp only; rw [hR_sl w' h1 h2]; exact hleaf w' (by omega) (by rw [pow_succ]; omega)) hb1_lt,
          h2d, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        change (if (bits &&& allBitsRaw (L * 2 ^ d)).testBit i = true then _ else _) = _
        rw [allBitsRaw_eq, allBits_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi', Bool.and_true]
      · refine Finset.sum_congr rfl fun i _ => ?_
        change (if (bits >>> (L * 2 ^ d)).testBit i = true then _ else _) = _
        rw [Nat.testBit_shiftRight, show L * (w + 2 ^ d) + i = L * w + (L * 2 ^ d + i) by ring]

/-- Strided sparse `MovesW`: only active lanes (`j % K = 0`) move; empty lanes (`j % K ≠ 0`) have `x j = 0, a j = 0`. -/
structure MovesWSparse (a : ℕ → ℕ) (K n : ℕ) : Prop where
  le : ∀ j < n, j % K = 0 → a j ≤ j
  mono : ∀ j j', j ≤ j' → j' < n → j % K = 0 → j' % K = 0 → a j ≤ a j' ∧ a j' - a j ≤ j' - j
  zero : ∀ j < n, j % K ≠ 0 → a j = 0

private theorem MovesWSparse.coll {a : ℕ → ℕ} {K n b j j' : ℕ} (h : MovesWSparse a K n)
    (hj : j < n) (hj' : j' < n) (hjk : j % K = 0) (hj'k : j' % K = 0)
    (he : posAtW a b j = posAtW a b j') : a j / 2 ^ b = a j' / 2 ^ b := by
  wlog hle : j ≤ j' generalizing j j'
  · exact (this hj' hj hj'k hjk he.symm (Nat.le_of_not_le hle)).symm
  obtain ⟨m1, m2⟩ := h.mono j j' hle hj' hjk hj'k
  have l1 := h.le j hj hjk; have l2 := h.le j' hj' hj'k
  unfold posAtW at he
  have d1 := Nat.div_add_mod (a j) (2 ^ b); have d2 := Nat.div_add_mod (a j') (2 ^ b)
  have e1 : a j % 2 ^ b ≤ a j := Nat.mod_le _ _; have e2 : a j' % 2 ^ b ≤ a j' := Nat.mod_le _ _
  apply le_antisymm (Nat.div_le_div_right m1)
  have h3 : 2 ^ b * (a j' / 2 ^ b) ≤ 2 ^ b * (a j / 2 ^ b) := by
    generalize 2 ^ b * (a j' / 2 ^ b) = u at d2 ⊢
    generalize 2 ^ b * (a j / 2 ^ b) = v at d1 ⊢
    generalize a j % 2 ^ b = r at *; generalize a j' % 2 ^ b = r' at *; omega
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

private theorem posAtW_succ_sparse {a : ℕ → ℕ} {K n : ℕ} (h : MovesWSparse a K n) (b : ℕ) {j : ℕ}
    (hj : j < n) (hjk : j % K = 0) :
    posAtW a b j = posAtW a (b + 1) j + (if a j / 2 ^ b % 2 = 1 then 2 ^ b else 0) := by
  have l1 := h.le j hj hjk; unfold posAtW
  have e := Nat.mod_pow_succ (b := 2) (k := b) (x := a j)
  have e1 : a j % 2 ^ (b + 1) ≤ a j := Nat.mod_le _ _
  rcases Nat.mod_two_eq_zero_or_one (a j / 2 ^ b) with h2 | h2
  · rw [h2, Nat.mul_zero, Nat.add_zero] at e; simp [h2, e]
  · rw [h2, Nat.mul_one] at e; simp only [h2, ite_true]
    generalize a j % 2 ^ (b + 1) = r at *; generalize a j % 2 ^ b = r' at *; generalize 2 ^ b = q at *; omega

private def RoundInvWSparse (W K : ℕ) (x a : ℕ → ℕ) (n b X M : ℕ) : Prop :=
  X = packW W n (fun i => ∑ j ∈ Finset.range n, if j % K = 0 ∧ posAtW a b j = i then x j else 0) ∧
  ∃ mm : ℕ → ℕ, M = packW W n mm ∧ (∀ i < n, mm i < 2 ^ W) ∧
    (∀ j < n, j % K = 0 → mm (posAtW a b j) / 2 ^ b = a j / 2 ^ b) ∧
    (∀ i < n, (∀ j < n, j % K = 0 → posAtW a b j ≠ i) → mm i = 0)

private theorem roundW_step_sparse {W K : ℕ} {x a : ℕ → ℕ} {n b X M : ℕ}
    (hb : b < W) (ha : MovesWSparse a K n)
    (hsum_lt : ∀ i < n, (∑ j ∈ Finset.range n, if j % K = 0 ∧ posAtW a b j = i then x j else 0) < 2 ^ W)
    (h : RoundInvWSparse W K x a n b X M) :
    let Kmsk := ((M >>> b) &&& packW W n (fun _ => 1)) * (2 ^ W - 1)
    RoundInvWSparse W K x a n (b + 1)
      ((X ^^^ (X &&& Kmsk)) + ((X &&& Kmsk) >>> (W * 2 ^ b)))
      ((M ^^^ (M &&& Kmsk)) ||| ((M &&& Kmsk) >>> (W * 2 ^ b))) := by
  intro Kmsk
  obtain ⟨hX, mm, hM, hm, hpart, hzero⟩ := h
  set s := 2 ^ b
  have hpos_lt : ∀ c, ∀ j < n, posAtW a c j < n := fun _ j hj => (Nat.sub_le _ _).trans_lt hj
  set g : ℕ → ℕ := fun i => ∑ j ∈ Finset.range n, if j % K = 0 ∧ posAtW a b j = i then x j else 0
  set u : ℕ → ℕ := fun i => mm i / s % 2
  have hKl : ∀ i < n, u i * (2 ^ W - 1) < 2 ^ W := fun i _ => by
    rcases Nat.mod_two_eq_zero_or_one (mm i / s) with h0 | h1
    · dsimp [u]; rw [h0, Nat.zero_mul]; positivity
    · dsimp [u]; rw [h1, Nat.one_mul]; exact Nat.sub_lt (by positivity) (by decide)
  have hK : Kmsk = packW W n (fun i => u i * (2 ^ W - 1)) := by dsimp [Kmsk]; rw [hM]; exact packW_round_mask hb hm
  have lane : ∀ (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ W) →
      packW W n f &&& Kmsk = packW W n (fun i => if u i = 1 then f i else 0) := fun f hf => by
    rw [hK, packW_and_packW hf hKl]
    unfold packW; refine Finset.sum_congr rfl fun i hi => ?_
    congr 1; rcases Nat.mod_two_eq_zero_or_one (mm i / s) with h0 | h1
    · simp only [u, h0, Nat.zero_mul, Nat.and_zero, show ¬(0 = 1) by decide, ite_false]
    · simp only [u, h1, Nat.one_mul, ite_true, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (hf i (Finset.mem_range.mp hi))]
  have lanel : ∀ (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ W) → ∀ i < n, (if u i = 1 then f i else 0) < 2 ^ W :=
    fun f hf i hi => by split_ifs; exact hf i hi; positivity
  have lanex : ∀ (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ W) →
      packW W n f ^^^ packW W n (fun i => if u i = 1 then f i else 0) =
        packW W n (fun i => if u i = 1 then 0 else f i) := fun f hf => by
    rw [packW_xor_packW hf (lanel f hf)]
    unfold packW; refine Finset.sum_congr rfl fun i _ => by congr 1; by_cases h1 : u i = 1 <;> simp [h1]
  have hub : ∀ j < n, j % K = 0 → u (posAtW a b j) = a j / s % 2 := fun j hj hjk => by
    show mm (posAtW a b j) / s % 2 = _; rw [hpart j hj hjk]
  have hsucc : ∀ j < n, j % K = 0 → posAtW a b j = posAtW a (b + 1) j + (if a j / s % 2 = 1 then s else 0) :=
    fun j hj hjk => posAtW_succ_sparse ha b hj hjk
  constructor
  · rw [hX, lane g hsum_lt, lanex g hsum_lt, packW_shr_lanes (lanel g hsum_lt), packW_add]
    unfold packW; refine Finset.sum_congr rfl fun i _ => ?_; congr 1
    have e1 : (if u i = 1 then 0 else g i) =
        ∑ j ∈ Finset.range n, if j % K = 0 ∧ posAtW a b j = i ∧ a j / s % 2 ≠ 1 then x j else 0 := by
      by_cases h1 : u i = 1
      · simp only [h1, ite_true]; symm; apply Finset.sum_eq_zero; intro j hj; rw [ite_eq_right_iff]
        rintro ⟨hjk, h2, h3⟩; exact absurd (by rw [← hub j (Finset.mem_range.mp hj) hjk, h2, h1]) h3
      · simp only [h1, ite_false]; apply Finset.sum_congr rfl; intro j hj
        by_cases hjk : j % K = 0
        · by_cases h2 : posAtW a b j = i
          · have h3 : a j / s % 2 ≠ 1 := by rw [← hub j (Finset.mem_range.mp hj) hjk, h2]; exact h1
            simp [hjk, h2, h3]
          · simp [hjk, h2]
        · simp [hjk]
    have e2 : (if i + s < n then (if u (i + s) = 1 then g (i + s) else 0) else 0) =
        ∑ j ∈ Finset.range n, if j % K = 0 ∧ posAtW a b j = i + s ∧ a j / s % 2 = 1 then x j else 0 := by
      by_cases h0 : i + s < n
      · simp only [h0, ite_true]
        by_cases h1 : u (i + s) = 1
        · simp only [h1, ite_true]; apply Finset.sum_congr rfl; intro j hj
          by_cases hjk : j % K = 0
          · by_cases h2 : posAtW a b j = i + s
            · have h3 : a j / s % 2 = 1 := by rw [← hub j (Finset.mem_range.mp hj) hjk, h2]; exact h1
              simp [hjk, h2, h3]
            · simp [hjk, h2]
          · simp [hjk]
        · simp only [h1, ite_false]; symm; apply Finset.sum_eq_zero; intro j hj; rw [ite_eq_right_iff]
          rintro ⟨hjk, h2, h3⟩; exact absurd (by rw [← h2, hub j (Finset.mem_range.mp hj) hjk, h3]) h1
      · simp only [h0, ite_false]; symm; apply Finset.sum_eq_zero; intro j hj; rw [ite_eq_right_iff]
        rintro ⟨_, h2, _⟩; have := hpos_lt b j (Finset.mem_range.mp hj); omega
    dsimp only; rw [e1, e2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    by_cases hjk : j % K = 0
    · have h2 := hsucc j (Finset.mem_range.mp hj) hjk
      by_cases h3 : a j / s % 2 = 1
      · simp only [h3, ite_true] at h2
        by_cases h4 : posAtW a (b + 1) j = i
        · simp [hjk, h3, h4, show posAtW a b j = i + s by omega]
        · have hne : posAtW a b j ≠ i + s := by omega
          simp [hjk, h3, h4, hne]
      · simp only [h3, ite_false, Nat.add_zero] at h2; rw [h2]
        by_cases h4 : posAtW a (b + 1) j = i <;> simp [hjk, h4, h3]
    · simp [hjk]
  · rw [hM, lane mm hm, lanex mm hm, packW_shr_lanes (lanel mm hm)]
    have f1 : ∀ i < n, (if u i = 1 then 0 else mm i) < 2 ^ W := fun i hi => by split_ifs; positivity; exact hm i hi
    have f2 : ∀ i < n, (if i + s < n then (if u (i + s) = 1 then mm (i + s) else 0) else 0) < 2 ^ W := fun i _ => by
      by_cases h0 : i + s < n
      · simp only [h0, ite_true]; exact lanel mm hm _ h0
      · simp only [h0, ite_false]; positivity
    rw [packW_or_packW f1 f2]
    refine ⟨_, rfl, fun i hi => Nat.or_lt_two_pow (f1 i hi) (f2 i hi), ?_, ?_⟩
    · intro j hj hjk
      have hbig : ∀ v : ℕ, v / 2 ^ (b + 1) = v >>> (b + 1) := fun v => (Nat.shiftRight_eq_div_pow v _).symm
      have c1 : (if u (posAtW a (b + 1) j) = 1 then 0 else mm (posAtW a (b + 1) j)) = 0 ∨
          (if u (posAtW a (b + 1) j) = 1 then 0 else mm (posAtW a (b + 1) j)) / 2 ^ (b + 1) = a j / 2 ^ (b + 1) := by
        by_cases h1 : u (posAtW a (b + 1) j) = 1
        · left; simp [h1]
        · simp only [h1, ite_false]
          by_cases h2 : ∀ j' < n, j' % K = 0 → posAtW a b j' ≠ posAtW a (b + 1) j
          · left; exact hzero _ (hpos_lt _ _ hj) h2
          · right; push_neg at h2; obtain ⟨j', hj', hj'k, h3⟩ := h2
            have h4 : a j' / s % 2 ≠ 1 := by rw [← hub j' hj' hj'k, h3]; exact h1
            have h5 := hsucc j' hj' hj'k; simp only [h4, ite_false, Nat.add_zero] at h5
            have h6 := ha.coll hj' hj hj'k hjk (b := b + 1) (by rw [← h5, h3])
            rw [← h6, ← h3, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpart j' hj' hj'k]
      have c2 : (if posAtW a (b + 1) j + s < n then (if u (posAtW a (b + 1) j + s) = 1 then mm (posAtW a (b + 1) j + s) else 0) else 0) = 0 ∨
          (if posAtW a (b + 1) j + s < n then (if u (posAtW a (b + 1) j + s) = 1 then mm (posAtW a (b + 1) j + s) else 0) else 0) / 2 ^ (b + 1) =
            a j / 2 ^ (b + 1) := by
        by_cases h0 : posAtW a (b + 1) j + s < n
        · simp only [h0, ite_true]
          by_cases h1 : u (posAtW a (b + 1) j + s) = 1
          · simp only [h1, ite_true]
            by_cases h2 : ∀ j' < n, j' % K = 0 → posAtW a b j' ≠ posAtW a (b + 1) j + s
            · left; exact hzero _ h0 h2
            · right; push_neg at h2; obtain ⟨j', hj', hj'k, h3⟩ := h2
              have h4 : a j' / s % 2 = 1 := by rw [← hub j' hj' hj'k, h3]; exact h1
              have h5 := hsucc j' hj' hj'k; simp only [h4, ite_true] at h5
              have h6 := ha.coll hj' hj hj'k hjk (b := b + 1) (by omega)
              rw [← h6, ← h3, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpart j' hj' hj'k]
          · left; simp [h1]
        · left; simp [h0]
      have c3 : (if u (posAtW a (b + 1) j) = 1 then 0 else mm (posAtW a (b + 1) j)) / 2 ^ (b + 1) = a j / 2 ^ (b + 1) ∨
          (if posAtW a (b + 1) j + s < n then (if u (posAtW a (b + 1) j + s) = 1 then mm (posAtW a (b + 1) j + s) else 0) else 0) / 2 ^ (b + 1) =
            a j / 2 ^ (b + 1) := by
        have h5 := hsucc j hj hjk
        by_cases h4 : a j / s % 2 = 1
        · right; simp only [h4, ite_true] at h5
          have h6 : u (posAtW a (b + 1) j + s) = 1 := by rw [← h5, hub j hj hjk, h4]
          have h7 : posAtW a (b + 1) j + s < n := by rw [← h5]; exact hpos_lt _ _ hj
          simp only [h7, h6, ite_true]; rw [← h5, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpart j hj hjk]
        · left; simp only [h4, ite_false, Nat.add_zero] at h5
          have h6 : u (posAtW a (b + 1) j) ≠ 1 := by rw [← h5, hub j hj hjk]; exact h4
          simp only [h6, ite_false]; rw [← h5, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpart j hj hjk]
      generalize (if u (posAtW a (b + 1) j) = 1 then 0 else mm (posAtW a (b + 1) j)) = v1 at c1 c3 ⊢
      generalize (if posAtW a (b + 1) j + s < n then (if u (posAtW a (b + 1) j + s) = 1 then mm (posAtW a (b + 1) j + s) else 0) else 0) = v2 at c2 c3 ⊢
      simp only [hbig] at c1 c2 c3 ⊢; rw [Nat.shiftRight_or_distrib]
      rcases c3 with h | h
      · rcases c2 with h2 | h2
        · rw [h2, h]; simp
        · rw [h, h2, Nat.or_self]
      · rcases c1 with h2 | h2
        · rw [h2, h]; simp
        · rw [h, h2, Nat.or_self]
    · intro i hi hno
      have z1 : (if u i = 1 then 0 else mm i) = 0 := by
        by_cases h1 : u i = 1
        · simp [h1]
        · simp only [h1, ite_false]; apply hzero i hi; intro j hj hjk h3
          have h4 : a j / s % 2 ≠ 1 := by rw [← hub j hj hjk, h3]; exact h1
          have h5 := hsucc j hj hjk; simp only [h4, ite_false, Nat.add_zero] at h5
          exact hno j hj hjk (by rw [← h5, h3])
      have z2 : (if i + s < n then (if u (i + s) = 1 then mm (i + s) else 0) else 0) = 0 := by
        by_cases h0 : i + s < n
        · simp only [h0, ite_true]
          by_cases h1 : u (i + s) = 1
          · simp only [h1, ite_true]; apply hzero _ h0; intro j hj hjk h3
            have h4 : a j / s % 2 = 1 := by rw [← hub j hj hjk, h3]; exact h1
            have h5 := hsucc j hj hjk; simp only [h4, ite_true] at h5
            exact hno j hj hjk (by omega)
          · simp [h1]
        · simp [h0]
      rw [z1, z2, Nat.or_self]

theorem roundsW_val_sparse {W k K : ℕ} {x a : ℕ → ℕ} {n : ℕ}
    (hkW : k ≤ W) (hn : n ≤ 2 ^ k) (ha : MovesWSparse a K n)
    (hx0 : ∀ j < n, j % K ≠ 0 → x j = 0)
    (hsum : ∀ i < n, (∑ j ∈ Finset.range n, if j % K = 0 ∧ j - a j = i then x j else 0) < 2 ^ W) :
    roundsW W (2 ^ W - 1) (packW W n (fun _ => 1)) k 0 (packW W n x) (packW W n a) =
      ∑ j ∈ Finset.range n, if j % K = 0 then x j * (2 ^ W) ^ (j - a j) else 0 := by
  have ha2 : ∀ j < n, j % K = 0 → a j < 2 ^ k := fun j hj hjk =>
    lt_of_le_of_lt (ha.le j hj hjk) (lt_of_lt_of_le hj hn)
  have hsum_b : ∀ b ≤ k, ∀ i < n, (∑ j ∈ Finset.range n, if j % K = 0 ∧ posAtW a b j = i then x j else 0) < 2 ^ W := by
    intro b _ i _
    by_cases hex : ∃ j0 < n, j0 % K = 0 ∧ posAtW a b j0 = i
    · obtain ⟨j0, hj0, hj0k, hpos0⟩ := hex
      have hsub : (∑ j ∈ Finset.range n, if j % K = 0 ∧ posAtW a b j = i then x j else 0) ≤
          ∑ j ∈ Finset.range n, if j % K = 0 ∧ j - a j = j0 - a j0 then x j else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        by_cases h1 : j % K = 0 ∧ posAtW a b j = i
        · have hj' := Finset.mem_range.mp hj
          have hcoll := ha.coll hj' hj0 h1.1 hj0k (h1.2.trans hpos0.symm)
          have heq_sub : j - a j = j0 - a j0 := by
            have l1 := ha.le j hj' h1.1; have l2 := ha.le j0 hj0 hj0k
            have d1 := Nat.div_add_mod (a j) (2 ^ b); have d2 := Nat.div_add_mod (a j0) (2 ^ b)
            have e1 := Nat.mod_le (a j) (2 ^ b); have e2 := Nat.mod_le (a j0) (2 ^ b)
            unfold posAtW at h1 hpos0; rw [hcoll] at d1; omega
          simp [h1.1, h1.2, heq_sub]
        · simp [h1]
      exact lt_of_le_of_lt hsub (hsum (j0 - a j0) ((Nat.sub_le _ _).trans_lt hj0))
    · push_neg at hex
      have hz : (∑ j ∈ Finset.range n, if j % K = 0 ∧ posAtW a b j = i then x j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          by_cases hjk : j % K = 0
          · simp [hjk, hex j (Finset.mem_range.mp hj) hjk]
          · simp [hjk]
      rw [hz]; positivity
  have hgo : ∀ rem b X M, rem + b = k → RoundInvWSparse W K x a n b X M →
      roundsW W (2 ^ W - 1) (packW W n (fun _ => 1)) rem b X M =
        packW W n (fun i => ∑ j ∈ Finset.range n, if j % K = 0 ∧ posAtW a k j = i then x j else 0) := by
    intro rem; induction rem with
    | zero =>
      intro b X M hb hinv
      unfold roundsW; simp only [Nat.zero_add] at hb; subst hb; exact hinv.1
    | succ rem ih =>
      intro b X M hb hinv
      unfold roundsW; simp only [forceNat_eq]
      have hst := roundW_step_sparse (by omega : b < W) ha (hsum_b b (by omega)) hinv
      have hsh : Nat.shiftLeft W b = W * 2 ^ b := by change W <<< b = _; rw [Nat.shiftLeft_eq]
      rw [hsh]
      exact ih (b + 1) _ _ (by omega) hst
  have hpos0 : ∀ j, posAtW a 0 j = j := fun j => by unfold posAtW; simp [pow_zero, Nat.mod_one]
  have hinit : RoundInvWSparse W K x a n 0 (packW W n x) (packW W n a) := by
    refine ⟨?_, a, rfl, fun i hi => ?_, fun j _ _ => by simp [hpos0], fun i hi hno => ?_⟩
    · unfold packW; refine Finset.sum_congr rfl fun i hi => congrArg (· * _) ?_
      dsimp only; have hi' := Finset.mem_range.mp hi
      by_cases hik : i % K = 0
      · symm; rw [Finset.sum_eq_single i]
        · simp [hik, hpos0]
        · intro j _ hji; simp [hpos0, hji]
        · intro hni; exact absurd hi hni
      · rw [hx0 i hi' hik]; symm; apply Finset.sum_eq_zero; intro j _
        by_cases hjk : j % K = 0
        · simp [hjk, hpos0, show j ≠ i from fun h => hik (h ▸ hjk)]
        · simp [hjk]
    · by_cases hik : i % K = 0
      · exact (ha2 i hi hik).trans_le (Nat.pow_le_pow_right (by decide) hkW)
      · rw [ha.zero i hi hik]; positivity
    · by_cases hik : i % K = 0
      · exact absurd (hpos0 i) (hno i hi hik)
      · exact ha.zero i hi hik
  rw [hgo k 0 _ _ (by omega) hinit]
  have hposk : ∀ j < n, j % K = 0 → posAtW a k j = j - a j := fun j hj hjk => by
    unfold posAtW; rw [Nat.mod_eq_of_lt (ha2 j hj hjk)]
  unfold packW
  calc ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if j % K = 0 ∧ posAtW a k j = i then x j else 0) * (2 ^ W) ^ i
      = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if j % K = 0 ∧ j - a j = i then x j * (2 ^ W) ^ i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases hjk : j % K = 0
        · rw [hposk j (Finset.mem_range.mp hj) hjk]; split_ifs <;> simp
        · simp [hjk]
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, (if j % K = 0 ∧ j - a j = i then x j * (2 ^ W) ^ i else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range n, if j % K = 0 then x j * (2 ^ W) ^ (j - a j) else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases hjk : j % K = 0
        · rw [if_pos hjk, Finset.sum_eq_single (j - a j)]
          · simp [hjk]
          · intro i _ hij; simp [hjk, Ne.symm hij]
          · intro hni; exact absurd (Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt (Finset.mem_range.mp hj))) hni
        · rw [if_neg hjk]; apply Finset.sum_eq_zero; intro i _; simp [hjk]

/-- Wide `Exp64Ctx32` for `phi ≥ 64` (expands 64 single-bit classes into stride `S = 64 * phi`). -/
noncomputable def mkExp64Ctx32Wide (phi : ℕ) : Exp64Ctx32 :=
  let S := Nat.mul 64 phi
  { phi, S,
    binSpread := mkSpreadList 64 S 9 9,
    sp12 := mkLaneSpread 1 9 S 64 6,
    sp24 := mkLaneSpread 2 9 S 64 6,
    sp48 := mkLaneSpread 4 9 S 64 6,
    sp816 := mkLaneSpread 8 9 S 64 6,
    sp1632 := mkLaneSpread 16 9 S 64 6 }

theorem expandOne64Tile32_wide_eq {phi : ℕ} {f : ℕ → ℕ → ℕ}
    (hphi64 : 64 ≤ phi) (hf : ∀ t < 512, ∀ j < 64, f t j < 2) :
    expandOne64Tile32 (mkExp64Ctx32Wide phi) (packW 64 512 (fun t => packW 1 64 (f t))) =
      packW (64 * phi) 512 (fun t => packW 32 64 (f t)) := by
  unfold expandOne64Tile32
  by_cases hz : packW 64 512 (fun t => packW 1 64 (f t)) = 0
  · rw [hz]; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
    symm; unfold packW; apply Finset.sum_eq_zero; intro t ht
    have ht' := Finset.mem_range.mp ht
    have hbin0 : packW 1 64 (f t) = 0 := by
      have hg := packW_get (w := 64) (L := 512) ht' (fun k hk => packW_lt (w := 1) (L := 64) (hf k hk))
      rw [hz] at hg; simpa using hg.symm
    have hinner0 : packW 32 64 (f t) = 0 := by
      unfold packW; apply Finset.sum_eq_zero; intro j hj
      have hgj := packW_get (w := 1) (L := 64) (Finset.mem_range.mp hj) (hf t ht')
      rw [hbin0] at hgj; have : f t j = 0 := by simpa using hgj.symm
      simp [this]
    change packW 32 64 (f t) * _ = 0; simp [hinner0]
  · have hbf : Nat.beq (packW 64 512 (fun t => packW 1 64 (f t))) 0 = false := by
      cases h : Nat.beq (packW 64 512 (fun t => packW 1 64 (f t))) 0 with
      | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
    simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq, mkExp64Ctx32Wide]
    have hlt64 : ∀ t < 512, packW 1 64 (f t) < 2 ^ 64 := fun t ht => packW_lt (w := 1) (L := 64) (hf t ht)
    have hsp0 := spreadList_eq (w := 64) (S := 64 * phi) (D := 9) (f := fun t => packW 1 64 (f t)) (by decide) (by omega) hlt64
    have hsp1 := spreadLanePre_eq (wLane := 1) (D := 9) (S := 64 * phi) (phi := 64) (d_phi := 6) (f := f) (by decide) (by decide) (by decide) (by omega) hf
    have hsp2 := spreadLanePre_eq (wLane := 2) (D := 9) (S := 64 * phi) (phi := 64) (d_phi := 6) (f := f) (by decide) (by decide) (by decide) (by omega) (fun t ht j hj => (hf t ht j hj).trans (by decide))
    have hsp4 := spreadLanePre_eq (wLane := 4) (D := 9) (S := 64 * phi) (phi := 64) (d_phi := 6) (f := f) (by decide) (by decide) (by decide) (by omega) (fun t ht j hj => (hf t ht j hj).trans (by decide))
    have hsp8 := spreadLanePre_eq (wLane := 8) (D := 9) (S := 64 * phi) (phi := 64) (d_phi := 6) (f := f) (by decide) (by decide) (by decide) (by omega) (fun t ht j hj => (hf t ht j hj).trans (by decide))
    have hsp16 := spreadLanePre_eq (wLane := 16) (D := 9) (S := 64 * phi) (phi := 64) (d_phi := 6) (f := f) (by decide) (by decide) (by decide) (by omega) (fun t ht j hj => (hf t ht j hj).trans (by decide))
    rw [show (2 ^ 9 : ℕ) = 512 by rfl] at hsp0 hsp1 hsp2 hsp4 hsp8 hsp16
    rw [show Nat.mul 64 phi = 64 * phi from rfl, hsp0, hsp1, hsp2, hsp4, hsp8, hsp16]

theorem expandOne64Range32_wide_eq {phi : ℕ} (hphi64 : 64 ≤ phi) :
    ∀ fuel n (f : ℕ → ℕ → ℕ),
      n ≤ 2 ^ fuel →
      (∀ t < 512 * n, ∀ j < 64, f t j < 2) →
      expandOne64Range32 (mkExp64Ctx32Wide phi) n fuel (packW 64 (512 * n) (fun t => packW 1 64 (f t))) =
        packW (64 * phi) (512 * n) (fun t => packW 32 64 (f t)) := by
  intro fuel; induction fuel with
  | zero =>
    intro n f hn hf
    match n with
    | 0 => simp [expandOne64Range32, packW]
    | 1 =>
      unfold expandOne64Range32
      have hlt : packW 64 (512 * 1) (fun t => packW 1 64 (f t)) < 2 ^ 32768 := by
        simpa using packW_lt (w := 64) (L := 512) (fun t ht => packW_lt (w := 1) (L := 64) (hf t (by omega)))
      have hand : Nat.land (packW 64 (512 * 1) (fun t => packW 1 64 (f t))) (allBitsRaw 32768) =
          packW 64 512 (fun t => packW 1 64 (f t)) := by
        rw [allBitsRaw_eq]; change (_ &&& allBits 32768) = _
        rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt, Nat.mul_one]
      rw [hand, Nat.mul_one]
      exact expandOne64Tile32_wide_eq hphi64 (fun t ht j hj => hf t (by omega) j hj)
    | n + 2 => simp at hn
  | succ fuel' ih =>
    intro n f hn hf
    match n with
    | 0 => simp [expandOne64Range32, packW]
    | 1 =>
      unfold expandOne64Range32
      have hlt : packW 64 (512 * 1) (fun t => packW 1 64 (f t)) < 2 ^ 32768 := by
        simpa using packW_lt (w := 64) (L := 512) (fun t ht => packW_lt (w := 1) (L := 64) (hf t (by omega)))
      have hand : Nat.land (packW 64 (512 * 1) (fun t => packW 1 64 (f t))) (allBitsRaw 32768) =
          packW 64 512 (fun t => packW 1 64 (f t)) := by
        rw [allBitsRaw_eq]; change (_ &&& allBits 32768) = _
        rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt, Nat.mul_one]
      rw [hand, Nat.mul_one]
      exact expandOne64Tile32_wide_eq hphi64 (fun t ht j hj => hf t (by omega) j hj)
    | n + 2 =>
      unfold expandOne64Range32
      by_cases hz : packW 64 (512 * (n + 2)) (fun t => packW 1 64 (f t)) = 0
      · rw [hz]; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
        symm; unfold packW; apply Finset.sum_eq_zero; intro t ht
        have ht' := Finset.mem_range.mp ht
        have hbin0 : packW 1 64 (f t) = 0 := by
          have hg := packW_get (w := 64) (L := 512 * (n + 2)) ht' (fun k hk => packW_lt (w := 1) (L := 64) (hf k hk))
          rw [hz] at hg; simpa using hg.symm
        have hinner0 : packW 32 64 (f t) = 0 := by
          unfold packW; apply Finset.sum_eq_zero; intro j hj
          have hgj := packW_get (w := 1) (L := 64) (Finset.mem_range.mp hj) (hf t ht')
          rw [hbin0] at hgj; have : f t j = 0 := by simpa using hgj.symm
          simp [this]
        change packW 32 64 (f t) * _ = 0; simp [hinner0]
      · have hbf : Nat.beq (packW 64 (512 * (n + 2)) (fun t => packW 1 64 (f t))) 0 = false := by
          cases h : Nat.beq (packW 64 (512 * (n + 2)) (fun t => packW 1 64 (f t))) 0 with
          | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
        simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq]
        set m := (n + 2) / 2; set r := (n + 2) - m
        have hpow : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := pow_succ' 2 fuel'
        have hm_le : m ≤ 2 ^ fuel' := by dsimp [m]; omega
        have hr_le : r ≤ 2 ^ fuel' := by dsimp [m, r]; omega
        have h512 : 512 * (n + 2) = 512 * m + 512 * r := by omega
        have hsp := packW_split (w := 64) (A := 512 * m) (B := 512 * r) (f := fun t => packW 1 64 (f t))
          (fun t ht => packW_lt (w := 1) (L := 64) (hf t (by omega)))
        rw [← h512] at hsp
        have hxL : ((packW 64 (512 * (n + 2)) fun t => packW 1 64 (f t)) &&& allBitsRaw (32768 * m)) =
            packW 64 (512 * m) (fun t => packW 1 64 (f t)) := by
          rw [allBitsRaw_eq, show 32768 * m = 64 * (512 * m) by ring, allBits_eq]; exact hsp.1
        have hxR : ((packW 64 (512 * (n + 2)) fun t => packW 1 64 (f t)) >>> (32768 * m)) =
            packW 64 (512 * r) (fun t => packW 1 64 (f (512 * m + t))) := by
          rw [show 32768 * m = 64 * (512 * m) by ring]; exact hsp.2
        change expandOne64Range32 (mkExp64Ctx32Wide phi) m fuel'
            ((packW 64 (512 * (n + 2)) fun t => packW 1 64 (f t)) &&& allBitsRaw (32768 * m)) +
          (expandOne64Range32 (mkExp64Ctx32Wide phi) r fuel'
            ((packW 64 (512 * (n + 2)) fun t => packW 1 64 (f t)) >>> (32768 * m)) <<< (64 * phi * (512 * m))) = _
        rw [hxL, hxR, ih m f hm_le (fun t ht j hj => hf t (by omega) j hj),
            ih r (fun t => f (512 * m + t)) hr_le (fun t ht j hj => hf (512 * m + t) (by omega) j hj)]
        rw [packW_append, ← h512]
        unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
        dsimp only; by_cases htm : t < 512 * m
        · simp [htm]
        · simp [htm, show 512 * m + (t - 512 * m) = t by omega]


/-! ### Part 5B: `GrpDesc` 16-bit Tag Table, `leafExactDirect`, and `sum_ico_to_packW_grp` -/

noncomputable def aBinCountRangeGrp (sMin sCap b0 : ℕ) (G : GrpDesc) (binFn : ℕ → ℕ) (t j : ℕ) : ℕ :=
  ((Finset.Ico sMin sCap).filter fun m =>
    cutoff < (val6 0 m).minFac ∧ binFn (val6 0 m) = b0 + t ∧ val6 0 m % G.q = grpRes G j).card

theorem aBinCountRangeGrp_add {sA sB sC b0 : ℕ} {G : GrpDesc} {binFn : ℕ → ℕ}
    (h1 : sA ≤ sB) (h2 : sB ≤ sC) (t j : ℕ) :
    aBinCountRangeGrp sA sC b0 G binFn t j =
      aBinCountRangeGrp sA sB b0 G binFn t j + aBinCountRangeGrp sB sC b0 G binFn t j := by
  unfold aBinCountRangeGrp
  have hu : Finset.Ico sA sC = Finset.Ico sA sB ∪ Finset.Ico sB sC := (Finset.Ico_union_Ico_eq_Ico h1 h2).symm
  have hd : Disjoint (Finset.Ico sA sB) (Finset.Ico sB sC) := Finset.Ico_disjoint_Ico_consecutive sA sB sC
  rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]

noncomputable def tagGrp1 (G : GrpDesc) (r : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ
    | 0, _ => 0
    | k + 1, j => if Nat.beq (grpRes G j) r then Nat.add (grpKIdx G j) 1 else go k (Nat.add j 1)
  go G.phi 0

noncomputable def mkGrpTab16 (G : GrpDesc) : ℕ :=
  let rec go : ℕ → ℕ → ℕ
    | 0, acc => acc
    | r + 1, acc => go r (Nat.add acc (Nat.shiftLeft (tagGrp1 G r) (Nat.mul 16 r)))
  go G.q 0

noncomputable def tagLo64 (tab r : ℕ) : ℕ :=
  let j1 := Nat.land (Nat.shiftRight tab (Nat.mul 16 r)) 65535
  if Nat.beq j1 0 then 0 else if Nat.ble j1 64 then Nat.shiftLeft 1 (Nat.sub j1 1) else 0

noncomputable def tagHi64 (tab r : ℕ) : ℕ :=
  let j1 := Nat.land (Nat.shiftRight tab (Nat.mul 16 r)) 65535
  if Nat.ble j1 64 then 0 else Nat.shiftLeft 1 (Nat.sub j1 65)

theorem tagGrp1_spec {G : GrpDesc} {dlog : List (ℕ × ℕ)} (hv : validDlog G dlog = true) :
    (∀ r, ¬ r.Coprime G.q → tagGrp1 G r = 0) ∧
    (∀ j < G.phi, tagGrp1 G (grpRes G j) = grpKIdx G j + 1) ∧
    (∀ r, tagGrp1 G r ≤ grpM G) := by
  obtain ⟨hG, _, _, _, hinj, hcop, _⟩ := validDlog_facts hv
  have hgo_zero : ∀ k j0 r, (∀ j, j0 ≤ j → j < j0 + k → grpRes G j ≠ r) →
      tagGrp1.go G r k j0 = 0 := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro j0 r hne; unfold tagGrp1.go
      have hb : Nat.beq (grpRes G j0) r = false := by
        cases h : Nat.beq (grpRes G j0) r with
        | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) (hne j0 le_rfl (by omega))
      simp only [hb, Bool.false_eq_true, ite_false]
      exact ih (j0 + 1) r (fun j h1 h2 => hne j (by omega) (by omega))
  have hgo_hit : ∀ k j0 j, j0 ≤ j → j < j0 + k → j0 + k ≤ G.phi →
      tagGrp1.go G (grpRes G j) k j0 = grpKIdx G j + 1 := by
    intro k; induction k with
    | zero => intro j0 j h1 h2 _; omega
    | succ k ih =>
      intro j0 j h1 h2 hle; unfold tagGrp1.go
      by_cases heq : j0 = j
      · subst heq; simp only [Nat.beq_eq.mpr rfl, ite_true]
      · have hb : Nat.beq (grpRes G j0) (grpRes G j) = false := by
          cases h : Nat.beq (grpRes G j0) (grpRes G j) with
          | false => rfl | true => exact absurd (hinj j0 (by omega) j (by omega) (Nat.eq_of_beq_eq_true h)) heq
        simp only [hb, Bool.false_eq_true, ite_false]
        exact ih (j0 + 1) j (by omega) (by omega) (by omega)
  have hgo_le : ∀ k j0 r, j0 + k ≤ G.phi → tagGrp1.go G r k j0 ≤ grpM G := by
    intro k; induction k with
    | zero => intro _ _ _; simp [tagGrp1.go]
    | succ k ih =>
      intro j0 r hle; unfold tagGrp1.go
      split_ifs
      · change grpKIdx G j0 + 1 ≤ grpM G; have := grpKIdx_lt hG (show j0 < G.phi by omega); omega
      · exact ih (j0 + 1) r (by omega)
  refine ⟨fun r hnc => ?_, fun j hj => ?_, fun r => hgo_le G.phi 0 r (by omega)⟩
  · unfold tagGrp1; exact hgo_zero G.phi 0 r (fun j _ hj he => hnc (by rw [← he]; exact hcop j (by omega)))
  · unfold tagGrp1; exact hgo_hit G.phi 0 j (Nat.zero_le _) (by omega) (by omega)

theorem mkGrpTab16_get {G : GrpDesc} {dlog : List (ℕ × ℕ)}
    (hv : validDlog G dlog = true) (hM : grpM G < 65536) {r : ℕ} (hr : r < G.q) :
    Nat.land (Nat.shiftRight (mkGrpTab16 G) (Nat.mul 16 r)) 65535 = tagGrp1 G r := by
  have hle := (tagGrp1_spec hv).2.2
  have hgo : ∀ m acc, m ≤ G.q → mkGrpTab16.go G m acc = acc + packW 16 m (tagGrp1 G) := by
    intro m; induction m with
    | zero => intro acc _; simp [mkGrpTab16.go, packW]
    | succ m ih =>
      intro acc hm; unfold mkGrpTab16.go; rw [ih _ (by omega)]
      change acc + (tagGrp1 G m <<< (16 * m)) + packW 16 m (tagGrp1 G) = acc + packW 16 (m + 1) (tagGrp1 G)
      unfold packW; rw [Nat.shiftLeft_eq, pow_mul, Finset.sum_range_succ]; ring
  have htab : mkGrpTab16 G = packW 16 G.q (tagGrp1 G) := by
    unfold mkGrpTab16; rw [hgo G.q 0 le_rfl, Nat.zero_add]
  rw [htab]; change (packW 16 G.q (tagGrp1 G) >>> (16 * r) &&& (2 ^ 16 - 1)) = _
  exact packW_get (w := 16) (L := G.q) hr (fun k _ => lt_of_le_of_lt (hle k) (by omega))

theorem tagLo64_grp_spec {G : GrpDesc} {dlog : List (ℕ × ℕ)}
    (hv : validDlog G dlog = true) (hM : grpM G < 65536) :
    (∀ r < G.q, ¬ r.Coprime G.q → tagLo64 (mkGrpTab16 G) r = 0) ∧
    (∀ j < G.phi, tagLo64 (mkGrpTab16 G) (grpRes G j) = if grpKIdx G j < 64 then 2 ^ grpKIdx G j else 0) ∧
    (∀ r < G.q, tagLo64 (mkGrpTab16 G) r < 2 ^ 64) := by
  have hsp := tagGrp1_spec hv
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hv
  have hq2 := hG.1
  have hnc : ∀ r < G.q, ¬ r.Coprime G.q → tagLo64 (mkGrpTab16 G) r = 0 := fun r hr hnc => by
    unfold tagLo64; rw [mkGrpTab16_get hv hM hr, hsp.1 r hnc]; rfl
  have hp : ∀ j < G.phi, tagLo64 (mkGrpTab16 G) (grpRes G j) = if grpKIdx G j < 64 then 2 ^ grpKIdx G j else 0 := fun j hj => by
    have hltq : grpRes G j < G.q := by unfold grpRes; exact Nat.mod_lt _ (by omega)
    unfold tagLo64; rw [mkGrpTab16_get hv hM hltq, hsp.2.1 j hj]
    have hne0 : Nat.beq (grpKIdx G j + 1) 0 = false := by
      cases h : Nat.beq (grpKIdx G j + 1) 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
    simp only [hne0, Bool.false_eq_true, ite_false]
    by_cases h64 : grpKIdx G j < 64
    · have hble : Nat.ble (grpKIdx G j + 1) 64 = true := Nat.ble_eq.mpr (by omega)
      simp only [hble, h64, ite_true, Nat.add_sub_cancel]
      change 1 <<< grpKIdx G j = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    · have hble : Nat.ble (grpKIdx G j + 1) 64 = false := by
        cases h : Nat.ble (grpKIdx G j + 1) 64 with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) (by omega)
      simp [hble, h64]
  refine ⟨hnc, hp, fun r hr => ?_⟩
  by_cases hcp : r.Coprime G.q
  · obtain ⟨j, hj, rfl⟩ := validDlog_surj hv hr hcp
    rw [hp j hj]; split_ifs with h64
    · exact Nat.pow_lt_pow_right (by decide) h64
    · positivity
  · rw [hnc r hr hcp]; positivity

theorem tagHi64_grp_spec {G : GrpDesc} {dlog : List (ℕ × ℕ)}
    (hv : validDlog G dlog = true) (hM : grpM G < 65536) (hk128 : ∀ j < G.phi, grpKIdx G j < 128) :
    (∀ r < G.q, ¬ r.Coprime G.q → tagHi64 (mkGrpTab16 G) r = 0) ∧
    (∀ j < G.phi, tagHi64 (mkGrpTab16 G) (grpRes G j) = if 64 ≤ grpKIdx G j then 2 ^ (grpKIdx G j - 64) else 0) ∧
    (∀ r < G.q, tagHi64 (mkGrpTab16 G) r < 2 ^ 64) := by
  have hsp := tagGrp1_spec hv
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hv
  have hq2 := hG.1
  have hnc : ∀ r < G.q, ¬ r.Coprime G.q → tagHi64 (mkGrpTab16 G) r = 0 := fun r hr hnc => by
    unfold tagHi64; rw [mkGrpTab16_get hv hM hr, hsp.1 r hnc]; rfl
  have hp : ∀ j < G.phi, tagHi64 (mkGrpTab16 G) (grpRes G j) = if 64 ≤ grpKIdx G j then 2 ^ (grpKIdx G j - 64) else 0 := fun j hj => by
    have hltq : grpRes G j < G.q := by unfold grpRes; exact Nat.mod_lt _ (by omega)
    unfold tagHi64; rw [mkGrpTab16_get hv hM hltq, hsp.2.1 j hj]
    by_cases h64 : 64 ≤ grpKIdx G j
    · have hble : Nat.ble (grpKIdx G j + 1) 64 = false := by
        cases h : Nat.ble (grpKIdx G j + 1) 64 with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) (by omega)
      simp only [hble, Bool.false_eq_true, ite_false, h64, ite_true]
      change 1 <<< (grpKIdx G j + 1 - 65) = _; rw [Nat.shiftLeft_eq, Nat.one_mul, show grpKIdx G j + 1 - 65 = grpKIdx G j - 64 by omega]
    · have hble : Nat.ble (grpKIdx G j + 1) 64 = true := Nat.ble_eq.mpr (by omega)
      simp [hble, h64]
  refine ⟨hnc, hp, fun r hr => ?_⟩
  by_cases hcp : r.Coprime G.q
  · obtain ⟨j, hj, rfl⟩ := validDlog_surj hv hr hcp
    rw [hp j hj]; split_ifs with h64
    · have := hk128 j hj; exact Nat.pow_lt_pow_right (by decide) (by omega)
    · positivity
  · rw [hnc r hr hcp]; positivity

noncomputable def leafExactDirectGo (W sh off q mTab dlogTab sBase off0 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, i, bits, acc =>
    if Nat.beq bits 0 then acc
    else
      let acc' :=
        if Nat.beq (Nat.land bits 1) 1 then
          let s := Nat.add sBase i; let u := val6 0 s; let r := Nat.mod u q
          let j1 := Nat.land (Nat.shiftRight dlogTab (Nat.mul 16 r)) 65535
          if Nat.beq j1 0 then acc
          else
            let b := Nat.shiftRight (fastLogWith mTab u).1 sh
            let d := Nat.sub (Nat.sub b off) off0
            Nat.add acc (Nat.shiftLeft 1 (Nat.add (Nat.mul W d) (Nat.mul 32 (Nat.sub j1 1))))
        else acc
      forceNat acc' fun acc'' =>
        leafExactDirectGo W sh off q mTab dlogTab sBase off0 n (Nat.add i 1) (Nat.shiftRight bits 1) acc''

noncomputable def leafExactDirect (W sh off q mTab dlogTab w bits : ℕ) : ℕ :=
  if Nat.beq bits 0 then 0
  else
    let sBase := Nat.mul 64 w; let u0 := val6 0 sBase
    let b0 := Nat.shiftRight (fastLogWith mTab u0).1 sh; let off0 := Nat.sub (Nat.sub b0 off) 1
    forceNat (leafExactDirectGo W sh off q mTab dlogTab sBase off0 64 0 bits 0) fun poly =>
      Nat.add (Nat.shiftLeft poly 32) off0

private theorem leafExactDirectGo_grp_eq {W sh off : ℕ} {G : GrpDesc} {dlog : List (ℕ × ℕ)}
    (hv : validDlog G dlog = true) (hM : grpM G < 65536) (sBase off0 : ℕ) :
    ∀ n i bits acc,
      leafExactDirectGo W sh off G.q mantissaPacked (mkGrpTab16 G) sBase off0 n i bits acc =
        acc + ∑ k ∈ Finset.range n,
          if bits.testBit k = true then
            let u := val6 0 (sBase + (i + k))
            if (u % G.q).Coprime G.q then
              (2 ^ 32) ^ (tagGrp1 G (u % G.q) - 1) * (2 ^ W) ^ (((fastLog u).1 >>> sh - off) - off0)
            else 0
          else 0 := by
  have hq2 := (validDlog_facts hv).1.1
  intro n; induction n with
  | zero => intro i bits acc; simp [leafExactDirectGo]
  | succ n ih =>
    intro i bits acc; unfold leafExactDirectGo
    by_cases hb0 : bits = 0
    · subst hb0; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
      symm; rw [Nat.add_eq_left]; apply Finset.sum_eq_zero; intro k _; simp [Nat.zero_testBit]
    · have hbf : Nat.beq bits 0 = false := by
        cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
      simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq]
      change leafExactDirectGo W sh off G.q mantissaPacked (mkGrpTab16 G) sBase off0 n (i + 1) (bits >>> 1) _ = _
      rw [ih (i + 1) (bits >>> 1) _, Finset.sum_range_succ']
      have htb0 : Nat.beq (Nat.land bits 1) 1 = bits.testBit 0 := by
        change ((bits &&& 1) == 1) = bits.testBit 0
        rw [Nat.and_one_is_mod, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one bits with h | h <;> simp [h]
      have hterm : (if Nat.beq (Nat.land bits 1) 1 = true then
            let s := Nat.add sBase i; let u := val6 0 s
            let j1 := Nat.land (Nat.shiftRight (mkGrpTab16 G) (Nat.mul 16 (Nat.mod u G.q))) 65535
            if Nat.beq j1 0 = true then acc
            else Nat.add acc (Nat.shiftLeft 1 (Nat.add (Nat.mul W (Nat.sub (Nat.sub (Nat.shiftRight (fastLogWith mantissaPacked u).1 sh) off) off0)) (Nat.mul 32 (Nat.sub j1 1))))
          else acc) =
          acc + (if bits.testBit 0 = true then
            let u := val6 0 (sBase + (i + 0))
            if (u % G.q).Coprime G.q then (2 ^ 32) ^ (tagGrp1 G (u % G.q) - 1) * (2 ^ W) ^ (((fastLog u).1 >>> sh - off) - off0) else 0
          else 0) := by
        rw [htb0]; by_cases ht : bits.testBit 0 = true
        · simp only [ht, ite_true, Nat.add_zero]
          set u := val6 0 (sBase + i)
          have hget : Nat.land (Nat.shiftRight (mkGrpTab16 G) (Nat.mul 16 (Nat.mod u G.q))) 65535 = tagGrp1 G (u % G.q) :=
            mkGrpTab16_get hv hM (Nat.mod_lt u (by omega))
          have hsp := tagGrp1_spec hv
          change (if Nat.beq (Nat.land (Nat.shiftRight (mkGrpTab16 G) (Nat.mul 16 (Nat.mod u G.q))) 65535) 0 = true then acc else _) = _
          rw [hget]
          by_cases hcp : (u % G.q).Coprime G.q
          · obtain ⟨j0, hj0, heq⟩ := validDlog_surj hv (Nat.mod_lt u (by omega)) hcp
            have hj1 : tagGrp1 G (u % G.q) = grpKIdx G j0 + 1 := by rw [← heq]; exact hsp.2.1 j0 hj0
            have hne : Nat.beq (tagGrp1 G (u % G.q)) 0 = false := by
              rw [hj1]; cases h : Nat.beq (grpKIdx G j0 + 1) 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
            simp only [hne, Bool.false_eq_true, ite_false, fastLogWith_eq]
            conv_rhs => dsimp only; rw [if_pos hcp]
            change acc + (1 <<< (W * (((fastLog u).1 >>> sh - off) - off0) + 32 * (Nat.land (Nat.shiftRight (mkGrpTab16 G) (Nat.mul 16 (Nat.mod u G.q))) 65535 - 1))) = _
            rw [hget, Nat.shiftLeft_eq, Nat.one_mul, pow_add, pow_mul, pow_mul, Nat.mul_comm]
          · rw [hsp.1 (u % G.q) hcp]; conv_rhs => dsimp only; rw [if_neg hcp]
            simp
        · simp [ht]
      rw [hterm, Nat.add_assoc]; congr 1; rw [Nat.add_comm]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.testBit_shiftRight, show 1 + k = k + 1 by omega, show i + 1 + k = i + (k + 1) by omega]

theorem leafExactDirect_grp_sound {W sh off w bits : ℕ} {G : GrpDesc} {dlog : List (ℕ × ℕ)}
    (hsh30 : 30 ≤ sh) (hw : w < 256)
    (hv : validDlog G dlog = true) (hM : grpM G < 65536)
    (hge : ∀ k < 64, bits.testBit k = true → off ≤ (fastLog (val6 0 (64 * w + k))).1 >>> sh) :
    spanValW W (leafExactDirect W sh off G.q mantissaPacked (mkGrpTab16 G) w bits) =
      ∑ k ∈ Finset.range 64,
        if bits.testBit k = true then
          let u := val6 0 (64 * w + k)
          if (u % G.q).Coprime G.q then
            (2 ^ 32) ^ (tagGrp1 G (u % G.q) - 1) * (2 ^ W) ^ ((fastLog u).1 >>> sh - off)
          else 0
        else 0 := by
  unfold leafExactDirect
  by_cases hb0 : bits = 0
  · subst hb0; simp only [show Nat.beq 0 0 = true from rfl, ite_true, spanValW_zero]
    symm; apply Finset.sum_eq_zero; intro k _; simp [Nat.zero_testBit]
  · have hbf : Nat.beq bits 0 = false := by
      cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
    simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq, fastLogWith_eq]
    set sBase := 64 * w; set b0 := (fastLog (val6 0 sBase)).1 >>> sh; set off0 := (b0 - off) - 1
    have hgo := leafExactDirectGo_grp_eq (W := W) (sh := sh) (off := off) hv hM sBase off0 64 0 bits 0
    have hoff0_lt : off0 < 4294967296 := by
      dsimp [off0, b0]; rw [Nat.shiftRight_eq_div_pow]
      have hfl := (fastLog_bounds (by unfold val6; omega : 1 ≤ val6 0 sBase)).1
      have h2_54 : (fastLog (val6 0 sBase)).1 < 2 ^ 54 := by
        have hlog : Real.log ((val6 0 sBase : ℕ) : ℝ) ≤ 26 := by
          have : ((val6 0 sBase : ℕ) : ℝ) ≤ Real.exp 26 := by
            have h1 : (val6 0 sBase : ℕ) ≤ 65536 := by unfold val6 sBase; omega
            have h2 : (65536 : ℝ) ≤ (2 : ℝ) ^ 26 := by norm_num
            have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h4 : (2 : ℝ) ^ 26 ≤ Real.exp 26 := by
              rw [show Real.exp 26 = (Real.exp 1) ^ 26 by rw [← Real.exp_nat_mul]; norm_num]
              exact pow_le_pow_left₀ (by norm_num) h3 26
            exact le_trans (by exact_mod_cast h1) (le_trans h2 h4)
          exact (Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < val6 0 sBase by unfold val6; omega))).mpr this
        have hls : (logScale : ℝ) = (2 ^ 48 : ℝ) := by unfold logScale; norm_num
        have hR : ((fastLog (val6 0 sBase)).1 : ℝ) < (2 ^ 54 : ℝ) := by rw [hls] at hfl; nlinarith
        exact_mod_cast hR
      have : (fastLog (val6 0 sBase)).1 / 2 ^ sh < 2 ^ 24 := by
        apply Nat.div_lt_of_lt_mul
        calc (fastLog (val6 0 sBase)).1 < 2 ^ 54 := h2_54
          _ ≤ 2 ^ sh * 2 ^ 24 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    change spanValW W ((leafExactDirectGo W sh off G.q mantissaPacked (mkGrpTab16 G) sBase off0 64 0 bits 0 <<< 32) + off0) = _
    rw [hgo, Nat.zero_add, spanValW_mk W _ off0 hoff0_lt, Nat.shiftLeft_eq, pow_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    by_cases htk : bits.testBit k = true
    · simp only [htk, ite_true, Nat.zero_add]
      by_cases hcp : (val6 0 (64 * w + k) % G.q).Coprime G.q
      · rw [if_pos hcp, if_pos hcp, Nat.mul_assoc, ← pow_add]; congr 2
        have hle : off0 ≤ (fastLog (val6 0 (sBase + k))).1 >>> sh - off := by
          have hfl0 := (fastLog_gap (by unfold val6; omega : 1 ≤ val6 0 sBase) (by unfold val6 upper sBase; omega)).1
          have hflk := (fastLog_gap (by unfold val6; omega : 1 ≤ val6 0 (sBase + k)) (by unfold val6 upper sBase; omega)).2
          have hmono : Real.log ((val6 0 sBase : ℕ) : ℝ) ≤ Real.log ((val6 0 (sBase + k) : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (show 0 < val6 0 sBase by unfold val6; omega))
              (by exact_mod_cast (show val6 0 sBase ≤ val6 0 (sBase + k) by unfold val6; omega))
          have hls : (logScale : ℝ) = (2 ^ 48 : ℝ) := by unfold logScale; norm_num
          have h2sh : (4195000 : ℝ) ≤ ((2 ^ sh : ℕ) : ℝ) := by
            have : 4195000 ≤ 2 ^ sh := le_trans (by decide : 4195000 ≤ 2 ^ 30) (Nat.pow_le_pow_right (by decide) hsh30)
            exact_mod_cast this
          have hcmpR : ((fastLog (val6 0 sBase)).1 : ℝ) ≤ ((fastLog (val6 0 (sBase + k))).1 : ℝ) + ((2 ^ sh : ℕ) : ℝ) := by
            rw [hls] at hfl0 hflk; nlinarith
          have hcmpN : (fastLog (val6 0 sBase)).1 ≤ (fastLog (val6 0 (sBase + k))).1 + 2 ^ sh := by exact_mod_cast hcmpR
          have hb_le : b0 ≤ (fastLog (val6 0 (sBase + k))).1 >>> sh + 1 := by
            dsimp [b0]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have h1 := Nat.div_le_div_right (c := 2 ^ sh) hcmpN
            rwa [Nat.add_div_right _ (by positivity)] at h1
          have hge_k := hge k hk' htk; dsimp [off0]; omega
        rw [Nat.sub_add_cancel hle]
      · rw [if_neg hcp, if_neg hcp, Nat.zero_mul]
    · simp [htk]


end TA31D
