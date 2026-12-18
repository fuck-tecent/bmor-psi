import Mathlib

namespace LebesgueNagellOddPrime

open Zsqrtd

theorem trivial_sol {p : ℕ} (hodd : Odd p) {x y : ℤ}
    (h : (x = 1 ∨ x = -1) ∧ y = -1) : x ^ 2 - 2 = y ^ p := by
  rcases h with ⟨rfl | rfl, rfl⟩ <;> simp [hodd.neg_one_pow]

private lemma odd_sq_mod_eight {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  have h : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  have hev : Even (k * (k + 1)) := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  obtain ⟨t, ht⟩ := hev
  rw [h, ht]
  omega

private lemma odd_pow_mod_eight {y : ℤ} {p : ℕ} (hy : Odd y) (hodd : Odd p) :
    y ^ p % 8 = y % 8 := by
  obtain ⟨k, rfl⟩ := hodd
  have hsq : ∀ m : ℕ, (y ^ 2) ^ m % 8 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Int.mul_emod, ih, odd_sq_mod_eight hy]
      decide
  rw [pow_add, pow_mul, pow_one, Int.mul_emod, hsq k]
  simp

theorem nontrivial_props {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y : ℤ}
    (heq : x ^ 2 - 2 = y ^ p) (hy : y ≠ -1) :
    7 ≤ y ∧ y % 8 = 7 ∧ Odd y ∧ Odd x := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k, hk⟩ := hodd
    omega
  have hy_ge_two : 2 ≤ y := by
    by_contra hlt
    have hle : y ≤ 1 := by omega
    by_cases hy0 : y = 0
    · rw [hy0, zero_pow hp.ne_zero] at heq
      have hx2 : x ^ 2 = 2 := by omega
      have h1 : x ≤ 1 → x ≥ -1 → x ^ 2 ≤ 1 := by intros; nlinarith
      have h2 : 2 ≤ x → 4 ≤ x ^ 2 := by intros; nlinarith
      have h3 : x ≤ -2 → 4 ≤ x ^ 2 := by intros; nlinarith
      omega
    · by_cases hy1 : y = 1
      · rw [hy1, one_pow] at heq
        have hx2 : x ^ 2 = 3 := by omega
        have h1 : x ≤ 1 → x ≥ -1 → x ^ 2 ≤ 1 := by intros; nlinarith
        have h2 : 2 ≤ x → 4 ≤ x ^ 2 := by intros; nlinarith
        have h3 : x ≤ -2 → 4 ≤ x ^ 2 := by intros; nlinarith
        omega
      · have hyle : y ≤ -2 := by omega
        have hneg : y ^ p ≤ -4 := by
          obtain ⟨k, rfl⟩ := hodd
          have hk1 : 1 ≤ k := by omega
          have hsq : 4 ≤ y ^ 2 := by nlinarith
          have hpow : 4 ≤ (y ^ 2) ^ k := by
            calc (4 : ℤ) = 4 ^ 1 := by norm_num
              _ ≤ (y ^ 2) ^ 1 := by simp [hsq]
              _ ≤ (y ^ 2) ^ k := pow_le_pow_right₀ (by omega) hk1
          rw [pow_add, pow_mul, pow_one]
          nlinarith
        have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
        linarith
  have hodd_x : Odd x := by
    rcases Int.even_or_odd x with ⟨k, rfl⟩ | hx
    · exfalso
      have hev_yp : Even (y ^ p) := ⟨2 * k ^ 2 - 1, by linarith⟩
      have hev_y : Even y := by
        rcases Int.even_or_odd y with hy' | hy'
        · exact hy'
        · exfalso
          exact Int.not_even_iff_odd.mpr (hy'.pow) hev_yp
      obtain ⟨m, rfl⟩ := hev_y
      have h4 : (4 : ℤ) ∣ (m + m) ^ p := by
        have h2 : (m + m) ^ p = 2 ^ p * m ^ p := by rw [← two_mul, mul_pow]
        rw [h2]
        have hd : (4 : ℤ) ∣ 2 ^ p := by
          obtain ⟨t, ht⟩ : ∃ t, p = t + 2 := ⟨p - 2, by omega⟩
          rw [ht, pow_add]
          exact ⟨2 ^ t, by ring⟩
        exact dvd_mul_of_dvd_left hd _
      obtain ⟨q, hq⟩ := h4
      have hmod' : 4 * k ^ 2 - 2 = 4 * q := by linarith
      omega
    · exact hx
  have hodd_y : Odd y := by
    rcases Int.even_or_odd y with ⟨m, rfl⟩ | hy'
    · exfalso
      have h1 : Odd (x ^ 2 - 2) := by
        obtain ⟨k, rfl⟩ := hodd_x
        exact ⟨2 * k ^ 2 + 2 * k - 1, by ring⟩
      have h2 : Even ((m + m) ^ p) := by
        rw [← two_mul, mul_pow]
        have : 2 ∣ (2 : ℤ) ^ p := dvd_pow_self 2 hp.ne_zero
        obtain ⟨t, ht⟩ := this
        rw [ht]
        exact ⟨t * m ^ p, by ring⟩
      rw [heq] at h1
      exact Int.not_even_iff_odd.mpr h1 h2
    · exact hy'
  have hmod8 : y % 8 = 7 := by
    have h1 := odd_sq_mod_eight hodd_x
    have h2 := odd_pow_mod_eight hodd_y hodd
    have h3 : (x ^ 2 - 2) % 8 = y ^ p % 8 := by rw [heq]
    omega
  refine ⟨by omega, hmod8, hodd_y, hodd_x⟩

/-! ### Arithmetic of Z[sqrt(2)] -/

private lemma z2_nonsquare : ∀ n : ℤ, (2 : ℤ) ≠ n * n := by
  intro n h
  have h1 : n ≤ 1 → n ≥ -1 → n * n ≤ 1 := by intros; nlinarith
  have h2 : 2 ≤ n → 4 ≤ n * n := by intros; nlinarith
  have h3 : n ≤ -2 → 4 ≤ n * n := by intros; nlinarith
  omega

lemma z2_norm_eq_zero {z : ℤ√2} : z.norm = 0 ↔ z = 0 :=
  Zsqrtd.norm_eq_zero z2_nonsquare z

private lemma nearest_int (u d : ℤ) (hd : d ≠ 0) :
    ∃ q : ℤ, 2 * |u - d * q| ≤ |d| := by
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  let a := |d|
  let q0 := u / a
  let r0 := u % a
  have hr0_nn : 0 ≤ r0 := Int.emod_nonneg u (abs_ne_zero.mpr hd)
  have hr0_lt : r0 < a := Int.emod_lt_of_pos u hd_pos
  have hdiv : r0 + a * q0 = u := Int.emod_add_mul_ediv u a
  by_cases hhalf : 2 * r0 ≤ a
  · by_cases hds : 0 ≤ d
    · refine ⟨q0, ?_⟩
      have ha : a = d := abs_of_nonneg hds
      have heq : u - d * q0 = r0 := by rw [← ha]; linarith
      rw [heq, abs_of_nonneg hr0_nn]
      exact hhalf
    · refine ⟨-q0, ?_⟩
      have ha : a = -d := abs_of_neg (lt_of_not_ge hds)
      have heq : u - d * (-q0) = r0 := by
        have : d * (-q0) = a * q0 := by rw [ha]; ring
        linarith
      rw [heq, abs_of_nonneg hr0_nn]
      exact hhalf
  · by_cases hds : 0 ≤ d
    · refine ⟨q0 + 1, ?_⟩
      have ha : a = d := abs_of_nonneg hds
      have heq : u - d * (q0 + 1) = r0 - a := by rw [← ha]; linarith
      rw [heq, abs_of_neg (by omega)]
      omega
    · refine ⟨-(q0 + 1), ?_⟩
      have ha : a = -d := abs_of_neg (lt_of_not_ge hds)
      have heq : u - d * (-(q0 + 1)) = r0 - a := by
        have : d * (-(q0 + 1)) = a * q0 + a := by rw [ha]; ring
        linarith
      rw [heq, abs_of_neg (by omega)]
      omega

private lemma z2_euclidean_step (α β : ℤ√2) (hβ : β ≠ 0) :
    ∃ q r : ℤ√2, α = β * q + r ∧ r.norm.natAbs < β.norm.natAbs := by
  have hd : β.norm ≠ 0 := fun h => hβ (z2_norm_eq_zero.mp h)
  let p := α * star β
  obtain ⟨q1, hq1⟩ := nearest_int p.re β.norm hd
  obtain ⟨q2, hq2⟩ := nearest_int p.im β.norm hd
  let q : ℤ√2 := ⟨q1, q2⟩
  let r : ℤ√2 := α - β * q
  refine ⟨q, r, by ring, ?_⟩
  have hmul : r * star β = ⟨p.re - β.norm * q1, p.im - β.norm * q2⟩ := by
    have hbn : β * star β = (β.norm : ℤ√2) := (Zsqrtd.norm_eq_mul_conj β).symm
    have hcalc : r * star β = p - (β.norm : ℤ√2) * q := by
      dsimp only [r, p]
      rw [sub_mul, mul_right_comm, hbn]
    rw [hcalc]
    ext <;> simp [q]
  have hnorm_eq : r.norm * β.norm = (p.re - β.norm * q1) ^ 2 - 2 * (p.im - β.norm * q2) ^ 2 := by
    have h1 := congrArg Zsqrtd.norm hmul
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at h1
    rw [h1, Zsqrtd.norm_def]
    ring
  have habs_lt : |r.norm * β.norm| < β.norm ^ 2 := by
    rw [hnorm_eq]
    have ha1 : 4 * (p.re - β.norm * q1) ^ 2 ≤ β.norm ^ 2 := by
      have hsq : (2 * |p.re - β.norm * q1|) ^ 2 ≤ |β.norm| ^ 2 := by
        nlinarith [abs_nonneg (p.re - β.norm * q1), abs_nonneg β.norm]
      rw [mul_pow, sq_abs, sq_abs] at hsq
      linarith
    have ha2 : 4 * (p.im - β.norm * q2) ^ 2 ≤ β.norm ^ 2 := by
      have hsq : (2 * |p.im - β.norm * q2|) ^ 2 ≤ |β.norm| ^ 2 := by
        nlinarith [abs_nonneg (p.im - β.norm * q2), abs_nonneg β.norm]
      rw [mul_pow, sq_abs, sq_abs] at hsq
      linarith
    have hpos : 0 < β.norm ^ 2 := sq_pos_of_ne_zero hd
    rw [abs_lt]
    constructor <;> nlinarith
  have hmul_abs : (r.norm.natAbs : ℤ) * (β.norm.natAbs : ℤ) <
      (β.norm.natAbs : ℤ) * (β.norm.natAbs : ℤ) := by
    have h1 : (r.norm.natAbs : ℤ) * (β.norm.natAbs : ℤ) = |r.norm * β.norm| := by
      rw [abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    have h2 : (β.norm.natAbs : ℤ) * (β.norm.natAbs : ℤ) = β.norm ^ 2 := by
      rw [← Int.abs_eq_natAbs, ← sq, sq_abs]
    rw [h1, h2]
    exact habs_lt
  have hpos_b : (0 : ℤ) < (β.norm.natAbs : ℤ) := by
    exact_mod_cast Int.natAbs_pos.mpr hd
  exact_mod_cast lt_of_mul_lt_mul_right hmul_abs hpos_b.le

private lemma z2_isDomain : IsDomain (ℤ√2) := by
  have : NoZeroDivisors (ℤ√2) := ⟨fun {a b} hab => by
    have h : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp h with ha | hb
    · exact Or.inl (z2_norm_eq_zero.mp ha)
    · exact Or.inr (z2_norm_eq_zero.mp hb)⟩
  exact NoZeroDivisors.to_isDomain _

private noncomputable def z2_ed : EuclideanDomain (ℤ√2) := by
  let _ := z2_isDomain
  classical
  let q_fn (α β : ℤ√2) : ℤ√2 :=
    if h : β = 0 then 0 else (z2_euclidean_step α β h).choose
  let r_fn (α β : ℤ√2) : ℤ√2 :=
    if h : β = 0 then α else (z2_euclidean_step α β h).choose_spec.choose
  exact
    { toCommRing := inferInstance
      exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      quotient := q_fn
      quotient_zero := fun a => by simp [q_fn]
      remainder := r_fn
      quotient_mul_add_remainder_eq := fun a b => by
        by_cases hb : b = 0
        · simp [q_fn, r_fn, hb]
        · simp only [q_fn, r_fn, hb, ↓reduceDIte]
          exact ((z2_euclidean_step a b hb).choose_spec.choose_spec.1).symm
      r := fun a b => a.norm.natAbs < b.norm.natAbs
      r_wellFounded := InvImage.wf (fun x : ℤ√2 => x.norm.natAbs) wellFounded_lt
      remainder_lt := fun a b hb => by
        simp only [r_fn, hb, ↓reduceDIte]
        exact (z2_euclidean_step a b hb).choose_spec.choose_spec.2
      mul_left_not_lt := fun a b hb => by
        change ¬ (a * b).norm.natAbs < a.norm.natAbs
        rw [Zsqrtd.norm_mul, Int.natAbs_mul]
        have hb1 : 1 ≤ b.norm.natAbs :=
          Nat.succ_le_of_lt (Int.natAbs_pos.mpr (fun h => hb (z2_norm_eq_zero.mp h)))
        exact not_lt.mpr (Nat.le_mul_of_pos_right _ hb1) }

/-- Real embedding Z[sqrt(2)] -> R sending sqrt(2) to Real.sqrt 2. -/
noncomputable def z2Real : ℤ√2 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 2, Real.mul_self_sqrt (by norm_num)⟩

lemma z2Real_apply (z : ℤ√2) : z2Real z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 := by
  simp [z2Real, Zsqrtd.lift]

lemma z2Real_star_mul (z : ℤ√2) : z2Real z * z2Real (star z) = (z.norm : ℝ) := by
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj]
  simp [z2Real]

def fundUnit : ℤ√2 := ⟨1, 1⟩

lemma fundUnit_norm : fundUnit.norm = -1 := by decide

lemma fundUnit_inv : fundUnit * ⟨-1, 1⟩ = 1 := by decide

noncomputable def fundUnitUnit : (ℤ√2)ˣ :=
  ⟨fundUnit, ⟨-1, 1⟩, fundUnit_inv, by decide⟩

lemma fundUnit_isUnit : IsUnit fundUnit := ⟨fundUnitUnit, rfl⟩

lemma z2Real_fundUnit : z2Real fundUnit = 1 + Real.sqrt 2 := by
  simp [z2Real_apply, fundUnit]

lemma z2Real_fundUnit_gt_one : 1 < z2Real fundUnit := by
  rw [z2Real_fundUnit]
  have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma no_unit_in_open_interval {u : ℤ√2} (hu : IsUnit u)
    (h1 : 1 ≤ z2Real u) (h2 : z2Real u < z2Real fundUnit) : u = 1 := by
  have hn : u.norm = 1 ∨ u.norm = -1 := by
    have hna : u.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
    omega
  have hprod := z2Real_star_mul u
  have habs_star : |z2Real (star u)| ≤ 1 := by
    have hpos : 0 < z2Real u := by linarith
    have habs_p : |z2Real u * z2Real (star u)| = 1 := by
      rw [hprod]
      rcases hn with h | h <;> rw [h] <;> norm_num
    rw [abs_mul, abs_of_pos hpos] at habs_p
    nlinarith [abs_nonneg (z2Real (star u))]
  have hsum : z2Real u + z2Real (star u) = 2 * (u.re : ℝ) := by
    simp [z2Real_apply]
    ring
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hre_lo : (0 : ℝ) ≤ 2 * (u.re : ℝ) := by
    linarith [neg_abs_le (z2Real (star u))]
  have hre_hi : 2 * (u.re : ℝ) < 7 / 2 := by
    rw [z2Real_fundUnit] at h2
    linarith [le_abs_self (z2Real (star u))]
  have hu_re : u.re = 0 ∨ u.re = 1 := by
    have h0 : (0 : ℤ) ≤ u.re := by exact_mod_cast (show (0 : ℝ) ≤ u.re by linarith)
    have h1' : u.re < 2 := by exact_mod_cast (show (u.re : ℝ) < 2 by linarith)
    omega
  rcases hu_re with hr0 | hr1
  · exfalso
    rw [Zsqrtd.norm_def, hr0] at hn
    simp only [zero_mul, zero_sub] at hn
    have h2dvd : 2 ∣ (2 * u.im * u.im) := ⟨u.im * u.im, by ring⟩
    obtain ⟨m, hm⟩ := h2dvd
    rw [hm] at hn
    omega
  · have hu_im : u.im = 0 ∨ u.im = 1 ∨ u.im = -1 := by
      rw [Zsqrtd.norm_def, hr1] at hn
      simp only [one_mul] at hn
      rcases hn with h | h
      · have h0 : u.im * u.im = 0 := by linarith
        exact Or.inl (mul_self_eq_zero.mp h0)
      · have h1sq : u.im * u.im = 1 := by linarith
        have h2' : 2 ≤ u.im → 4 ≤ u.im * u.im := by intros; nlinarith
        have h3' : u.im ≤ -2 → 4 ≤ u.im * u.im := by intros; nlinarith
        omega
    rcases hu_im with hi0 | hi1 | him1
    · ext <;> simp [hr1, hi0]
    · exfalso
      have heq : u = fundUnit := by ext <;> simp [hr1, hi1, fundUnit]
      rw [heq] at h2
      exact lt_irrefl _ h2
    · exfalso
      have hv : z2Real u = 1 - Real.sqrt 2 := by simp [z2Real_apply, hr1, him1]; ring
      have hs2_gt : 1 < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith

lemma z2_unit_eq_pm_pow {u : ℤ√2} (hu : IsUnit u) :
    ∃ (s : ℤ) (k : ℤ), (s = 1 ∨ s = -1) ∧ u = (s : ℤ√2) * ((fundUnitUnit ^ k : (ℤ√2)ˣ) : ℤ√2) := by
  have hv_ne : z2Real u ≠ 0 := by
    intro h0
    have hp := z2Real_star_mul u
    rw [h0, zero_mul] at hp
    have hna : u.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
    have : (u.norm : ℝ) ≠ 0 := by exact_mod_cast (show u.norm ≠ 0 by omega)
    exact this hp.symm
  let s : ℤ := if 0 < z2Real u then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  let u' : ℤ√2 := (s : ℤ√2) * u
  have hu'_unit : IsUnit u' := by
    have hs_u : IsUnit (s : ℤ√2) := by rcases hs with h | h <;> rw [h] <;> simp
    exact hs_u.mul hu
  have hu'_pos : 0 < z2Real u' := by
    dsimp only [u', s]
    split_ifs with h
    · simpa using h
    · have hlt : z2Real u < 0 := lt_of_le_of_ne (le_of_not_gt h) hv_ne
      simp only [Int.cast_neg, Int.cast_one, map_neg, neg_one_mul]
      linarith
  have hη : 1 < z2Real fundUnit := z2Real_fundUnit_gt_one
  have hη_pos : 0 < z2Real fundUnit := by linarith
  have hlog_η : 0 < Real.log (z2Real fundUnit) := Real.log_pos hη
  let k : ℤ := ⌊Real.log (z2Real u') / Real.log (z2Real fundUnit)⌋
  have hk_le : (k : ℝ) ≤ Real.log (z2Real u') / Real.log (z2Real fundUnit) := Int.floor_le _
  have hk_lt : Real.log (z2Real u') / Real.log (z2Real fundUnit) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  let w : ℤ√2 := u' * ((fundUnitUnit ^ (-k) : (ℤ√2)ˣ) : ℤ√2)
  have hw_unit : IsUnit w := hu'_unit.mul (Units.isUnit _)
  have hzpow : z2Real ((fundUnitUnit ^ (-k) : (ℤ√2)ˣ) : ℤ√2) = (z2Real fundUnit) ^ (-k) := by
    have h1 : ∀ m : ℤ, z2Real ((fundUnitUnit ^ m : (ℤ√2)ˣ) : ℤ√2) = (z2Real fundUnit) ^ m := by
      intro m
      cases m with
      | ofNat n =>
        change z2Real ((fundUnitUnit ^ (n : ℤ) : (ℤ√2)ˣ) : ℤ√2) = (z2Real fundUnit) ^ (n : ℤ)
        rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, zpow_natCast]
        rfl
      | negSucc n =>
        have hmul : ((fundUnitUnit ^ Int.negSucc n : (ℤ√2)ˣ) : ℤ√2) *
            ((fundUnitUnit ^ (n + 1 : ℕ) : (ℤ√2)ˣ) : ℤ√2) = 1 := by
          norm_cast
          rw [← zpow_natCast, ← zpow_add]
          have : Int.negSucc n + (n + 1 : ℕ) = 0 := by omega
          rw [this, zpow_zero, Units.val_one]
        have hr := congrArg z2Real hmul
        rw [map_mul, map_one] at hr
        have hr2 : z2Real ((fundUnitUnit ^ (n + 1 : ℕ) : (ℤ√2)ˣ) : ℤ√2) =
            (z2Real fundUnit) ^ (n + 1 : ℕ) := by
          rw [Units.val_pow_eq_pow_val, map_pow]; rfl
        rw [hr2] at hr
        rw [zpow_negSucc]
        exact eq_inv_of_mul_eq_one_left hr
    exact h1 (-k)
  have hw_val : z2Real w = z2Real u' * (z2Real fundUnit) ^ (-k) := by
    rw [map_mul, hzpow]
  have hw_ge : 1 ≤ z2Real w := by
    rw [hw_val, zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos hη_pos k)]
    rw [← Real.exp_log hu'_pos, ← Real.rpow_intCast, Real.rpow_def_of_pos hη_pos]
    apply Real.exp_le_exp.mpr
    have := (le_div_iff₀ hlog_η).mp hk_le
    linarith
  have hw_lt : z2Real w < z2Real fundUnit := by
    rw [hw_val, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ (zpow_pos hη_pos k)]
    rw [← Real.exp_log hu'_pos, ← Real.rpow_intCast, mul_comm,
        ← Real.rpow_add_one hη_pos.ne', Real.rpow_def_of_pos hη_pos]
    apply Real.exp_lt_exp.mpr
    have := (div_lt_iff₀ hlog_η).mp hk_lt
    linarith
  have hw_one : w = 1 := no_unit_in_open_interval hw_unit hw_ge hw_lt
  refine ⟨s, k, hs, ?_⟩
  have hu'_eq : u' = ((fundUnitUnit ^ k : (ℤ√2)ˣ) : ℤ√2) := by
    have hmul : w * ((fundUnitUnit ^ k : (ℤ√2)ˣ) : ℤ√2) = u' := by
      dsimp only [w]
      rw [mul_assoc]
      have : ((fundUnitUnit ^ (-k) : (ℤ√2)ˣ) : ℤ√2) * ((fundUnitUnit ^ k : (ℤ√2)ˣ) : ℤ√2) = 1 := by
        norm_cast
        rw [← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      rw [this, mul_one]
    rw [hw_one, one_mul] at hmul
    exact hmul.symm
  have hs2 : (s : ℤ√2) * (s : ℤ√2) = 1 := by rcases hs with h | h <;> rw [h] <;> simp
  calc u = (s : ℤ√2) * u' := by dsimp only [u']; rw [← mul_assoc, hs2, one_mul]
    _ = (s : ℤ√2) * ((fundUnitUnit ^ k : (ℤ√2)ˣ) : ℤ√2) := by rw [hu'_eq]

private lemma z2_gcd_isUnit {x y : ℤ} {p : ℕ} (heq : x ^ 2 - 2 = y ^ p) (hodd_y : Odd y) :
    let _ := z2_ed
    IsUnit (EuclideanDomain.gcd (⟨x, 1⟩ : ℤ√2) ⟨x, -1⟩) := by
  let _ := z2_ed
  have hg := EuclideanDomain.gcd_dvd_left (⟨x, 1⟩ : ℤ√2) ⟨x, -1⟩
  have hg2 := EuclideanDomain.gcd_dvd_right (⟨x, 1⟩ : ℤ√2) ⟨x, -1⟩
  let g := EuclideanDomain.gcd (⟨x, 1⟩ : ℤ√2) ⟨x, -1⟩
  have hdiff : g ∣ (⟨0, 2⟩ : ℤ√2) := by
    have hsub := dvd_sub hg hg2
    have he : (⟨x, 1⟩ : ℤ√2) - ⟨x, -1⟩ = ⟨0, 2⟩ := by ext <;> simp
    rwa [he] at hsub
  have hprod : g ∣ ((y ^ p : ℤ) : ℤ√2) := by
    have hmul : (⟨x, 1⟩ : ℤ√2) * ⟨x, -1⟩ = ((y ^ p : ℤ) : ℤ√2) := by
      ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast]; linarith
      · simp only [Zsqrtd.im_mul, Zsqrtd.im_intCast]; ring
    rw [← hmul]
    exact dvd_mul_of_dvd_left hg _
  have hd1 : g.norm ∣ (-8 : ℤ) := by
    obtain ⟨c, hc⟩ := hdiff
    have hn := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_mul] at hn
    have h8 : (⟨0, 2⟩ : ℤ√2).norm = -8 := by decide
    rw [h8] at hn
    exact ⟨c.norm, hn⟩
  have hd2 : g.norm ∣ (y ^ p) * (y ^ p) := by
    obtain ⟨c, hc⟩ := hprod
    have hn := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast] at hn
    exact ⟨c.norm, hn⟩
  have hg_odd : Odd g.norm := by
    have hodd_yp : Odd ((y ^ p) * (y ^ p)) := (hodd_y.pow).mul (hodd_y.pow)
    obtain ⟨c, hc⟩ := hd2
    rcases Int.even_or_odd g.norm with ⟨t, ht⟩ | ho
    · exfalso
      have hev : Even ((y ^ p) * (y ^ p)) := ⟨t * c, by rw [ht] at hc; linarith⟩
      exact Int.not_even_iff_odd.mpr hodd_yp hev
    · exact ho
  have hgn : g.norm.natAbs = 1 := by
    have h1 : g.norm.natAbs ∣ 8 := by
      have := Int.natAbs_dvd_natAbs.mpr hd1
      simpa using this
    have h2 : Odd g.norm.natAbs := Int.odd_iff.mp hg_odd |> fun h => by
      rw [Nat.odd_iff]
      omega
    have hle : g.norm.natAbs ≤ 8 := Nat.le_of_dvd (by decide) h1
    interval_cases n : g.norm.natAbs
    · simp at h1
    · rfl
    · exfalso; norm_num at h2
    · simp at h1
    · exfalso; norm_num at h2
    · simp at h1
    · simp at h1
    · simp at h1
    · exfalso; norm_num at h2
  exact Zsqrtd.norm_eq_one_iff.mp hgn

private lemma im_pow_dvd {a b : ℤ} {p : ℕ} : b ∣ ((⟨a, b⟩ : ℤ√2) ^ p).im := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left b _) (dvd_mul_of_dvd_left ih a)

private lemma im_pow_lower {a b : ℤ} {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    (ha : 3 ≤ |a|) (hb : b = 1 ∨ b = -1) :
    1 < |((⟨a, b⟩ : ℤ√2) ^ p).im| := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hreal : 2 * Real.sqrt 2 * (((⟨a, b⟩ : ℤ√2) ^ p).im : ℝ) =
      z2Real (⟨a, b⟩ ^ p) - z2Real (star (⟨a, b⟩ ^ p)) := by
    rw [z2Real_apply, z2Real_apply, Zsqrtd.re_star, Zsqrtd.im_star]
    push_cast
    ring
  rw [map_pow, star_pow, map_pow, z2Real_apply, z2Real_apply] at hreal
  simp only [Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg] at hreal
  have hA : (3 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hgap : ∀ u : ℝ, (3 : ℝ) ≤ u →
      2 * Real.sqrt 2 < (u + Real.sqrt 2) ^ p - (u - Real.sqrt 2) ^ p := by
    intro u hu
    have huv_gt : 4 < u + Real.sqrt 2 := by linarith
    have hdiff_nn : 0 ≤ u - Real.sqrt 2 := by linarith
    have h1 : (u + Real.sqrt 2) ^ p - (u - Real.sqrt 2) ^ p =
        (2 * Real.sqrt 2) * ∑ i ∈ Finset.range p, (u + Real.sqrt 2) ^ i * (u - Real.sqrt 2) ^ (p - 1 - i) := by
      have h := geom_sum₂_mul (u + Real.sqrt 2) (u - Real.sqrt 2) p
      have hsub : u + Real.sqrt 2 - (u - Real.sqrt 2) = 2 * Real.sqrt 2 := by ring
      rw [hsub, mul_comm] at h
      exact h.symm
    rw [h1]
    have hterm : (u + Real.sqrt 2) ^ (p - 1) ≤
        ∑ i ∈ Finset.range p, (u + Real.sqrt 2) ^ i * (u - Real.sqrt 2) ^ (p - 1 - i) := by
      have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
      have hnn : ∀ i ∈ Finset.range p, 0 ≤ (u + Real.sqrt 2) ^ i * (u - Real.sqrt 2) ^ (p - 1 - i) := fun i _ =>
        mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hdiff_nn _)
      calc (u + Real.sqrt 2) ^ (p - 1) =
            (u + Real.sqrt 2) ^ (p - 1) * (u - Real.sqrt 2) ^ (p - 1 - (p - 1)) := by simp
        _ ≤ _ := Finset.single_le_sum hnn hmem
    have hp2 : 2 ≤ p - 1 := by omega
    have hbig : (16 : ℝ) ≤ (u + Real.sqrt 2) ^ (p - 1) := by
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ (u + Real.sqrt 2) ^ 2 := by nlinarith
        _ ≤ (u + Real.sqrt 2) ^ (p - 1) := pow_le_pow_right₀ (by linarith) hp2
    nlinarith
  have habs_diff : 2 * Real.sqrt 2 <
      |((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ p - ((a : ℝ) + -((b : ℝ)) * Real.sqrt 2) ^ p| := by
    rcases le_or_gt 0 (a : ℝ) with ha0 | ha0
    · have hu : 3 ≤ (a : ℝ) := by rwa [abs_of_nonneg ha0] at hA
      rcases hb with rfl | rfl
      · have heq' : ((a : ℝ) + (1 : ℤ) * Real.sqrt 2) ^ p - ((a : ℝ) + -(1 : ℤ) * Real.sqrt 2) ^ p =
            ((a : ℝ) + Real.sqrt 2) ^ p - ((a : ℝ) - Real.sqrt 2) ^ p := by
          push_cast; ring
        rw [heq']
        exact lt_of_lt_of_le (hgap (a : ℝ) hu) (le_abs_self _)
      · have heq' : ((a : ℝ) + (-1 : ℤ) * Real.sqrt 2) ^ p - ((a : ℝ) + -(-1 : ℤ) * Real.sqrt 2) ^ p =
            -(((a : ℝ) + Real.sqrt 2) ^ p - ((a : ℝ) - Real.sqrt 2) ^ p) := by
          push_cast; ring
        rw [heq', abs_neg]
        exact lt_of_lt_of_le (hgap (a : ℝ) hu) (le_abs_self _)
    · have hu : 3 ≤ -(a : ℝ) := by rwa [abs_of_neg ha0] at hA
      have hpow_neg : ∀ z : ℝ, (-z) ^ p = -(z ^ p) := fun z => hodd.neg_pow z
      rcases hb with rfl | rfl
      · have he1 : (a : ℝ) + (1 : ℤ) * Real.sqrt 2 = -(-(a : ℝ) - Real.sqrt 2) := by push_cast; ring
        have he2 : (a : ℝ) + -(1 : ℤ) * Real.sqrt 2 = -(-(a : ℝ) + Real.sqrt 2) := by push_cast; ring
        rw [he1, he2, hpow_neg, hpow_neg]
        have he3 : -(-(a : ℝ) - Real.sqrt 2) ^ p - -(-(a : ℝ) + Real.sqrt 2) ^ p =
            (-(a : ℝ) + Real.sqrt 2) ^ p - (-(a : ℝ) - Real.sqrt 2) ^ p := by ring
        rw [he3]
        exact lt_of_lt_of_le (hgap (-(a : ℝ)) hu) (le_abs_self _)
      · have he1 : (a : ℝ) + (-1 : ℤ) * Real.sqrt 2 = -(-(a : ℝ) + Real.sqrt 2) := by push_cast; ring
        have he2 : (a : ℝ) + -(-1 : ℤ) * Real.sqrt 2 = -(-(a : ℝ) - Real.sqrt 2) := by push_cast; ring
        rw [he1, he2, hpow_neg, hpow_neg]
        have he3 : -(-(a : ℝ) + Real.sqrt 2) ^ p - -(-(a : ℝ) - Real.sqrt 2) ^ p =
            -((-(a : ℝ) + Real.sqrt 2) ^ p - (-(a : ℝ) - Real.sqrt 2) ^ p) := by ring
        rw [he3, abs_neg]
        exact lt_of_lt_of_le (hgap (-(a : ℝ)) hu) (le_abs_self _)
  have hreal' : 2 * Real.sqrt 2 * |(((⟨a, b⟩ : ℤ√2) ^ p).im : ℝ)| =
      |((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ p - ((a : ℝ) + -((b : ℝ)) * Real.sqrt 2) ^ p| := by
    have he := congrArg abs hreal
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2)] at he
    exact he
  have h1lt : (1 : ℝ) < |(((⟨a, b⟩ : ℤ√2) ^ p).im : ℝ)| := by nlinarith
  exact_mod_cast h1lt

theorem zsqrt2_factorization {p : ℕ} (hp : p.Prime) (hodd : Odd p) {x y : ℤ}
    (heq : x ^ 2 - 2 = y ^ p) (hy : 7 ≤ y) (hodd_y : Odd y) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 * r < p ∧ ∃ a b : ℤ,
      ((⟨x, 1⟩ : ℤ√2) = fundUnit ^ r * ⟨a, b⟩ ^ p ∨
       (⟨-x, 1⟩ : ℤ√2) = fundUnit ^ r * ⟨a, b⟩ ^ p) ∧
      a ^ 2 - 2 * b ^ 2 = (-1 : ℤ) ^ r * y := by
  let _ : EuclideanDomain (ℤ√2) := z2_ed
  let _ : GCDMonoid (ℤ√2) := EuclideanDomain.gcdMonoid (ℤ√2)
  have hcop : IsUnit (gcd (⟨x, 1⟩ : ℤ√2) ⟨x, -1⟩) := z2_gcd_isUnit heq hodd_y
  have hmul : (⟨x, 1⟩ : ℤ√2) * ⟨x, -1⟩ = (y : ℤ√2) ^ p := by
    rw [← Int.cast_pow]
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast]; linarith
    · simp only [Zsqrtd.im_mul, Zsqrtd.im_intCast]; ring
  obtain ⟨π, hassoc⟩ := exists_associated_pow_of_mul_eq_pow hcop hmul
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨s, k, hs, hu_eq⟩ := z2_unit_eq_pm_pow (Units.isUnit u)
  let hp_int : ℤ := (p : ℤ)
  have hp_pos : (0 : ℤ) < hp_int := Int.natCast_pos.mpr hp.pos
  have hp_odd : ∃ m : ℤ, hp_int = 2 * m + 1 := by
    obtain ⟨m, rfl⟩ := hodd
    exact ⟨m, by dsimp only [hp_int]; omega⟩
  let q0 := k / hp_int
  let rem := k % hp_int
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg k hp_pos.ne'
  have hrem_lt : rem < hp_int := Int.emod_lt_of_pos k hp_pos
  have hk_eq : rem + hp_int * q0 = k := Int.emod_add_mul_ediv k hp_int
  let q : ℤ := if 2 * rem < hp_int then q0 else q0 + 1
  let t : ℤ := if 2 * rem < hp_int then rem else rem - hp_int
  have hkt : k = hp_int * q + t := by
    dsimp only [q, t]
    split_ifs <;> linarith
  have ht_bd : 2 * |t| < hp_int := by
    dsimp only [t]
    split_ifs with h
    · rw [abs_of_nonneg hrem_nn]; exact h
    · obtain ⟨m, hm⟩ := hp_odd
      rw [abs_of_neg (by omega)]; omega
  let π1 : ℤ√2 := (s : ℤ√2) * ((fundUnitUnit ^ q : (ℤ√2)ˣ) : ℤ√2) * π
  have hs_pow : (s : ℤ√2) ^ p = (s : ℤ√2) := by
    rcases hs with h | h <;> rw [h]
    · simp
    · simpa using hodd.neg_one_pow
  have hfact_t : (⟨x, 1⟩ : ℤ√2) = ((fundUnitUnit ^ t : (ℤ√2)ˣ) : ℤ√2) * π1 ^ p := by
    have hu_rewrite : (u : ℤ√2) * π ^ p = (⟨x, 1⟩ : ℤ√2) := by
      rw [mul_comm]; exact hu
    rw [← hu_rewrite, hu_eq, hkt]
    have hpow_z : ((fundUnitUnit ^ (hp_int * q + t) : (ℤ√2)ˣ) : ℤ√2) =
        ((fundUnitUnit ^ t : (ℤ√2)ˣ) : ℤ√2) * (((fundUnitUnit ^ q : (ℤ√2)ˣ) : ℤ√2) ^ p) := by
      norm_cast
      rw [zpow_add, mul_comm, mul_comm hp_int q, zpow_mul, zpow_natCast]
    rw [hpow_z]
    dsimp only [π1]
    rw [mul_pow, mul_pow, hs_pow]
    ring
  have hnorm_π1 : ∀ (x' : ℤ) (r : ℕ) (π' : ℤ√2),
      (⟨x', 1⟩ : ℤ√2) = fundUnit ^ r * π' ^ p → x' ^ 2 - 2 = y ^ p →
      π'.re ^ 2 - 2 * π'.im ^ 2 = (-1 : ℤ) ^ r * y := by
    intro x' r π' hEq hx'
    have hnorm_pow : ∀ (z : ℤ√2) (n : ℕ), (z ^ n).norm = z.norm ^ n := fun z n =>
      map_pow Zsqrtd.normMonoidHom z n
    have hn := congrArg Zsqrtd.norm hEq
    rw [Zsqrtd.norm_mul, hnorm_pow, hnorm_pow, fundUnit_norm] at hn
    have hL : (⟨x', 1⟩ : ℤ√2).norm = y ^ p := by
      rw [Zsqrtd.norm_def]; simp; linarith
    rw [hL] at hn
    have hpow_eq : ((-1 : ℤ) ^ r * y) ^ p = (π'.norm) ^ p := by
      rw [mul_pow]
      have hneg : ((-1 : ℤ) ^ r) ^ p = (-1 : ℤ) ^ r := by
        rw [← pow_mul, mul_comm, pow_mul, hodd.neg_one_pow]
      rw [hneg, hn]
      have hsq1 : ((-1 : ℤ) ^ r) * ((-1 : ℤ) ^ r) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℤ) ^ r * ((-1 : ℤ) ^ r * π'.norm ^ p)
          = ((-1 : ℤ) ^ r * (-1 : ℤ) ^ r) * π'.norm ^ p := by ring
        _ = π'.norm ^ p := by rw [hsq1, one_mul]
    have hinj := hodd.strictMono_pow (R := ℤ) |>.injective hpow_eq
    rw [Zsqrtd.norm_def] at hinj
    linarith [hinj]
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, zpow_zero, Units.val_one, one_mul] at hfact_t
    have hnorm0 := hnorm_π1 x 0 π1 (by simpa using hfact_t) heq
    simp only [pow_zero, one_mul] at hnorm0
    have him1 : (π1 ^ p).im = 1 := by
      have := congrArg Zsqrtd.im hfact_t
      simpa using this.symm
    have hbdvd : π1.im ∣ 1 := by
      rw [← him1]
      exact im_pow_dvd
    have hb_pm : π1.im = 1 ∨ π1.im = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hbdvd)
    have ha_sq : 9 ≤ π1.re ^ 2 := by
      rcases hb_pm with h | h <;> rw [h] at hnorm0 <;> omega
    have ha_abs : 3 ≤ |π1.re| := by
      have : 9 ≤ |π1.re| * |π1.re| := by rw [← sq, sq_abs]; exact ha_sq
      nlinarith [abs_nonneg π1.re]
    have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hodd; have := hp.two_le; omega
    have hlt := im_pow_lower hp3 hodd ha_abs hb_pm
    rw [him1] at hlt
    norm_num at hlt
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · let r : ℕ := (-t).toNat
    have hr_eq : (r : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    have hr_pos : 1 ≤ r := by omega
    have hr_bd : 2 * r < p := by
      have : 2 * (-t) < hp_int := by rw [abs_of_neg ht_neg] at ht_bd; exact ht_bd
      omega
    have hstar : star ((fundUnitUnit ^ t : (ℤ√2)ˣ) : ℤ√2) = ((-1 : ℤ) ^ r : ℤ√2) * fundUnit ^ r := by
      have ht_eq : t = -(r : ℤ) := by omega
      rw [ht_eq, zpow_neg, zpow_natCast]
      have hinv : ((fundUnitUnit ^ r)⁻¹ : (ℤ√2)ˣ) = (fundUnitUnit⁻¹) ^ r := inv_pow _ r
      rw [hinv, Units.val_pow_eq_pow_val, star_pow]
      have h1 : star ((fundUnitUnit⁻¹ : (ℤ√2)ˣ) : ℤ√2) = -fundUnit := by
        change star (⟨-1, 1⟩ : ℤ√2) = -⟨1, 1⟩
        decide
      rw [h1, neg_eq_neg_one_mul, mul_pow]
      simp
    let π2 : ℤ√2 := ((-1 : ℤ) ^ (r + 1) : ℤ√2) * star π1
    have hfact_neg : (⟨-x, 1⟩ : ℤ√2) = fundUnit ^ r * π2 ^ p := by
      have hs1 := congrArg (fun z => -(star z)) hfact_t
      have hL : -(star (⟨x, 1⟩ : ℤ√2)) = ⟨-x, 1⟩ := by ext <;> simp
      rw [hL, star_mul, star_pow, hstar] at hs1
      rw [hs1]
      dsimp only [π2]
      rw [mul_pow, ← Int.cast_pow, ← pow_mul, mul_comm (r + 1) p, pow_mul,
          Int.cast_neg, Int.cast_one, hodd.neg_one_pow]
      have h1 : ((-1 : ℤ√2) ^ (r + 1)) = -((-1 : ℤ) ^ r : ℤ√2) := by
        rw [pow_succ]; push_cast; ring
      rw [h1]
      push_cast
      ring
    refine ⟨r, hr_pos, hr_bd, π2.re, π2.im, Or.inr hfact_neg, ?_⟩
    exact hnorm_π1 (-x) r π2 hfact_neg (by simpa using heq)
  · let r : ℕ := t.toNat
    have hr_eq : (r : ℤ) = t := Int.toNat_of_nonneg (by omega)
    have hr_pos : 1 ≤ r := by omega
    have hr_bd : 2 * r < p := by
      have : 2 * t < hp_int := by rw [abs_of_pos ht_pos] at ht_bd; exact ht_bd
      omega
    have hfact_pos : (⟨x, 1⟩ : ℤ√2) = fundUnit ^ r * π1 ^ p := by
      rw [← hr_eq, zpow_natCast] at hfact_t
      simpa [fundUnitUnit] using hfact_t
    refine ⟨r, hr_pos, hr_bd, π1.re, π1.im, Or.inl hfact_pos, ?_⟩
    exact hnorm_π1 x r π1 hfact_pos heq

end LebesgueNagellOddPrime
