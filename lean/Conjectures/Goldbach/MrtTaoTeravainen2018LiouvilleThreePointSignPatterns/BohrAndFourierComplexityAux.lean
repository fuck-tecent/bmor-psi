import Mathlib

/-! # Auxiliary Lemmas for Bohr Sets and Fourier L1 Complexity on ZMod P -/

namespace MrtTt2018

noncomputable section

/-! ## Additive Characters and Periodic Torus Distance -/

/-- The additive character `t ↦ exp(2πit)` on `ℝ`. -/
def eR (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- The additive character `x ↦ exp(2πi x.val / P)` on `ZMod P`. -/
def eP (P : ℕ) (x : ZMod P) : ℂ := eR ((x.val : ℝ) / (P : ℝ))

/-- Periodic distance from `t : ℝ` to `ℤ`, lying in `[0, 1/2]`. -/
def torusDist (t : ℝ) : ℝ := |t - (round t : ℝ)|

lemma eR_zero : eR 0 = 1 := by simp [eR]

lemma eR_add (s t : ℝ) : eR (s + t) = eR s * eR t := by
  unfold eR; rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma eR_neg (t : ℝ) : eR (-t) = (eR t)⁻¹ := by
  unfold eR; rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma eR_int (k : ℤ) : eR (k : ℝ) = 1 := by
  unfold eR
  rw [show (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eR_add_int (t : ℝ) (k : ℤ) : eR (t + (k : ℝ)) = eR t := by
  rw [eR_add, eR_int, mul_one]

lemma eR_eq_one_iff (t : ℝ) : eR t = 1 ↔ ∃ k : ℤ, t = (k : ℝ) := by
  unfold eR; rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hEq : (t : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
    exact ⟨k, by exact_mod_cast hEq⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

lemma norm_eR (t : ℝ) : ‖eR t‖ = 1 := by
  unfold eR
  rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

lemma star_eR (t : ℝ) : starRingEnd ℂ (eR t) = eR (-t) := by
  unfold eR; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]

lemma torusDist_nonneg (t : ℝ) : 0 ≤ torusDist t := abs_nonneg _

lemma torusDist_le_half (t : ℝ) : torusDist t ≤ 1 / 2 := abs_sub_round t

lemma torusDist_le_abs_sub_int (t : ℝ) (k : ℤ) : torusDist t ≤ |t - (k : ℝ)| := by
  by_cases hk : k = round t
  · subst hk; exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(k : ℝ) - (round t : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
    have h2 : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
    have htri : |(k : ℝ) - (round t : ℝ)| ≤ |t - (k : ℝ)| + |t - (round t : ℝ)| := by
      have := abs_sub (t - (round t : ℝ)) (t - (k : ℝ))
      rw [show (t - (round t : ℝ)) - (t - (k : ℝ)) = (k : ℝ) - (round t : ℝ) by ring] at this; linarith
    unfold torusDist; linarith

lemma torusDist_zero : torusDist 0 = 0 :=
  le_antisymm (by simpa using torusDist_le_abs_sub_int 0 0) (torusDist_nonneg 0)

lemma torusDist_add_int (t : ℝ) (k : ℤ) : torusDist (t + (k : ℝ)) = torusDist t :=
  le_antisymm
    ((torusDist_le_abs_sub_int _ (round t + k)).trans_eq (by unfold torusDist; push_cast; ring_nf))
    ((torusDist_le_abs_sub_int _ (round (t + (k : ℝ)) - k)).trans_eq (by unfold torusDist; push_cast; ring_nf))

lemma torusDist_sub_int (t : ℝ) (k : ℤ) : torusDist (t - (k : ℝ)) = torusDist t := by
  rw [show t - (k : ℝ) = t + ((-k : ℤ) : ℝ) by push_cast; ring, torusDist_add_int]

lemma torusDist_neg (t : ℝ) : torusDist (-t) = torusDist t :=
  le_antisymm
    ((torusDist_le_abs_sub_int _ (-round t)).trans_eq (by unfold torusDist; rw [← abs_neg]; push_cast; ring_nf))
    ((torusDist_le_abs_sub_int _ (-round (-t))).trans_eq (by unfold torusDist; rw [← abs_neg]; push_cast; ring_nf))

lemma torusDist_add_le (s t : ℝ) : torusDist (s + t) ≤ torusDist s + torusDist t :=
  (torusDist_le_abs_sub_int _ (round s + round t)).trans <|
    (by push_cast; ring_nf : |(s + t) - ((round s + round t : ℤ) : ℝ)| =
      |(s - (round s : ℝ)) + (t - (round t : ℝ))|).trans_le (abs_add_le _ _)

lemma torusDist_of_nonneg_of_le_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    torusDist t = t := by
  apply le_antisymm
  · simpa [abs_of_nonneg h0] using torusDist_le_abs_sub_int t 0
  · unfold torusDist
    set k : ℤ := round t
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [hk]; simp [abs_of_nonneg h0]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk
      rw [abs_of_nonpos (by linarith)]; linarith

lemma torusDist_of_half_le_of_le_one {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 1) :
    torusDist t = 1 - t := by
  rw [← torusDist_sub_int t 1, show t - ((1 : ℤ) : ℝ) = -(1 - t) by push_cast; ring,
    torusDist_neg]
  exact torusDist_of_nonneg_of_le_half (by linarith) (by linarith)

lemma norm_eR_sub_one_eq (t : ℝ) : ‖eR t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hfac : eR t - 1 = eR (t / 2) * (eR (t / 2) - eR (-(t / 2))) := by
    rw [mul_sub, ← eR_add, ← eR_add, show t / 2 + t / 2 = t by ring,
      show t / 2 + -(t / 2) = 0 by ring, eR_zero]
  have hdiff : eR (t / 2) - eR (-(t / 2)) = 2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    unfold eR
    rw [show (2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ)) =
        ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (2 * Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ)) =
        ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp [Complex.ofReal_sin]; ring
  rw [hfac, hdiff, norm_mul, norm_eR, one_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, Complex.norm_ofNat, mul_one]

lemma four_mul_torusDist_le_norm_eR_sub_one (t : ℝ) : 4 * torusDist t ≤ ‖eR t - 1‖ := by
  set u : ℝ := t - (round t : ℝ)
  rw [show eR t = eR u by rw [show t = u + (round t : ℝ) by simp [u], eR_add_int],
    norm_eR_sub_one_eq]
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have hpi0 : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg u)
  have hpi1 : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu] at hu_le ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hu) (by nlinarith [Real.pi_pos]))
    · rw [abs_of_neg hu] at hu_le ⊢
      rw [mul_neg, Real.sin_neg]
      have hpos := Real.sin_nonneg_of_nonneg_of_le_pi
        (show 0 ≤ Real.pi * (-u) by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      exact abs_of_nonpos (by rw [show Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) by
        rw [mul_neg, Real.sin_neg, neg_neg]]; linarith)
  rw [hsin_eq]
  have hj := Real.mul_le_sin hpi0 hpi1
  rw [show 2 / Real.pi * (Real.pi * |u|) = 2 * |u| by field_simp [Real.pi_ne_zero]] at hj
  change 4 * |u| ≤ 2 * Real.sin (Real.pi * |u|); linarith

/-! ## ZMod Character Identities -/

lemma zmod_val_add_div_sub (P : ℕ) [NeZero P] (x y : ZMod P) :
    ∃ k : ℤ, ((x + y).val : ℝ) / (P : ℝ) = (x.val : ℝ) / (P : ℝ) + (y.val : ℝ) / (P : ℝ) + (k : ℝ) := by
  refine ⟨-((x.val + y.val) / P : ℕ), ?_⟩
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hmodR : ((x + y).val : ℝ) + (P : ℝ) * (((x.val + y.val) / P : ℕ) : ℝ) =
      (x.val : ℝ) + (y.val : ℝ) := by
    exact_mod_cast (by rw [ZMod.val_add, Nat.mod_add_div] :
      (x + y).val + P * ((x.val + y.val) / P) = x.val + y.val)
  field_simp [hP]; rw [Int.cast_neg, Int.cast_natCast]; linarith

lemma zmod_val_neg_div_sub (P : ℕ) [NeZero P] (x : ZMod P) :
    ∃ k : ℤ, ((-x).val : ℝ) / (P : ℝ) = -((x.val : ℝ) / (P : ℝ)) + (k : ℝ) := by
  obtain ⟨k, hk⟩ := zmod_val_add_div_sub P x (-x)
  refine ⟨-k, ?_⟩
  have h0 : ((x + -x).val : ℝ) / (P : ℝ) = 0 := by simp
  push_cast; linarith

lemma zmod_val_sub_div_sub (P : ℕ) [NeZero P] (x y : ZMod P) :
    ∃ k : ℤ, ((x - y).val : ℝ) / (P : ℝ) = (x.val : ℝ) / (P : ℝ) - (y.val : ℝ) / (P : ℝ) + (k : ℝ) := by
  obtain ⟨k1, hk1⟩ := zmod_val_add_div_sub P x (-y)
  obtain ⟨k2, hk2⟩ := zmod_val_neg_div_sub P y
  exact ⟨k1 + k2, by rw [sub_eq_add_neg, hk1, hk2]; push_cast; ring⟩

lemma eP_zero (P : ℕ) : eP P 0 = 1 := by simp [eP, eR_zero]

lemma eP_add (P : ℕ) [NeZero P] (x y : ZMod P) : eP P (x + y) = eP P x * eP P y := by
  obtain ⟨k, hk⟩ := zmod_val_add_div_sub P x y; unfold eP; rw [hk, eR_add_int, eR_add]

lemma eP_neg (P : ℕ) [NeZero P] (x : ZMod P) : eP P (-x) = (eP P x)⁻¹ := by
  obtain ⟨k, hk⟩ := zmod_val_neg_div_sub P x; unfold eP; rw [hk, eR_add_int, eR_neg]

lemma norm_eP (P : ℕ) (x : ZMod P) : ‖eP P x‖ = 1 := norm_eR _

lemma star_eP (P : ℕ) [NeZero P] (x : ZMod P) : starRingEnd ℂ (eP P x) = eP P (-x) := by
  obtain ⟨k, hk⟩ := zmod_val_neg_div_sub P x; unfold eP; rw [star_eR, hk, eR_add_int]

lemma eP_nat_mul (P : ℕ) [NeZero P] (n : ℕ) (x : ZMod P) :
    eP P ((n : ZMod P) * x) = (eP P x) ^ n := by
  induction n with
  | zero => simp [eP_zero]
  | succ k ih => push_cast; rw [add_mul, one_mul, eP_add, ih, pow_succ]

lemma eP_eq_one_iff (P : ℕ) [NeZero P] (x : ZMod P) : eP P x = 1 ↔ x = 0 := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := (eR_eq_one_iff _).mp hx
    have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
    have hlt : ((x.val : ℝ) / (P : ℝ)) < 1 := (div_lt_one hP).mpr (by exact_mod_cast ZMod.val_lt x)
    have hge : (0 : ℝ) ≤ (x.val : ℝ) / (P : ℝ) := by positivity
    have hk0 : k = 0 := by
      have h1 : (0 : ℤ) ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (k : ℝ))
      have h2 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      omega
    have hv : (x.val : ℝ) = 0 := by
      rw [hk0, Int.cast_zero, div_eq_zero_iff] at hk; exact hk.resolve_right hP.ne'
    exact (ZMod.val_eq_zero x).mp (by exact_mod_cast hv)
  · rintro rfl; exact eP_zero P

lemma torusDist_zmod_add_le (P : ℕ) [NeZero P] (x y : ZMod P) :
    torusDist (((x + y).val : ℝ) / (P : ℝ)) ≤
      torusDist ((x.val : ℝ) / (P : ℝ)) + torusDist ((y.val : ℝ) / (P : ℝ)) := by
  obtain ⟨k, hk⟩ := zmod_val_add_div_sub P x y; rw [hk, torusDist_add_int]; exact torusDist_add_le _ _

lemma torusDist_zmod_neg (P : ℕ) [NeZero P] (x : ZMod P) :
    torusDist (((-x).val : ℝ) / (P : ℝ)) = torusDist ((x.val : ℝ) / (P : ℝ)) := by
  obtain ⟨k, hk⟩ := zmod_val_neg_div_sub P x; rw [hk, torusDist_add_int, torusDist_neg]

/-! ## Bohr Sets, Size Lower Bound, and Nested Covering -/

/-- The Bohr set `B(S, ρ) ⊆ ZMod P` of points `x` where `‖ξ x / P‖_{ℝ/ℤ} ≤ ρ` for all `ξ ∈ S`. -/
def BohrSet {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (ρ : ℝ) : Finset (ZMod P) :=
  Finset.univ.filter fun x => ∀ ξ ∈ S, torusDist (((ξ * x).val : ℝ) / (P : ℝ)) ≤ ρ

lemma mem_bohrSet {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ} {x : ZMod P} :
    x ∈ BohrSet S ρ ↔ ∀ ξ ∈ S, torusDist (((ξ * x).val : ℝ) / (P : ℝ)) ≤ ρ := by simp [BohrSet]

lemma zero_mem_bohrSet {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : ZMod P) ∈ BohrSet S ρ :=
  mem_bohrSet.mpr fun _ _ => by simpa [torusDist_zero] using hρ

lemma bohrSet_card_pos {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < (BohrSet S ρ).card := Finset.card_pos.mpr ⟨0, zero_mem_bohrSet S hρ⟩

lemma neg_mem_bohrSet {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ} {x : ZMod P}
    (hx : x ∈ BohrSet S ρ) : -x ∈ BohrSet S ρ :=
  mem_bohrSet.mpr fun ξ hξ => by rw [mul_neg, torusDist_zmod_neg]; exact mem_bohrSet.mp hx ξ hξ

lemma bohrSet_mono {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    BohrSet S ρ₁ ⊆ BohrSet S ρ₂ :=
  fun _ hx => mem_bohrSet.mpr fun ξ hξ => (mem_bohrSet.mp hx ξ hξ).trans h

lemma add_mem_bohrSet {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ₁ ρ₂ : ℝ} {x y : ZMod P}
    (hx : x ∈ BohrSet S ρ₁) (hy : y ∈ BohrSet S ρ₂) : x + y ∈ BohrSet S (ρ₁ + ρ₂) :=
  mem_bohrSet.mpr fun ξ hξ => by
    rw [mul_add]
    exact (torusDist_zmod_add_le P _ _).trans (add_le_add (mem_bohrSet.mp hx ξ hξ) (mem_bohrSet.mp hy ξ hξ))

lemma sub_mem_bohrSet {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ₁ ρ₂ : ℝ} {x y : ZMod P}
    (hx : x ∈ BohrSet S ρ₁) (hy : y ∈ BohrSet S ρ₂) : x - y ∈ BohrSet S (ρ₁ + ρ₂) := by
  rw [sub_eq_add_neg]; exact add_mem_bohrSet hx (neg_mem_bohrSet hy)

lemma bohrSet_empty {P : ℕ} [NeZero P] (ρ : ℝ) : BohrSet (∅ : Finset (ZMod P)) ρ = Finset.univ := by
  ext x; simp [BohrSet]

lemma bohrSet_eq_univ_of_half_le {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ : ℝ}
    (hρ : 1 / 2 ≤ ρ) : BohrSet S ρ = Finset.univ := by
  ext x; simp only [mem_bohrSet, Finset.mem_univ, iff_true]; exact fun _ _ => (torusDist_le_half _).trans hρ

lemma card_le_mul_card_of_fiber_sub {P : ℕ} [NeZero P] {β : Type*} [Fintype β]
    (A B : Finset (ZMod P)) (Φ : ZMod P → β)
    (hsub : ∀ x ∈ A, ∀ y ∈ A, Φ x = Φ y → x - y ∈ B) :
    A.card ≤ Fintype.card β * B.card := by
  classical
  have hpart : A.card = ∑ b : β, (A.filter (fun x => Φ x = b)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := Φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  calc ∑ b : β, (A.filter (fun x => Φ x = b)).card ≤ ∑ _b : β, B.card := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hne : (A.filter (fun x => Φ x = b)).Nonempty
        · obtain ⟨y₀, hy₀⟩ := hne
          exact Finset.card_le_card_of_injOn (fun x => x - y₀)
            (fun x hx => hsub x (Finset.mem_filter.mp hx).1 y₀ (Finset.mem_filter.mp hy₀).1
              ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy₀).2.symm))
            (fun _ _ _ _ h => sub_left_inj.mp h)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    _ = Fintype.card β * B.card := by simp

private def unitBucket (m : ℕ) (hm : 0 < m) (u : ℝ) : Fin m :=
  if h : ⌊(m : ℝ) * u⌋₊ < m then ⟨⌊(m : ℝ) * u⌋₊, h⟩ else ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩

private lemma abs_sub_le_inv_of_unitBucket_eq {m : ℕ} (hm : 0 < m) {u₁ u₂ : ℝ}
    (hu₁0 : 0 ≤ u₁) (hu₁1 : u₁ ≤ 1) (hu₂0 : 0 ≤ u₂) (hu₂1 : u₂ ≤ 1)
    (heq : unitBucket m hm u₁ = unitBucket m hm u₂) : |u₁ - u₂| ≤ 1 / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hb : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ((unitBucket m hm u).val : ℝ) ≤ (m : ℝ) * u ∧
      (m : ℝ) * u ≤ ((unitBucket m hm u).val : ℝ) + 1 := by
    intro u hu0 hu1; unfold unitBucket; split_ifs with h
    · exact ⟨Nat.floor_le (mul_nonneg hmR.le hu0), (Nat.lt_floor_add_one _).le⟩
    · have hge : (m : ℝ) ≤ (m : ℝ) * u :=
        (Nat.cast_le.mpr (Nat.le_of_not_lt h)).trans (Nat.floor_le (mul_nonneg hmR.le hu0))
      have hle : (m : ℝ) * u ≤ (m : ℝ) := by nlinarith
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
      constructor <;> simp only [hm1] <;> linarith
  have hb₁ := hb u₁ hu₁0 hu₁1; rw [heq] at hb₁; have hb₂ := hb u₂ hu₂0 hu₂1
  have hmul : (m : ℝ) * |u₁ - u₂| ≤ 1 := by
    rw [← abs_of_pos hmR, ← abs_mul, mul_sub, abs_le]; constructor <;> linarith
  rw [le_div_iff₀ hmR, mul_comm]; exact hmul

/-- Bohr set size lower bound via pigeonhole on `[0, 1)^{|S|}`: for `0 < ρ ≤ 2`,
`(ρ / 2)^|S| * P ≤ |B(S, ρ)|`. -/
theorem bohrSet_card_lower_bound {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₂ : ρ ≤ 2) :
    (ρ / 2) ^ S.card * (P : ℝ) ≤ ((BohrSet S ρ).card : ℝ) := by
  by_cases hρ1 : ρ ≤ 1
  · set m : ℕ := ⌈1 / ρ⌉₊
    have h1 : (1 : ℝ) ≤ 1 / ρ := (one_le_div hρ₀).mpr hρ1
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      have := Nat.le_ceil (1 / ρ); rw [show ⌈1 / ρ⌉₊ = 0 from h0, Nat.cast_zero] at this; linarith
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hinv_le : 1 / (m : ℝ) ≤ ρ := by
      rw [div_le_iff₀ hmR]; linarith [(div_le_iff₀ hρ₀).mp (Nat.le_ceil (1 / ρ))]
    have hm_le : (m : ℝ) ≤ 2 / ρ := by
      have hlt : (m : ℝ) < 1 / ρ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 / ρ = 1 / ρ + 1 / ρ := by ring
      linarith
    have hcov : (Finset.univ : Finset (ZMod P)).card ≤
        Fintype.card (S → Fin m) * (BohrSet S ρ).card := by
      apply card_le_mul_card_of_fiber_sub Finset.univ (BohrSet S ρ)
        (fun x ξ => unitBucket m hm (((ξ.1 * x).val : ℝ) / (P : ℝ)))
      intro x _ y _ hΦ
      refine mem_bohrSet.mpr fun ξ hξ => ?_
      have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
      have habs := abs_sub_le_inv_of_unitBucket_eq hm (by positivity)
        ((div_le_one hPpos).mpr (by exact_mod_cast (ZMod.val_lt (ξ * x)).le)) (by positivity)
        ((div_le_one hPpos).mpr (by exact_mod_cast (ZMod.val_lt (ξ * y)).le)) (congrFun hΦ ⟨ξ, hξ⟩)
      obtain ⟨k, hk⟩ := zmod_val_sub_div_sub P (ξ * x) (ξ * y)
      rw [mul_sub, hk, torusDist_add_int]
      exact (torusDist_le_abs_sub_int _ 0).trans (by simpa using habs.trans hinv_le)
    rw [Finset.card_univ, ZMod.card P, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Fintype.card_fin] at hcov
    have hcovR : (P : ℝ) ≤ (2 / ρ) ^ S.card * ((BohrSet S ρ).card : ℝ) :=
      (by exact_mod_cast hcov : (P : ℝ) ≤ (m : ℝ) ^ S.card * ((BohrSet S ρ).card : ℝ)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmR.le hm_le S.card) (Nat.cast_nonneg _))
    have hdiv : (P : ℝ) / (2 / ρ) ^ S.card ≤ ((BohrSet S ρ).card : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc (ρ / 2) ^ S.card * (P : ℝ) = (P : ℝ) * ((2 / ρ) ^ S.card)⁻¹ := by
          rw [← inv_pow, inv_div, mul_comm]
      _ = (P : ℝ) / (2 / ρ) ^ S.card := by rw [← div_eq_mul_inv]
      _ ≤ ((BohrSet S ρ).card : ℝ) := hdiv
  · push Not at hρ1
    rw [bohrSet_eq_univ_of_half_le S (by linarith), Finset.card_univ, ZMod.card P]
    nlinarith [pow_le_one₀ (n := S.card) (by linarith : (0 : ℝ) ≤ ρ / 2) (by linarith),
      Nat.cast_nonneg (α := ℝ) P]

/-- Covering bound between nested Bohr sets: for `0 < s ≤ r`,
`|B(S, r)| ≤ ⌈2r / s⌉₊^|S| * |B(S, s)|`. -/
theorem bohrSet_card_covering {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) :
    ((BohrSet S r).card : ℝ) ≤ (⌈2 * r / s⌉₊ : ℝ) ^ S.card * ((BohrSet S s).card : ℝ) := by
  set m : ℕ := ⌈2 * r / s⌉₊
  have h2rs : 2 ≤ 2 * r / s := by rw [le_div_iff₀ hs]; linarith
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    have := Nat.le_ceil (2 * r / s); rw [show ⌈2 * r / s⌉₊ = 0 from h0, Nat.cast_zero] at this; linarith
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2r_m : 2 * r / (m : ℝ) ≤ s := by
    rw [div_le_iff₀ hmR]; linarith [(div_le_iff₀ hs).mp (Nat.le_ceil (2 * r / s))]
  let tval : ZMod P → ZMod P → ℝ := fun ξ x =>
    ((ξ * x).val : ℝ) / (P : ℝ) - (round (((ξ * x).val : ℝ) / (P : ℝ)) : ℝ)
  have hcov : (BohrSet S r).card ≤ Fintype.card (S → Fin m) * (BohrSet S s).card := by
    apply card_le_mul_card_of_fiber_sub (BohrSet S r) (BohrSet S s)
      (fun x ξ => unitBucket m hm ((tval ξ.1 x + r) / (2 * r)))
    intro x hx y hy hΦ
    refine mem_bohrSet.mpr fun ξ hξ => ?_
    have htx : |tval ξ x| ≤ r := mem_bohrSet.mp hx ξ hξ
    have hty : |tval ξ y| ≤ r := mem_bohrSet.mp hy ξ hξ
    have hu := abs_sub_le_inv_of_unitBucket_eq hm
      (div_nonneg (by linarith [(abs_le.mp htx).1]) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith [(abs_le.mp htx).2]))
      (div_nonneg (by linarith [(abs_le.mp hty).1]) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith [(abs_le.mp hty).2])) (congrFun hΦ ⟨ξ, hξ⟩)
    rw [show (tval ξ x + r) / (2 * r) - (tval ξ y + r) / (2 * r) =
        (tval ξ x - tval ξ y) / (2 * r) by ring, abs_div,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * r), div_le_iff₀ (by linarith : (0 : ℝ) < 2 * r)] at hu
    have ht_diff : |tval ξ x - tval ξ y| ≤ s := by
      calc |tval ξ x - tval ξ y| ≤ 1 / (m : ℝ) * (2 * r) := hu
        _ = 2 * r / (m : ℝ) := by ring
        _ ≤ s := h2r_m
    obtain ⟨k, hk⟩ := zmod_val_sub_div_sub P (ξ * x) (ξ * y)
    let k' : ℤ := round (((ξ * x).val : ℝ) / (P : ℝ)) - round (((ξ * y).val : ℝ) / (P : ℝ)) + k
    calc torusDist (((ξ * (x - y)).val : ℝ) / (P : ℝ))
        ≤ |((ξ * (x - y)).val : ℝ) / (P : ℝ) - (k' : ℝ)| := torusDist_le_abs_sub_int _ k'
      _ = |tval ξ x - tval ξ y| := by
          congr 1; rw [mul_sub, hk]; simp only [tval, k', Int.cast_add, Int.cast_sub]; ring
      _ ≤ s := ht_diff
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Fintype.card_fin] at hcov
  exact_mod_cast hcov

lemma bohrSet_card_double {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {r : ℝ} (hr : 0 < r) :
    ((BohrSet S (2 * r)).card : ℝ) ≤ (4 : ℝ) ^ S.card * ((BohrSet S r).card : ℝ) := by
  have h := bohrSet_card_covering S (r := 2 * r) (s := r) (by linarith) hr (by linarith)
  rw [show 2 * (2 * r) / r = (4 : ℝ) by field_simp [hr.ne']; ring,
    show ⌈(4 : ℝ)⌉₊ = 4 by norm_num] at h
  simpa using h

lemma bohrSet_card_scale_inv {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ κ : ℝ}
    (hρ : 0 < ρ) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ((BohrSet S ρ).card : ℝ) ≤ (3 / κ) ^ S.card * ((BohrSet S (ρ * κ)).card : ℝ) := by
  have h := bohrSet_card_covering S (r := ρ) (s := ρ * κ) hρ (mul_pos hρ hκ₀) (by nlinarith)
  rw [show 2 * ρ / (ρ * κ) = 2 / κ by field_simp [hρ.ne', hκ₀.ne']] at h
  have hceil : (⌈2 / κ⌉₊ : ℝ) ≤ 3 / κ := by
    have hlt : (⌈2 / κ⌉₊ : ℝ) < 2 / κ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / κ := (one_le_div hκ₀).mpr hκ₁
    have h3 : 3 / κ = 2 / κ + 1 / κ := by ring
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil S.card)
    (Nat.cast_nonneg _))

/-! ## Elementary 1D Monotone Slope Lemma -/

private lemma greedy_monotone_cover {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc 0 1))
    {M : ℝ} (hM : 0 ≤ M) :
    ∀ (n : ℕ) (s : Finset (ℝ × ℝ)), s.card ≤ n →
      ∀ (a₀ a b : ℝ), 0 ≤ a₀ → a₀ ≤ a → a < b → b ≤ 1 →
      (∀ p ∈ s, a₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ M * (p.2 - p.1) < f p.2 - f p.1) →
      Set.Icc a b ⊆ ⋃ p ∈ s, Set.Ioo p.1 p.2 →
      M * (b - a) < (f 1 - f a₀) + (f 1 - f a) := by
  classical
  intro n; induction n with
  | zero =>
    intro s hs a₀ a b _ _ hab _ _ hcov
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)] at hcov
    have := hcov ⟨le_rfl, hab.le⟩; simp at this
  | succ k ih =>
    intro s hs a₀ a b ha₀ h0a hab hb1 hval hcov
    set sa := s.filter fun p => p.1 < a ∧ a < p.2
    have hsa : sa.Nonempty := by
      rcases Set.mem_iUnion₂.mp (hcov ⟨le_rfl, hab.le⟩) with ⟨p, hps, hpa⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hps, hpa⟩⟩
    obtain ⟨p, hpsa, hpmax⟩ := Finset.exists_max_image sa Prod.snd hsa
    have hps : p ∈ s := (Finset.mem_filter.mp hpsa).1
    have hpa : p.1 < a ∧ a < p.2 := (Finset.mem_filter.mp hpsa).2
    have hpv := hval p hps
    have hfp1 : f a₀ ≤ f p.1 := hf ⟨ha₀, h0a.trans (hab.le.trans hb1)⟩ ⟨ha₀.trans hpv.1, hpv.2.1.le.trans hpv.2.2.1⟩ hpv.1
    by_cases hbp : b ≤ p.2
    · have hfp2 : f p.2 ≤ f 1 := hf ⟨ha₀.trans (hpv.1.trans hpv.2.1.le), hpv.2.2.1⟩ (by norm_num) hpv.2.2.1
      have hfa : f a ≤ f 1 := hf ⟨ha₀.trans h0a, hab.le.trans hb1⟩ (by norm_num) (hab.le.trans hb1)
      have hlen : M * (b - a) ≤ M * (p.2 - p.1) := mul_le_mul_of_nonneg_left (by linarith) hM
      linarith [hpv.2.2.2]
    · push Not at hbp
      set s' := s.filter fun q => p.2 < q.2
      have hcard : s'.card ≤ k := by
        have hss : s' ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq => by
          have hp' : p ∈ s' := hEq ▸ hps
          exact lt_irrefl p.2 (Finset.mem_filter.mp hp').2⟩
        have := Finset.card_lt_card hss; omega
      have hval' : ∀ q ∈ s', a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧ M * (q.2 - q.1) < f q.2 - f q.1 := by
        intro q hq
        have hqs : q ∈ s := (Finset.mem_filter.mp hq).1
        have hpq : p.2 < q.2 := (Finset.mem_filter.mp hq).2
        have hqv := hval q hqs
        have haq : a ≤ q.1 := by
          by_contra hlt; push Not at hlt
          have := hpmax q (Finset.mem_filter.mpr ⟨hqs, hlt, hpa.2.trans hpq⟩)
          linarith
        exact ⟨haq, hqv.2⟩
      have hcov' : Set.Icc p.2 b ⊆ ⋃ q ∈ s', Set.Ioo q.1 q.2 := by
        intro y hy
        rcases Set.mem_iUnion₂.mp (hcov ⟨hpa.2.le.trans hy.1, hy.2⟩) with ⟨q, hqs, hyq⟩
        exact Set.mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨hqs, lt_of_le_of_lt hy.1 hyq.2⟩, hyq⟩
      have hrec := ih s' hcard a p.2 b (ha₀.trans h0a) hpa.2.le hbp hb1 hval' hcov'
      have hstep : M * (p.2 - a) ≤ M * (p.2 - p.1) := mul_le_mul_of_nonneg_left (by linarith) hM
      linarith [hpv.2.2.2]

/-- Elementary 1D monotone slope lemma: any nondecreasing `f` on `[0, 1]` with `f 1 - f 0 ≤ C`
has a point `x ∈ [α, 1 - α]` with `f(x + δ) - f(x - δ) ≤ (4C/(1-2α))δ` for all `0 < δ ≤ α`. -/
theorem exists_good_slope_of_monotoneOn {f : ℝ → ℝ} {C α : ℝ}
    (hf : MonotoneOn f (Set.Icc 0 1)) (hC : f 1 - f 0 ≤ C) (hC0 : 0 ≤ C)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ x ∈ Set.Icc α (1 - α), ∀ δ : ℝ, 0 < δ → δ ≤ α →
      f (x + δ) - f (x - δ) ≤ (4 * C / (1 - 2 * α)) * δ := by
  classical
  set L : ℝ := 4 * C / (1 - 2 * α)
  by_contra hno; push Not at hno
  choose δfun hδp hδl hδb using fun x : Set.Icc α (1 - α) => hno x.1 x.2
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Set.Icc α (1 - α) => Set.Ioo (x.1 - δfun x) (x.1 + δfun x)) (fun _ => isOpen_Ioo)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by linarith [hδp ⟨y, hy⟩], by linarith [hδp ⟨y, hy⟩]⟩)
  let s : Finset (ℝ × ℝ) := t.image (fun x => (x.1 - δfun x, x.1 + δfun x))
  have hM : 0 ≤ L / 2 := div_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num)
  have hbound := greedy_monotone_cover hf hM s.card s le_rfl 0 α (1 - α) le_rfl hα0.le
    (by linarith) (by linarith)
    (fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      exact ⟨by linarith [x.2.1, hδl x], by linarith [hδp x], by linarith [x.2.2, hδl x],
        by rw [show (x.1 + δfun x) - (x.1 - δfun x) = 2 * δfun x by ring]; linarith [hδb x]⟩)
    (fun y hy => by
      rcases Set.mem_iUnion₂.mp (ht_cov hy) with ⟨x, hxt, hyx⟩
      exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ hxt, hyx⟩)
  have hfa : f 0 ≤ f α := hf (by norm_num) ⟨hα0.le, by linarith⟩ hα0.le
  have heq : L / 2 * (1 - α - α) = 2 * C := by
    dsimp only [L]; have hne : (1 - 2 * α : ℝ) ≠ 0 := by linarith
    rw [show 1 - α - α = 1 - 2 * α by ring]; field_simp [hne]; ring
  linarith

/-! ## Smooth Bohr Cutoffs: Basic Properties -/

/-- Smooth Bohr cutoff formed by averaging `1_{B(S, ρ)}` over `B(S, ρ * κ)`. -/
def bohrCutoff {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (ρ κ : ℝ) (x : ZMod P) : ℝ :=
  ((BohrSet S (ρ * κ)).card : ℝ)⁻¹ *
    ∑ y ∈ BohrSet S (ρ * κ), if x + y ∈ BohrSet S ρ then (1 : ℝ) else 0

lemma bohrCutoff_nonneg {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (ρ κ : ℝ) (x : ZMod P) :
    0 ≤ bohrCutoff S ρ κ x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

lemma bohrCutoff_le_one {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ κ : ℝ}
    (hρκ : 0 ≤ ρ * κ) (x : ZMod P) : bohrCutoff S ρ κ x ≤ 1 := by
  unfold bohrCutoff
  have hpos : (0 : ℝ) < ((BohrSet S (ρ * κ)).card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S hρκ)
  calc ((BohrSet S (ρ * κ)).card : ℝ)⁻¹ * _
      ≤ ((BohrSet S (ρ * κ)).card : ℝ)⁻¹ * ∑ _y ∈ BohrSet S (ρ * κ), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num)
          (inv_nonneg.mpr hpos.le)
    _ = 1 := by simp [inv_mul_cancel₀ hpos.ne']

lemma bohrCutoff_eq_zero_of_not_mem {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ κ : ℝ}
    {x : ZMod P} (hx : x ∉ BohrSet S (ρ * (1 + κ))) : bohrCutoff S ρ κ x = 0 := by
  unfold bohrCutoff; rw [Finset.sum_eq_zero, mul_zero]
  intro y hy; rw [ite_eq_right_iff]; intro hxy; exfalso
  have hsub := sub_mem_bohrSet hxy hy
  rw [add_sub_cancel_right, show ρ + ρ * κ = ρ * (1 + κ) by ring] at hsub; exact hx hsub

lemma bohrCutoff_eq_one_of_mem {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {ρ κ : ℝ}
    (hρκ : 0 ≤ ρ * κ) {x : ZMod P} (hx : x ∈ BohrSet S (ρ * (1 - κ))) :
    bohrCutoff S ρ κ x = 1 := by
  unfold bohrCutoff
  have hpos : (0 : ℝ) < ((BohrSet S (ρ * κ)).card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S hρκ)
  have hsum : (∑ y ∈ BohrSet S (ρ * κ), if x + y ∈ BohrSet S ρ then (1 : ℝ) else 0) =
      ((BohrSet S (ρ * κ)).card : ℝ) := by
    calc _ = ∑ _y ∈ BohrSet S (ρ * κ), (1 : ℝ) := Finset.sum_congr rfl fun y hy => by
          have ha := add_mem_bohrSet hx hy; rw [show ρ * (1 - κ) + ρ * κ = ρ by ring] at ha; simp [ha]
      _ = _ := by simp
  rw [hsum, inv_mul_cancel₀ hpos.ne']

/-! ## Discrete Fourier Transform and Harmonic Bound -/

/-- Discrete Fourier transform on `ZMod P`: `f̂(ξ) = P⁻¹ ∑_x f(x) eP(-ξ x)`. -/
def dft (P : ℕ) [NeZero P] (f : ZMod P → ℂ) (ξ : ZMod P) : ℂ :=
  (P : ℂ)⁻¹ * ∑ x : ZMod P, f x * eP P (-ξ * x)

lemma sum_sub_right_zmod {P : ℕ} [NeZero P] {M : Type*} [AddCommMonoid M]
    (g : ZMod P → M) (η : ZMod P) : ∑ ξ : ZMod P, g (ξ - η) = ∑ ζ : ZMod P, g ζ :=
  Fintype.sum_equiv (Equiv.subRight η) (fun ξ => g (ξ - η)) g fun _ => rfl

lemma sum_add_right_zmod {P : ℕ} [NeZero P] {M : Type*} [AddCommMonoid M]
    (g : ZMod P → M) (h : ZMod P) : ∑ x : ZMod P, g (x + h) = ∑ y : ZMod P, g y :=
  Fintype.sum_equiv (Equiv.addRight h) (fun x => g (x + h)) g fun _ => rfl

lemma sum_eP_mul (P : ℕ) [NeZero P] (ξ : ZMod P) :
    ∑ x : ZMod P, eP P (ξ * x) = if ξ = 0 then (P : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [eP_zero, ZMod.card P]
  · simp only [hξ, ↓reduceIte]
    have hne : eP P ξ ≠ 1 := fun h => hξ ((eP_eq_one_iff P ξ).mp h)
    have hshift : eP P ξ * ∑ x : ZMod P, eP P (ξ * x) = ∑ x : ZMod P, eP P (ξ * x) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod P, eP P ξ * eP P (ξ * x) = ∑ x : ZMod P, eP P (ξ * (x + 1)) :=
            Finset.sum_congr rfl fun x _ => by rw [mul_add, mul_one, eP_add, mul_comm]
        _ = ∑ x : ZMod P, eP P (ξ * x) := sum_add_right_zmod (fun x => eP P (ξ * x)) 1
    exact (mul_eq_zero.mp (by linear_combination hshift : (eP P ξ - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr hne)

lemma star_dft (P : ℕ) [NeZero P] (f : ZMod P → ℂ) (ξ : ZMod P) :
    starRingEnd ℂ (dft P f ξ) = (P : ℂ)⁻¹ * ∑ y : ZMod P, starRingEnd ℂ (f y) * eP P (ξ * y) := by
  unfold dft; rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  exact congrArg ((P : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ => by rw [map_mul, star_eP, neg_mul, neg_neg])

private lemma sum_dft_pair (P : ℕ) [NeZero P] (a b : ZMod P → ℂ) :
    ∑ η : ZMod P, ((P : ℂ)⁻¹ * ∑ x : ZMod P, a x * eP P (-η * x)) *
      ((P : ℂ)⁻¹ * ∑ y : ZMod P, b y * eP P (η * y)) =
    (P : ℂ)⁻¹ * ∑ x : ZMod P, a x * b x := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  calc ∑ η : ZMod P, ((P : ℂ)⁻¹ * ∑ x : ZMod P, a x * eP P (-η * x)) *
        ((P : ℂ)⁻¹ * ∑ y : ZMod P, b y * eP P (η * y))
      = (P : ℂ)⁻¹ * (P : ℂ)⁻¹ * ∑ η : ZMod P, ∑ x : ZMod P, ∑ y : ZMod P,
          a x * b y * eP P ((y - x) * η) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => ?_
        rw [show (P : ℂ)⁻¹ * (∑ x, a x * eP P (-η * x)) * ((P : ℂ)⁻¹ * ∑ y, b y * eP P (η * y)) =
            (P : ℂ)⁻¹ * (P : ℂ)⁻¹ * ((∑ x, a x * eP P (-η * x)) * ∑ y, b y * eP P (η * y)) by ring]
        refine congrArg ((P : ℂ)⁻¹ * (P : ℂ)⁻¹ * ·) ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        have h : eP P (-η * x) * eP P (η * y) = eP P ((y - x) * η) := by
          rw [← eP_add]; exact congrArg (eP P) (by ring)
        linear_combination a x * b y * h
    _ = (P : ℂ)⁻¹ * (P : ℂ)⁻¹ * ∑ x : ZMod P, ∑ y : ZMod P,
          a x * b y * ∑ η : ZMod P, eP P ((y - x) * η) := by
        refine congrArg ((P : ℂ)⁻¹ * (P : ℂ)⁻¹ * ·) ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    _ = (P : ℂ)⁻¹ * (P : ℂ)⁻¹ * ∑ x : ZMod P, a x * b x * (P : ℂ) := by
        refine congrArg ((P : ℂ)⁻¹ * (P : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => ?_)
        rw [Finset.sum_eq_single x]
        · rw [sub_self, sum_eP_mul]; simp
        · intro y _ hyx; rw [sum_eP_mul]; simp [sub_ne_zero.mpr hyx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
    _ = (P : ℂ)⁻¹ * ∑ x : ZMod P, a x * b x := by rw [← Finset.sum_mul]; field_simp [hP]

theorem fourier_inversion (P : ℕ) [NeZero P] (f : ZMod P → ℂ) (x : ZMod P) :
    f x = ∑ ξ : ZMod P, dft P f ξ * eP P (ξ * x) := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have h := sum_dft_pair P f (fun y => if y = x then (P : ℂ) else 0)
  have hb : ∀ ξ : ZMod P, (P : ℂ)⁻¹ * ∑ y : ZMod P, (if y = x then (P : ℂ) else 0) * eP P (ξ * y) =
      eP P (ξ * x) := fun ξ => by
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun hx => (hx (Finset.mem_univ x)).elim)]
    simp [hP]
  have hr : (P : ℂ)⁻¹ * ∑ y : ZMod P, f y * (if y = x then (P : ℂ) else 0) = f x := by
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun hx => (hx (Finset.mem_univ x)).elim)]
    simp only [↓reduceIte]; field_simp [hP]
  rw [hr] at h; rw [← h]
  exact Finset.sum_congr rfl fun ξ _ => by rw [hb ξ]; rfl

theorem parseval (P : ℕ) [NeZero P] (f : ZMod P → ℂ) :
    ∑ ξ : ZMod P, ‖dft P f ξ‖ ^ 2 = (P : ℝ)⁻¹ * ∑ x : ZMod P, ‖f x‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hC : ((∑ ξ : ZMod P, ‖dft P f ξ‖ ^ 2 : ℝ) : ℂ) =
      (((P : ℝ)⁻¹ * ∑ x : ZMod P, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum]
    calc ∑ ξ : ZMod P, ((‖dft P f ξ‖ ^ 2 : ℝ) : ℂ)
        = ∑ ξ : ZMod P, ((P : ℂ)⁻¹ * ∑ x : ZMod P, f x * eP P (-ξ * x)) *
            ((P : ℂ)⁻¹ * ∑ y : ZMod P, starRingEnd ℂ (f y) * eP P (ξ * y)) :=
          Finset.sum_congr rfl fun ξ _ => by rw [hnorm, star_dft]; rfl
      _ = (P : ℂ)⁻¹ * ∑ x : ZMod P, f x * starRingEnd ℂ (f x) :=
          sum_dft_pair P f (fun y => starRingEnd ℂ (f y))
      _ = (P : ℂ)⁻¹ * ∑ x : ZMod P, ((‖f x‖ ^ 2 : ℝ) : ℂ) :=
          congrArg ((P : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => (hnorm (f x)).symm)
  exact Complex.ofReal_inj.mp hC

theorem dft_mul (P : ℕ) [NeZero P] (f g : ZMod P → ℂ) (ξ : ZMod P) :
    dft P (f * g) ξ = ∑ η : ZMod P, dft P f η * dft P g (ξ - η) := by
  symm
  have hrew : ∀ η : ZMod P, dft P g (ξ - η) =
      (P : ℂ)⁻¹ * ∑ y : ZMod P, (g y * eP P (-ξ * y)) * eP P (η * y) := fun η => by
    unfold dft; refine congrArg ((P : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun y _ => ?_)
    have h : eP P (-(ξ - η) * y) = eP P (-ξ * y) * eP P (η * y) := by
      rw [← eP_add]; exact congrArg (eP P) (by ring)
    linear_combination g y * h
  have h := sum_dft_pair P f (fun y => g y * eP P (-ξ * y))
  simp_rw [← hrew] at h
  calc ∑ η : ZMod P, dft P f η * dft P g (ξ - η)
      = (P : ℂ)⁻¹ * ∑ x : ZMod P, f x * (g x * eP P (-ξ * x)) := h
    _ = dft P (f * g) ξ := by
        unfold dft; refine congrArg ((P : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ => by
          simp only [Pi.mul_apply]; ring)

lemma sum_inv_le_one_add_log : ∀ {N : ℕ}, 1 ≤ N →
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  intro N hN; induction N with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · simp
    · have hIcc : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      rw [Real.log_div h1.ne' h2.ne'] at hlog
      have hsub : 1 - ((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ) = 1 / ((m' + 2 : ℕ) : ℝ) := by
        push_cast; field_simp [h2.ne']; ring
      linarith [ih (by omega)]

end

end MrtTt2018
