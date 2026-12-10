import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.ZetaTools

/-!
# Gaussian lattice, angular Hecke characters, and quadrant representatives

Basic arithmetic of the Gaussian lattice `GaussianInt`, its canonical first-quadrant
representatives `Q1`, the angular Hecke characters `ξ_k`, and the representation
of `L_k(s)` and `L_k'(s)` as absolutely convergent sums over `Q1` for `Re s > 1`.
-/

namespace GouQuadPrimes

open Complex Filter Topology

/-- Complex lattice point corresponding to a pair of integers. -/
def lat (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

/-- Angular Hecke L-function hypothesis matching the frozen statement. -/
def AngleCond (L : ℕ → ℂ → ℂ) : Prop :=
  (∀ k : ℕ, 0 < k → Differentiable ℂ (L k)) ∧
  ∀ k : ℕ, 0 < k → ∀ s : ℂ, 1 < s.re →
    HasSum (fun z : ℤ × ℤ => if z = (0, 0) then 0 else (1 / 4 : ℂ) *
      (lat z / star (lat z)) ^ (2 * k) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ) ^ (-s)) (L k s)

/-- Integer-indexed angular character `ξ_k(z) = (z / star z)^(2k)` on `GaussianInt`. -/
noncomputable def xiCharZ (k : ℤ) (z : GaussianInt) : ℂ :=
  if z = 0 then 0 else ((z : ℂ) / star (z : ℂ)) ^ (2 * k)

/-- Natural-indexed angular character `ξ_k(z) = (z / star z)^(2k)` on `GaussianInt`. -/
noncomputable def xiChar (k : ℕ) (z : GaussianInt) : ℂ :=
  if z = 0 then 0 else ((z : ℂ) / star (z : ℂ)) ^ (2 * k)

lemma xiCharZ_natCast (k : ℕ) (z : GaussianInt) : xiCharZ (k : ℤ) z = xiChar k z := by
  simp only [xiCharZ, xiChar]
  split_ifs with h
  · rfl
  · norm_cast

lemma toComplex_pair (z : ℤ × ℤ) : ((⟨z.1, z.2⟩ : GaussianInt) : ℂ) = lat z := by
  simp [lat, GaussianInt.toComplex_def]

lemma norm_gaussian_eq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm_def, sq]

lemma natAbs_norm_cast (z : GaussianInt) : ((z.norm.natAbs : ℕ) : ℂ) = (z.norm : ℂ) := by
  rw [← Int.cast_natCast, GaussianInt.abs_natCast_norm]

lemma norm_xiCharZ {k : ℤ} {z : GaussianInt} (hz : z ≠ 0) : ‖xiCharZ k z‖ = 1 := by
  simp only [xiCharZ, hz, ↓reduceIte, norm_zpow, norm_div, norm_star]
  have hzc : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hz)
  rw [div_self hzc, one_zpow]

lemma norm_xiChar {k : ℕ} {z : GaussianInt} (hz : z ≠ 0) : ‖xiChar k z‖ = 1 := by
  rw [← xiCharZ_natCast]; exact norm_xiCharZ hz

lemma norm_xiCharZ_le (k : ℤ) (z : GaussianInt) : ‖xiCharZ k z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [xiCharZ, hz]
  · rw [norm_xiCharZ hz]

lemma norm_xiChar_le (k : ℕ) (z : GaussianInt) : ‖xiChar k z‖ ≤ 1 := by
  rw [← xiCharZ_natCast]; exact norm_xiCharZ_le (k : ℤ) z

lemma xiCharZ_mul (k : ℤ) (x y : GaussianInt) :
    xiCharZ k (x * y) = xiCharZ k x * xiCharZ k y := by
  by_cases hx : x = 0
  · simp [xiCharZ, hx]
  by_cases hy : y = 0
  · simp [xiCharZ, hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [xiCharZ, hx, hy, hxy, ↓reduceIte, map_mul, star_mul']
  rw [mul_div_mul_comm, mul_zpow]

lemma xiChar_mul (k : ℕ) (x y : GaussianInt) :
    xiChar k (x * y) = xiChar k x * xiChar k y := by
  simp only [← xiCharZ_natCast]; exact xiCharZ_mul (k : ℤ) x y

lemma xiCharZ_star (k : ℤ) (z : GaussianInt) : xiCharZ k (star z) = xiCharZ (-k) z := by
  by_cases hz : z = 0
  · simp [xiCharZ, hz]
  have hsz : star z ≠ 0 := by
    intro h; apply hz; simpa using congrArg star h
  simp only [xiCharZ, hz, hsz, ↓reduceIte, GaussianInt.toComplex_star]
  rw [show (2 * (-k) : ℤ) = -(2 * k) by ring, zpow_neg, Complex.star_def,
    starRingEnd_self_apply, ← inv_zpow, inv_div]

/-- Gaussian imaginary unit `i ∈ GaussianInt`. -/
def rotI : GaussianInt := ⟨0, 1⟩

lemma rotI_toComplex : (rotI : ℂ) = Complex.I := by
  simp [rotI, GaussianInt.toComplex_def]

lemma rotI_ne_zero : rotI ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.im h
  simp [rotI] at this

lemma rotI_pow_four : rotI ^ 4 = 1 := by
  ext <;> decide

lemma isUnit_rotI : IsUnit rotI := by
  refine ⟨⟨rotI, ⟨0, -1⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> decide

lemma isUnit_iff_norm_eq_one (u : GaussianInt) : IsUnit u ↔ u.norm = 1 := by
  constructor
  · rintro ⟨⟨a, b, hab, _⟩, rfl⟩
    have hmul : a.norm * b.norm = 1 := by
      have := congrArg Zsqrtd.norm hab
      simpa [Zsqrtd.norm_mul, Zsqrtd.norm_one] using this
    have ha : 0 ≤ a.norm := GaussianInt.norm_nonneg a
    have hb : 0 ≤ b.norm := GaussianInt.norm_nonneg b
    have hb0 : b.norm ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
    have hb1 : 1 ≤ b.norm := by omega
    show a.norm = 1
    nlinarith
  · intro h
    have hmul : u * star u = 1 := by
      have h1 := Zsqrtd.norm_eq_mul_conj u
      rw [h] at h1
      simpa using h1.symm
    exact isUnit_iff_exists_inv.mpr ⟨star u, hmul⟩

lemma unit_mem_rotI_pow (u : GaussianInt) (hu : IsUnit u) :
    ∃ j : Fin 4, u = rotI ^ (j : ℕ) := by
  have hn : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [← norm_gaussian_eq]; exact (isUnit_iff_norm_eq_one u).mp hu
  have hre_le : u.re ≤ 1 := by nlinarith [sq_nonneg u.im]
  have hre_ge : -1 ≤ u.re := by nlinarith [sq_nonneg u.im]
  have hre : u.re = 1 ∨ u.re = -1 ∨ u.re = 0 := by omega
  rcases hre with h | h | h
  · have him : u.im = 0 := by nlinarith
    refine ⟨0, ?_⟩; ext <;> simp [rotI, h, him]
  · have him : u.im = 0 := by nlinarith
    refine ⟨2, ?_⟩; ext <;> simp [rotI, h, him, sq]
  · have him_le : u.im ≤ 1 := by nlinarith
    have him_ge : -1 ≤ u.im := by nlinarith
    have him : u.im = 1 ∨ u.im = -1 := by
      have : u.im ^ 2 = 1 := by rw [h] at hn; linarith
      have : u.im ≠ 0 := by intro h0; rw [h0] at this; norm_num at this
      omega
    rcases him with h2 | h2
    · refine ⟨1, ?_⟩; ext <;> simp [rotI, h, h2]
    · refine ⟨3, ?_⟩; ext <;> simp [rotI, h, h2, pow_succ]

lemma xiCharZ_rotI (k : ℤ) : xiCharZ k rotI = 1 := by
  simp only [xiCharZ, rotI_ne_zero, ↓reduceIte, rotI_toComplex, Complex.star_def,
    Complex.conj_I, div_neg, div_self Complex.I_ne_zero]
  rw [zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]

lemma xiCharZ_unit (k : ℤ) {u : GaussianInt} (hu : IsUnit u) : xiCharZ k u = 1 := by
  obtain ⟨j, rfl⟩ := unit_mem_rotI_pow u hu
  induction (j : ℕ) with
  | zero => simp [xiCharZ]
  | succ m ih => rw [pow_succ, xiCharZ_mul, ih, xiCharZ_rotI, mul_one]

lemma xiCharZ_unit_mul (k : ℤ) {u : GaussianInt} (hu : IsUnit u) (z : GaussianInt) :
    xiCharZ k (u * z) = xiCharZ k z := by
  rw [xiCharZ_mul, xiCharZ_unit k hu, one_mul]

lemma xiChar_unit_mul (k : ℕ) {u : GaussianInt} (hu : IsUnit u) (z : GaussianInt) :
    xiChar k (u * z) = xiChar k z := by
  simp only [← xiCharZ_natCast]; exact xiCharZ_unit_mul (k : ℤ) hu z

/-- Canonical first-quadrant predicate for associate representatives in `GaussianInt`. -/
def isQ1 (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im

instance : DecidablePred isQ1 := fun z => by unfold isQ1; infer_instance

/-- Subtype of canonical first-quadrant Gaussian integers. -/
abbrev Q1 := { z : GaussianInt // isQ1 z }

lemma isQ1_ne_zero {z : GaussianInt} (hz : isQ1 z) : z ≠ 0 := by
  intro h; subst h; exact lt_irrefl 0 hz.1

lemma isQ1_norm_pos {z : GaussianInt} (hz : isQ1 z) : 0 < z.norm :=
  GaussianInt.norm_pos.mpr (isQ1_ne_zero hz)

lemma isQ1_natAbs_norm_pos {z : GaussianInt} (hz : isQ1 z) : 0 < z.norm.natAbs := by
  have h := isQ1_norm_pos hz
  omega

/-- Canonical first-quadrant representative of any `z : GaussianInt`. -/
def normQ1 (z : GaussianInt) : GaussianInt :=
  if 0 < z.re ∧ 0 ≤ z.im then z
  else if z.re ≤ 0 ∧ 0 < z.im then ⟨z.im, -z.re⟩
  else if z.re < 0 ∧ z.im ≤ 0 then -z
  else if 0 ≤ z.re ∧ z.im < 0 then ⟨-z.im, z.re⟩
  else 0

/-- Unit rotation mapping `z ≠ 0` into `Q1`. -/
def rotIdx (z : GaussianInt) : Fin 4 :=
  if 0 < z.re ∧ 0 ≤ z.im then 0
  else if z.re ≤ 0 ∧ 0 < z.im then 1
  else if z.re < 0 ∧ z.im ≤ 0 then 2
  else 3

lemma normQ1_isQ1 {z : GaussianInt} (hz : z ≠ 0) : isQ1 (normQ1 z) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h; push_neg at h; apply hz; ext <;> simp [h]
  unfold normQ1 isQ1
  split_ifs with h1 h2 h3 h4
  · exact h1
  · exact ⟨h2.2, by linarith [h2.1]⟩
  · exact ⟨by simp; linarith [h3.1], by simp; linarith [h3.2]⟩
  · exact ⟨by simp; linarith [h4.2], h4.1⟩
  · exfalso; omega

lemma rotI_pow_mul_normQ1 {z : GaussianInt} (hz : z ≠ 0) :
    rotI ^ (rotIdx z : ℕ) * normQ1 z = z := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h; push_neg at h; apply hz; ext <;> simp [h]
  unfold rotIdx normQ1
  split_ifs with h1 h2 h3 h4
  · simp
  · ext <;> simp [rotI]
  · ext <;> simp [rotI, sq]
  · ext <;> simp [rotI, pow_succ]
  · exfalso; omega

lemma normQ1_associated {z : GaussianInt} (hz : z ≠ 0) : Associated (normQ1 z) z := by
  refine ⟨(isUnit_rotI.pow (rotIdx z : ℕ)).unit, ?_⟩
  rw [mul_comm]
  exact rotI_pow_mul_normQ1 hz

lemma isQ1_eq_of_associated {x y : GaussianInt} (hx : isQ1 x) (hy : isQ1 y)
    (h : Associated x y) : x = y := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨j, hj⟩ := unit_mem_rotI_pow (u : GaussianInt) u.isUnit
  have heq : x * rotI ^ (j : ℕ) = y := by simpa [hj] using hu
  fin_cases j
  · simpa using heq
  · exfalso
    have hre : -x.im = y.re := by simpa [rotI] using congrArg Zsqrtd.re heq
    linarith [hx.2, hy.1]
  · exfalso
    have hre : -x.re = y.re := by simpa [rotI, sq] using congrArg Zsqrtd.re heq
    linarith [hx.1, hy.1]
  · exfalso
    have him : -x.re = y.im := by simpa [rotI, pow_succ] using congrArg Zsqrtd.im heq
    linarith [hx.1, hy.2]

lemma normQ1_eq_self {z : GaussianInt} (hz : isQ1 z) : normQ1 z = z :=
  isQ1_eq_of_associated (normQ1_isQ1 (isQ1_ne_zero hz)) hz (normQ1_associated (isQ1_ne_zero hz))

lemma normQ1_eq_of_associated {x y : GaussianInt} (hx : x ≠ 0) (h : Associated x y) :
    normQ1 x = normQ1 y := by
  have hy : y ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu⟩ := h
    exact hx (mul_eq_zero.mp hu |>.resolve_right u.ne_zero)
  exact isQ1_eq_of_associated (normQ1_isQ1 hx) (normQ1_isQ1 hy)
    ((normQ1_associated hx).trans (h.trans (normQ1_associated hy).symm))

lemma rotI_pow_inj {j₁ j₂ : Fin 4} (h : rotI ^ (j₁ : ℕ) = rotI ^ (j₂ : ℕ)) : j₁ = j₂ := by
  fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (exfalso; revert h; decide)

/-- Bijection between `Fin 4 × Q1` and nonzero Gaussian integers. -/
def q1Equiv : Fin 4 × Q1 ≃ { z : GaussianInt // z ≠ 0 } where
  toFun p := ⟨rotI ^ (p.1 : ℕ) * p.2.1,
    mul_ne_zero (pow_ne_zero _ rotI_ne_zero) (isQ1_ne_zero p.2.2)⟩
  invFun z := ⟨rotIdx z.1, ⟨normQ1 z.1, normQ1_isQ1 z.2⟩⟩
  left_inv := by
    rintro ⟨j, ⟨w, hw⟩⟩
    have hne : rotI ^ (j : ℕ) * w ≠ 0 := mul_ne_zero (pow_ne_zero _ rotI_ne_zero) (isQ1_ne_zero hw)
    have hass : Associated w (rotI ^ (j : ℕ) * w) :=
      ⟨(isUnit_rotI.pow (j : ℕ)).unit, by simp [mul_comm]⟩
    have hw' : normQ1 (rotI ^ (j : ℕ) * w) = w :=
      isQ1_eq_of_associated (normQ1_isQ1 hne) hw (normQ1_associated hne |>.trans hass.symm)
    have hpow : rotI ^ (rotIdx (rotI ^ (j : ℕ) * w) : ℕ) = rotI ^ (j : ℕ) := by
      have h1 := rotI_pow_mul_normQ1 hne
      rw [hw'] at h1
      exact mul_right_cancel₀ (isQ1_ne_zero hw) h1
    exact Prod.ext (rotI_pow_inj hpow) (Subtype.ext hw')
  right_inv := by
    rintro ⟨z, hz⟩
    exact Subtype.ext (rotI_pow_mul_normQ1 hz)

private lemma summable_nat_succ_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have h0 : Summable (fun n : ℕ => if n + 1 = 0 then (0 : ℝ) else ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    (summable_nat_add_iff 1).mpr (summable_nat_rpow_neg hσ)
  exact h0.congr (fun n => by simp)

private lemma tsum_nat_succ_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have heq : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ)) =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [(summable_nat_rpow_neg hσ).tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add]
    refine tsum_congr (fun n => ?_)
    simp
  rw [heq]
  exact tsum_nat_rpow_neg_le hσ

private def embQ1 (w : Q1) : ℕ × ℕ := ((w.1.re - 1).toNat, w.1.im.toNat)

private lemma embQ1_injective : Function.Injective embQ1 := by
  intro w₁ w₂ h
  have h1 : (w₁.1.re - 1).toNat = (w₂.1.re - 1).toNat := congrArg Prod.fst h
  have h2 : w₁.1.im.toNat = w₂.1.im.toNat := congrArg Prod.snd h
  apply Subtype.ext; ext
  · have ha1 : 0 ≤ w₁.1.re - 1 := by linarith [w₁.2.1]
    have ha2 : 0 ≤ w₂.1.re - 1 := by linarith [w₂.2.1]
    omega
  · have hb1 : 0 ≤ w₁.1.im := w₁.2.2
    have hb2 : 0 ≤ w₂.1.im := w₂.2.2
    omega

private lemma norm_Q1_rpow_le_emb {σ : ℝ} (hσ : 1 < σ) (w : Q1) :
    ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) ≤
      (((embQ1 w).1 + 1 : ℕ) : ℝ) ^ (-σ) * (((embQ1 w).2 + 1 : ℕ) : ℝ) ^ (-σ) := by
  have ha : ((embQ1 w).1 + 1 : ℕ) = w.1.re.natAbs := by
    dsimp [embQ1]; have := w.2.1; omega
  have hb : (embQ1 w).2 = w.1.im.natAbs := by
    dsimp [embQ1]; have := w.2.2; omega
  have hnorm_eq : ((w.1.norm.natAbs : ℕ) : ℝ) = (w.1.re : ℝ) ^ 2 + (w.1.im : ℝ) ^ 2 := by
    rw [← Int.cast_natCast (R := ℝ), GaussianInt.abs_natCast_norm, norm_gaussian_eq]
    push_cast; ring
  have hre_pos : (1 : ℝ) ≤ (w.1.re : ℝ) := by exact_mod_cast w.2.1
  have him_nn : (0 : ℝ) ≤ (w.1.im : ℝ) := by exact_mod_cast w.2.2
  have ha_eq : (((embQ1 w).1 + 1 : ℕ) : ℝ) = (w.1.re : ℝ) := by
    rw [ha, ← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg (le_of_lt w.2.1)]
  have hb_eq : (((embQ1 w).2 + 1 : ℕ) : ℝ) = (w.1.im : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, hb, ← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg w.2.2]
  rw [ha_eq, hb_eq, hnorm_eq, ← Real.mul_rpow (by linarith) (by linarith)]
  by_cases him0 : w.1.im = 0
  · have : (w.1.im : ℝ) = 0 := by exact_mod_cast him0
    rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      zero_add, mul_one]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith) (by linarith)
  · have him1 : (1 : ℝ) ≤ (w.1.im : ℝ) := by
      have : 1 ≤ w.1.im := by have := w.2.2; omega
      exact_mod_cast this
    have htight : (w.1.re : ℝ) * ((w.1.im : ℝ) + 1) ≤ (w.1.re : ℝ) ^ 2 + (w.1.im : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((w.1.re : ℝ) - (w.1.im : ℝ))]
    exact Real.rpow_le_rpow_of_nonpos (by nlinarith) htight (by linarith)

/-- Summability for `∑_{w ∈ Q1} (N w)^(-σ)` when `σ > 1`. -/
lemma summable_Q1_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun w : Q1 => ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) := by
  let f1 : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ (-σ)
  have h1 : Summable f1 := summable_nat_succ_rpow_neg hσ
  have hf1_nn : ∀ n : ℕ, 0 ≤ f1 n := fun n => Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) (-σ)
  have hprod : Summable (fun p : ℕ × ℕ => f1 p.1 * f1 p.2) :=
    h1.mul_of_nonneg h1 hf1_nn hf1_nn
  have hcomp : Summable (fun w : Q1 => f1 (embQ1 w).1 * f1 (embQ1 w).2) :=
    hprod.comp_injective embQ1_injective
  exact Summable.of_nonneg_of_le
    (fun w => Real.rpow_nonneg (Nat.cast_nonneg w.1.norm.natAbs) (-σ))
    (norm_Q1_rpow_le_emb hσ) hcomp

private def embQ1Equiv : Q1 ≃ ℕ × ℕ where
  toFun := embQ1
  invFun p := ⟨⟨(p.1 : ℤ) + 1, (p.2 : ℤ)⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
  left_inv w := by
    apply Subtype.ext; ext
    · dsimp [embQ1]; have := w.2.1; omega
    · dsimp [embQ1]; have := w.2.2; omega
  right_inv p := by
    ext <;> dsimp [embQ1] <;> omega

lemma tsum_Q1_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' w : Q1, ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) ≤ (1 + 1 / (σ - 1)) ^ 2 := by
  let f1 : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ (-σ)
  have h1 : Summable f1 := summable_nat_succ_rpow_neg hσ
  have hf1_nn : ∀ n : ℕ, 0 ≤ f1 n := fun n => Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) (-σ)
  have hprod : Summable (fun p : ℕ × ℕ => f1 p.1 * f1 p.2) :=
    h1.mul_of_nonneg h1 hf1_nn hf1_nn
  have hcomp : Summable (fun w : Q1 => f1 (embQ1 w).1 * f1 (embQ1 w).2) :=
    hprod.comp_injective embQ1_injective
  have hsum1 : ∑' n : ℕ, f1 n ≤ 1 + 1 / (σ - 1) := tsum_nat_succ_rpow_neg_le hσ
  have hnn : 0 ≤ ∑' n : ℕ, f1 n := tsum_nonneg hf1_nn
  calc
    ∑' w : Q1, ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)
      ≤ ∑' w : Q1, f1 (embQ1 w).1 * f1 (embQ1 w).2 :=
        (summable_Q1_rpow_neg hσ).tsum_le_tsum (norm_Q1_rpow_le_emb hσ) hcomp
    _ = ∑' p : ℕ × ℕ, f1 p.1 * f1 p.2 :=
        Equiv.tsum_eq embQ1Equiv (fun p : ℕ × ℕ => f1 p.1 * f1 p.2)
    _ = (∑' n : ℕ, f1 n) ^ 2 := by
        rw [sq, h1.tsum_mul_tsum h1 hprod]
    _ ≤ (1 + 1 / (σ - 1)) ^ 2 := by nlinarith

/-- Rewriting the `AngleCond` lattice sum over `ℤ × ℤ` as a sum over `Q1`. -/
lemma hasSum_L_Q1 {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun w : Q1 => xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) (L k s) := by
  have hsum_lat := hL.2 k hk s hs
  let f : GaussianInt → ℂ := fun z =>
    if z = 0 then 0 else xiChar k z * ((z.norm.natAbs : ℕ) : ℂ) ^ (-s)
  have hf_eq : ∀ z : ℤ × ℤ,
      (if z = (0, 0) then (0 : ℂ) else (1 / 4 : ℂ) *
        (lat z / star (lat z)) ^ (2 * k) * ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℂ) ^ (-s)) =
      (1 / 4 : ℂ) * f ⟨z.1, z.2⟩ := by
    intro ⟨a, b⟩
    by_cases h0 : (a, b) = (0, 0)
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      have hzero : (⟨0, 0⟩ : GaussianInt) = 0 := rfl
      simp [f, hzero]
    · have hg0 : (⟨a, b⟩ : GaussianInt) ≠ 0 := by
        intro h; apply h0; ext
        · exact congrArg Zsqrtd.re h
        · exact congrArg Zsqrtd.im h
      simp only [h0, ↓reduceIte, f, hg0, xiChar]
      have htc : ((⟨a, b⟩ : GaussianInt) : ℂ) = lat (a, b) := toComplex_pair (a, b)
      have hnm : ((⟨a, b⟩ : GaussianInt).norm.natAbs : ℂ) = ((a ^ 2 + b ^ 2 : ℤ) : ℂ) := by
        rw [natAbs_norm_cast, norm_gaussian_eq]
      rw [htc, hnm]
      ring
  have hsum_g : HasSum (fun z : GaussianInt => (1 / 4 : ℂ) * f z) (L k s) := by
    let e : GaussianInt ≃ ℤ × ℤ :=
      { toFun := fun z => (z.re, z.im)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have h1 := (Equiv.hasSum_iff e).mpr hsum_lat
    convert h1 using 1
    ext ⟨a, b⟩
    exact (hf_eq (a, b)).symm
  have hsum_nz : HasSum (fun z : { z : GaussianInt // z ≠ 0 } => (1 / 4 : ℂ) * f z.1) (L k s) := by
    refine (hasSum_subtype_iff_of_support_subset (s := { z : GaussianInt | z ≠ 0 }) ?_).mpr hsum_g
    intro z hz; simp only [Function.mem_support, ne_eq, Set.mem_setOf_eq] at hz ⊢
    intro h; apply hz; simp [f, h]
  have hsum_prod : HasSum (fun p : Fin 4 × Q1 => (1 / 4 : ℂ) * f (q1Equiv p).1) (L k s) :=
    (Equiv.hasSum_iff q1Equiv).mpr hsum_nz
  have hconst : ∀ p : Fin 4 × Q1,
      (1 / 4 : ℂ) * f (q1Equiv p).1 =
        (1 / 4 : ℂ) * (xiChar k p.2.1 * ((p.2.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) := by
    rintro ⟨j, ⟨w, hw⟩⟩
    have hne : rotI ^ (j : ℕ) * w ≠ 0 := mul_ne_zero (pow_ne_zero _ rotI_ne_zero) (isQ1_ne_zero hw)
    have hunit : IsUnit (rotI ^ (j : ℕ)) := isUnit_rotI.pow _
    have hnorm : (rotI ^ (j : ℕ) * w).norm = w.norm := by
      rw [Zsqrtd.norm_mul, (isUnit_iff_norm_eq_one _).mp hunit, one_mul]
    simp only [q1Equiv, Equiv.coe_fn_mk, f, hne, ↓reduceIte, xiChar_unit_mul k hunit, hnorm]
  have hsum_prod' : HasSum (fun p : Fin 4 × Q1 =>
      (1 / 4 : ℂ) * (xiChar k p.2.1 * ((p.2.1.norm.natAbs : ℕ) : ℂ) ^ (-s))) (L k s) := by
    simpa only [hconst] using hsum_prod
  have hsum_Q1 : Summable (fun w : Q1 => xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (g := fun w : Q1 => ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re))
      (summable_Q1_rpow_neg hs) (fun w => ?_)
    rw [norm_mul, norm_xiChar (isQ1_ne_zero w.2), one_mul]
    have hpos : (0 : ℝ) < ((w.1.norm.natAbs : ℕ) : ℝ) := by
      exact_mod_cast isQ1_natAbs_norm_pos w.2
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  have hsum_each : ∀ j : Fin 4, HasSum
      (fun w : Q1 => (1 / 4 : ℂ) * (xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s)))
      ((1 / 4 : ℂ) * ∑' w : Q1, xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) :=
    fun _ => (hsum_Q1.hasSum).mul_left (1 / 4 : ℂ)
  have htot_sig : HasSum (fun p : Σ _ : Fin 4, Q1 =>
      (1 / 4 : ℂ) * (xiChar k p.2.1 * ((p.2.1.norm.natAbs : ℕ) : ℂ) ^ (-s)))
      (∑ _ : Fin 4, (1 / 4 : ℂ) * ∑' w : Q1, xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) :=
    (hasSum_fintype _).sigma_of_hasSum hsum_each
      ((Equiv.summable_iff (Equiv.sigmaEquivProd (Fin 4) Q1)).mpr hsum_prod'.summable)
  have htot : HasSum (fun p : Fin 4 × Q1 =>
      (1 / 4 : ℂ) * (xiChar k p.2.1 * ((p.2.1.norm.natAbs : ℕ) : ℂ) ^ (-s)))
      (∑ _ : Fin 4, (1 / 4 : ℂ) * ∑' w : Q1, xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) :=
    (Equiv.hasSum_iff (Equiv.sigmaEquivProd (Fin 4) Q1)).mp htot_sig
  have heq := hsum_prod'.unique htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at heq
  have heq' : L k s = ∑' w : Q1, xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s) := by
    rw [heq]; ring
  rw [heq']
  exact hsum_Q1.hasSum

/-- Termwise differentiation of the `Q1` Dirichlet series for `L_k` on `Re s > 1`. -/
lemma hasDerivAt_L_Q1 {L : ℕ → ℂ → ℂ} (hL : AngleCond L) {k : ℕ} (hk : 0 < k)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun w : Q1 =>
      -((Real.log ((w.1.norm.natAbs : ℕ) : ℝ) : ℂ) *
        xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s))) (deriv (L k) s) := by
  set δ : ℝ := (s.re - 1) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set σ₀ : ℝ := 1 + δ
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  have hs_gt : σ₀ + 2 * δ = s.re := by dsimp [σ₀, δ]; ring
  have hbound_sum : Summable (fun w : Q1 =>
      (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ₀)) :=
    (summable_Q1_rpow_neg hσ₀).mul_left (1 / δ)
  let gFun : Q1 → ℂ → ℂ := fun w z =>
    xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-z)
  let gDeriv : Q1 → ℂ → ℂ := fun w z =>
    -((Real.log ((w.1.norm.natAbs : ℕ) : ℝ) : ℂ) *
      xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-z))
  let uBound : Q1 → ℝ := fun w =>
    (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ₀)
  have hderiv : HasDerivAt (fun z : ℂ => ∑' w : Q1, gFun w z) (∑' w : Q1, gDeriv w s) s := by
    refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (F := ℂ) (g := gFun) (g' := gDeriv)
      (u := uBound) (t := Metric.ball s δ) hbound_sum Metric.isOpen_ball
      (convex_ball s δ).isPreconnected ?_ ?_ (Metric.mem_ball_self hδ)
      (hasSum_L_Q1 hL hk hs).summable (Metric.mem_ball_self hδ)
    · intro w z _
      have hpos : (0 : ℝ) < ((w.1.norm.natAbs : ℕ) : ℝ) := by
        exact_mod_cast isQ1_natAbs_norm_pos w.2
      have hne : (((w.1.norm.natAbs : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have h1 : HasDerivAt (fun w' : ℂ => (((w.1.norm.natAbs : ℕ) : ℝ) : ℂ) ^ (-w'))
          ((((w.1.norm.natAbs : ℕ) : ℝ) : ℂ) ^ (-z) *
            Complex.log (((w.1.norm.natAbs : ℕ) : ℝ) : ℂ) * (-1)) z :=
        HasDerivAt.const_cpow (hasDerivAt_id z).neg (Or.inl hne)
      have hlog : Complex.log (((w.1.norm.natAbs : ℕ) : ℝ) : ℂ) =
          (Real.log ((w.1.norm.natAbs : ℕ) : ℝ) : ℂ) := (Complex.ofReal_log hpos.le).symm
      rw [hlog] at h1
      have h2 := h1.const_mul (xiChar k w.1)
      have hfn : (fun w' : ℂ => xiChar k w.1 * (((w.1.norm.natAbs : ℕ) : ℝ) : ℂ) ^ (-w')) = gFun w := by
        ext z'; simp [gFun, Complex.ofReal_natCast]
      rw [hfn] at h2
      convert h2 using 1
      simp only [gDeriv, Complex.ofReal_natCast]; ring
    · intro w z hz
      have hpos : (0 : ℝ) < ((w.1.norm.natAbs : ℕ) : ℝ) := by
        exact_mod_cast isQ1_natAbs_norm_pos w.2
      have hge1 : (1 : ℝ) ≤ ((w.1.norm.natAbs : ℕ) : ℝ) := by
        exact_mod_cast isQ1_natAbs_norm_pos w.2
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hge1), norm_xiChar (isQ1_ne_zero w.2), mul_one,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
      have hzre : σ₀ + δ ≤ z.re := by
        have hlt : ‖z - s‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hlt.le)).1
        rw [Complex.sub_re] at hre
        linarith
      have hlog_le : Real.log ((w.1.norm.natAbs : ℕ) : ℝ) ≤
          (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ δ := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos δ)
        rw [Real.log_rpow hpos] at h
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
        linarith
      have hrp_le : ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-z.re) ≤
          ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-(σ₀ + δ)) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      calc
        Real.log ((w.1.norm.natAbs : ℕ) : ℝ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-z.re)
          ≤ ((1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ δ) *
              ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-(σ₀ + δ)) :=
            mul_le_mul hlog_le hrp_le (Real.rpow_nonneg hpos.le _) (by positivity)
        _ = (1 / δ) * (((w.1.norm.natAbs : ℕ) : ℝ) ^ δ *
              ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-(σ₀ + δ))) := by ring
        _ = (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ₀) := by
            rw [← Real.rpow_add hpos]; congr 2; ring
  have hcongr : (fun z : ℂ => ∑' w : Q1, xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-z))
      =ᶠ[𝓝 s] L k := by
    filter_upwards [Metric.ball_mem_nhds s hδ] with z hz
    have hlt : ‖z - s‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hlt.le)).1
    rw [Complex.sub_re] at hre
    exact (hasSum_L_Q1 hL hk (by linarith)).tsum_eq
  have hderivL := hderiv.congr_of_eventuallyEq hcongr.symm
  rw [hderivL.deriv]
  refine Summable.hasSum ?_
  refine Summable.of_norm_bounded (g := fun w : Q1 =>
      (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ₀)) hbound_sum (fun w => ?_)
  have hpos : (0 : ℝ) < ((w.1.norm.natAbs : ℕ) : ℝ) := by
    exact_mod_cast isQ1_natAbs_norm_pos w.2
  have hge1 : (1 : ℝ) ≤ ((w.1.norm.natAbs : ℕ) : ℝ) := by
    exact_mod_cast isQ1_natAbs_norm_pos w.2
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hge1), norm_xiChar (isQ1_ne_zero w.2), mul_one,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  have hlog_le : Real.log ((w.1.norm.natAbs : ℕ) : ℝ) ≤
      (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ δ := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos δ)
    rw [Real.log_rpow hpos] at h
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
    linarith
  have hrp_le : ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) ≤
      ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-(σ₀ + δ)) :=
    Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
  calc
    Real.log ((w.1.norm.natAbs : ℕ) : ℝ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)
      ≤ ((1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ δ) *
          ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-(σ₀ + δ)) :=
        mul_le_mul hlog_le hrp_le (Real.rpow_nonneg hpos.le _) (by positivity)
    _ = (1 / δ) * (((w.1.norm.natAbs : ℕ) : ℝ) ^ δ *
          ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-(σ₀ + δ))) := by ring
    _ = (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ₀) := by
        rw [← Real.rpow_add hpos]; congr 2; ring

end GouQuadPrimes
