import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart4
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Field

/-
Adapted from Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Canonical nondegenerate additive characters on `QMod d` for `𝓞 K7 = ℤ[θ]`
(built from the trace-dual functional `kLam`, the `θ^2`-coordinate, which equals
`Tr(x / f'(θ))` by Euler's lemma), Gauss sums of primitive characters, and the
multiplicative-to-additive conversion inequality feeding the large sieve. -/

open NumberField Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-! ### Part 1: integral coordinates and the trace-dual functional `kLam` -/

lemma mkO7_add_mkO7 (a b c a' b' c' : ℤ) :
    mkO7 a b c + mkO7 a' b' c' = mkO7 (a + a') (b + b') (c + c') := by
  unfold mkO7; push_cast; ring

lemma mkO7_sub_mkO7 (a b c a' b' c' : ℤ) :
    mkO7 a b c - mkO7 a' b' c' = mkO7 (a - a') (b - b') (c - c') := by
  unfold mkO7; push_cast; ring

lemma intCast_mul_mkO7 (k a b c : ℤ) :
    (k : 𝓞 K7) * mkO7 a b c = mkO7 (k * a) (k * b) (k * c) := by
  unfold mkO7; push_cast; ring

lemma mkO7_mul_θ7O (a b c : ℤ) : mkO7 a b c * θ7O = mkO7 c (a + 2 * c) (b - c) := by
  unfold mkO7
  have h := θ7O_cube
  push_cast
  linear_combination (c : 𝓞 K7) * h

/-- Integer coordinates of `x : 𝓞 K7` in the power basis `1, θ, θ^2`. -/
def kVec (x : 𝓞 K7) : Fin 3 → ℤ :=
  let a := Classical.choose (discr_K7_and_basis.2 x)
  let h1 := Classical.choose_spec (discr_K7_and_basis.2 x)
  let b := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let c := Classical.choose h2
  ![a, b, c]

lemma mkO7_kVec (x : 𝓞 K7) : mkO7 (kVec x 0) (kVec x 1) (kVec x 2) = x := by
  let h1 := Classical.choose_spec (discr_K7_and_basis.2 x)
  let h2 := Classical.choose_spec h1
  exact (Classical.choose_spec h2).symm

lemma kVec_mkO7 (a b c : ℤ) : kVec (mkO7 a b c) = ![a, b, c] := by
  have h := mkO7_kVec (mkO7 a b c)
  obtain ⟨h0, h1, h2⟩ := mkO7_injective h
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

lemma kVec_injective : Function.Injective kVec := by
  intro x y h
  rw [← mkO7_kVec x, ← mkO7_kVec y, h]

/-- The trace-dual functional: the `θ^2`-coordinate. -/
def kLam (x : 𝓞 K7) : ℤ := kVec x 2

lemma kLam_mkO7 (a b c : ℤ) : kLam (mkO7 a b c) = c := by
  simp [kLam, kVec_mkO7]

lemma kLam_add (x y : 𝓞 K7) : kLam (x + y) = kLam x + kLam y := by
  have h : x + y = mkO7 (kVec x 0 + kVec y 0) (kVec x 1 + kVec y 1) (kVec x 2 + kVec y 2) := by
    rw [← mkO7_add_mkO7, mkO7_kVec, mkO7_kVec]
  rw [h, kLam_mkO7]; rfl

lemma kLam_sub (x y : 𝓞 K7) : kLam (x - y) = kLam x - kLam y := by
  have h : x - y = mkO7 (kVec x 0 - kVec y 0) (kVec x 1 - kVec y 1) (kVec x 2 - kVec y 2) := by
    rw [← mkO7_sub_mkO7, mkO7_kVec, mkO7_kVec]
  rw [h, kLam_mkO7]; rfl

lemma kLam_zero : kLam 0 = 0 := by
  have h := kLam_add 0 0
  rw [add_zero] at h
  linarith

lemma kLam_neg (x : 𝓞 K7) : kLam (-x) = -kLam x := by
  have h := kLam_sub 0 x
  rw [zero_sub, kLam_zero, zero_sub] at h
  exact h

lemma kLam_intCast_mul (k : ℤ) (x : 𝓞 K7) : kLam ((k : 𝓞 K7) * x) = k * kLam x := by
  have h : (k : 𝓞 K7) * x = mkO7 (k * kVec x 0) (k * kVec x 1) (k * kVec x 2) := by
    rw [← intCast_mul_mkO7, mkO7_kVec]
  rw [h, kLam_mkO7]; rfl

lemma kLam_mul_θ7O (x : 𝓞 K7) : kLam (x * θ7O) = kVec x 1 - kVec x 2 := by
  have h : x * θ7O = mkO7 (kVec x 2) (kVec x 0 + 2 * kVec x 2) (kVec x 1 - kVec x 2) := by
    rw [← mkO7_mul_θ7O, mkO7_kVec]
  rw [h, kLam_mkO7]

lemma kLam_mul_θ7O_sq (x : 𝓞 K7) :
    kLam (x * θ7O ^ 2) = kVec x 0 - kVec x 1 + 3 * kVec x 2 := by
  have h : x * θ7O ^ 2 = mkO7 (kVec x 1 - kVec x 2)
      (kVec x 2 + 2 * (kVec x 1 - kVec x 2))
      ((kVec x 0 + 2 * kVec x 2) - (kVec x 1 - kVec x 2)) := by
    rw [pow_two, ← mul_assoc, ← mkO7_mul_θ7O, ← mkO7_mul_θ7O, mkO7_kVec]
  rw [h, kLam_mkO7]; ring

/-- Nondegeneracy of the trace-dual pairing: if `N ∣ kLam (e * b)` for `b = 1, θ, θ^2`,
then `N ∣ e` in `𝓞 K7`. -/
lemma intCast_dvd_of_kLam {e : 𝓞 K7} {N : ℤ} (h1 : N ∣ kLam e) (h2 : N ∣ kLam (e * θ7O))
    (h3 : N ∣ kLam (e * θ7O ^ 2)) : (N : 𝓞 K7) ∣ e := by
  rw [kLam_mul_θ7O] at h2
  rw [kLam_mul_θ7O_sq] at h3
  have hc : N ∣ kVec e 2 := h1
  have hb : N ∣ kVec e 1 := by
    have heq : kVec e 1 = (kVec e 1 - kVec e 2) + kVec e 2 := by ring
    rw [heq]; exact dvd_add h2 hc
  have ha : N ∣ kVec e 0 := by
    have heq : kVec e 0 = (kVec e 0 - kVec e 1 + 3 * kVec e 2) + kVec e 1 - 3 * kVec e 2 := by
      ring
    rw [heq]; exact dvd_sub (dvd_add h3 hb) (dvd_mul_of_dvd_right hc 3)
  obtain ⟨k0, hk0⟩ := ha
  obtain ⟨k1, hk1⟩ := hb
  obtain ⟨k2, hk2⟩ := hc
  refine ⟨mkO7 k0 k1 k2, ?_⟩
  rw [intCast_mul_mkO7, ← hk0, ← hk1, ← hk2, mkO7_kVec]

/-! ### Part 2: the norm cofactor `kDt d` with `d * kDt d = nrm d` -/

lemma dvd_nrm_self (d : 𝓞 K7) : d ∣ ((nrm d : ℕ) : 𝓞 K7) := by
  have h := Ideal.absNorm_mem (spanI d)
  rw [absNorm_spanI, spanI, Ideal.mem_span_singleton] at h
  exact h

/-- Cofactor `kDt d = nrm d / d`. -/
def kDt (d : 𝓞 K7) : 𝓞 K7 := Classical.choose (dvd_nrm_self d)

lemma mul_kDt (d : 𝓞 K7) : d * kDt d = ((nrm d : ℕ) : 𝓞 K7) :=
  (Classical.choose_spec (dvd_nrm_self d)).symm

lemma nrm_pos_of_ne_zero {d : 𝓞 K7} (hd : d ≠ 0) : 0 < nrm d :=
  Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd)

lemma natCast_nrm_ne_zero {d : 𝓞 K7} (hd : d ≠ 0) : ((nrm d : ℕ) : 𝓞 K7) ≠ 0 := by
  rw [← mul_kDt d]
  intro h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact hd h
  · have h1 := mul_kDt d
    rw [h, mul_zero] at h1
    have h2 := congrArg nrm h1
    rw [nrm_natCast, CMGold.nrm_eq_zero.mpr rfl] at h2
    have h3 := nrm_pos_of_ne_zero hd
    have h4 : 0 < nrm d ^ deg K7 := pow_pos h3 _
    omega

/-! ### Part 3: the exponential `kE t = exp(2 π i t)` -/

/-- `kE t = exp(2 π i t)`. -/
def kE (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma kE_zero : kE 0 = 1 := by simp [kE]

lemma kE_add (s t : ℝ) : kE (s + t) = kE s * kE t := by
  unfold kE
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma kE_intCast (k : ℤ) : kE (k : ℝ) = 1 := by
  unfold kE
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma kE_add_intCast (t : ℝ) (k : ℤ) : kE (t + k) = kE t := by
  rw [kE_add, kE_intCast, mul_one]

lemma norm_kE (t : ℝ) : ‖kE t‖ = 1 := by
  unfold kE
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

lemma kE_ne_zero (t : ℝ) : kE t ≠ 0 := by
  intro h0
  have h := norm_kE t
  rw [h0, norm_zero] at h
  norm_num at h

lemma star_kE (t : ℝ) : starRingEnd ℂ (kE t) = kE (-t) := by
  have hmul : starRingEnd ℂ (kE t) * kE t = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_kE]
    simp
  have hinv : kE (-t) * kE t = 1 := by
    rw [← kE_add, neg_add_cancel, kE_zero]
  exact mul_right_cancel₀ (kE_ne_zero t) (hmul.trans hinv.symm)

lemma kE_eq_one_iff (t : ℝ) : kE t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold kE
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have hmul : (2 * Real.pi * Complex.I : ℂ) * (t : ℂ) = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
      linear_combination hk
    have hceq := mul_left_cancel₀ hne hmul
    exact_mod_cast hceq
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    ring

/-! ### Part 4: the canonical additive character on `QMod d` -/

/-- Canonical nondegenerate additive character `[x] ↦ e(kLam (x * kDt d) / nrm d)`. -/
def kAddChar (d : 𝓞 K7) : AddChar (QMod d) ℂ where
  toFun := Quotient.lift (fun x : 𝓞 K7 => kE ((kLam (x * kDt d) : ℝ) / (nrm d : ℝ))) (by
    intro x y hrel
    have hxy : d ∣ x - y := qModMk_eq_iff.1 (Quotient.sound hrel)
    rcases hxy with ⟨m, hm⟩
    have hk : kLam (x * kDt d) = kLam (y * kDt d) + ((nrm d : ℕ) : ℤ) * kLam m := by
      have h1 : x * kDt d = y * kDt d + (((nrm d : ℕ) : ℤ) : 𝓞 K7) * m := by
        have hx : x = y + d * m := by rw [← hm]; ring
        have h2 := mul_kDt d
        rw [hx]
        push_cast
        linear_combination m * h2
      rw [h1, kLam_add, kLam_intCast_mul]
    change kE ((kLam (x * kDt d) : ℝ) / (nrm d : ℝ)) =
      kE ((kLam (y * kDt d) : ℝ) / (nrm d : ℝ))
    by_cases hN : (nrm d : ℝ) = 0
    · rw [hN, div_zero, div_zero]
    · rw [hk]
      push_cast
      rw [add_div, mul_div_cancel_left₀ _ hN]
      exact kE_add_intCast _ _)
  map_zero_eq_one' := by
    change kE ((kLam (0 * kDt d) : ℝ) / (nrm d : ℝ)) = 1
    simp [kLam_zero, kE_zero]
  map_add_eq_mul' := by
    intro x y
    obtain ⟨a, rfl⟩ := qModMk_surjective d x
    obtain ⟨b, rfl⟩ := qModMk_surjective d y
    rw [← map_add]
    change kE ((kLam ((a + b) * kDt d) : ℝ) / (nrm d : ℝ)) =
      kE ((kLam (a * kDt d) : ℝ) / (nrm d : ℝ)) * kE ((kLam (b * kDt d) : ℝ) / (nrm d : ℝ))
    rw [add_mul, kLam_add]
    push_cast
    rw [add_div, kE_add]

lemma kAddChar_mk (d a : 𝓞 K7) :
    kAddChar d (qModMk d a) = kE ((kLam (a * kDt d) : ℝ) / (nrm d : ℝ)) := rfl

lemma kAddChar_mulShift_eq_one_iff {d : 𝓞 K7} (hd : d ≠ 0) (a : 𝓞 K7) :
    (kAddChar d).mulShift (qModMk d a) = 1 ↔ d ∣ a := by
  have hN : (nrm d : ℝ) ≠ 0 := by exact_mod_cast (nrm_pos_of_ne_zero hd).ne'
  constructor
  · intro h1
    have hdvd : ∀ b : 𝓞 K7, ((nrm d : ℕ) : ℤ) ∣ kLam (a * kDt d * b) := by
      intro b
      have h := DFunLike.congr_fun h1 (qModMk d b)
      rw [AddChar.mulShift_apply, one_apply, ← map_mul, kAddChar_mk, kE_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      refine ⟨k, ?_⟩
      have h2 : (kLam (a * b * kDt d) : ℝ) = (nrm d : ℝ) * k := by
        rw [div_eq_iff hN] at hk; linarith
      have h3 : kLam (a * b * kDt d) = ((nrm d : ℕ) : ℤ) * k := by exact_mod_cast h2
      rw [show a * kDt d * b = a * b * kDt d by ring, h3]
    have h1' : ((nrm d : ℕ) : ℤ) ∣ kLam (a * kDt d) := by
      have := hdvd 1; rwa [mul_one] at this
    obtain ⟨c, hc⟩ := intCast_dvd_of_kLam h1' (hdvd θ7O) (hdvd (θ7O ^ 2))
    refine ⟨c, ?_⟩
    have hNO := natCast_nrm_ne_zero hd
    have hkey : ((nrm d : ℕ) : 𝓞 K7) * a = ((nrm d : ℕ) : 𝓞 K7) * (d * c) := by
      have hc' : a * kDt d = ((nrm d : ℕ) : 𝓞 K7) * c := by rw [hc]; push_cast; ring
      calc ((nrm d : ℕ) : 𝓞 K7) * a = (d * kDt d) * a := by rw [mul_kDt]
        _ = d * (a * kDt d) := by ring
        _ = ((nrm d : ℕ) : 𝓞 K7) * (d * c) := by rw [hc']; ring
    exact mul_left_cancel₀ hNO hkey
  · rintro ⟨m, rfl⟩
    ext x
    obtain ⟨b, rfl⟩ := qModMk_surjective d x
    rw [AddChar.mulShift_apply, one_apply, ← map_mul, kAddChar_mk, kE_eq_one_iff]
    refine ⟨kLam (m * b), ?_⟩
    have h1 : d * m * b * kDt d = (((nrm d : ℕ) : ℤ) : 𝓞 K7) * (m * b) := by
      have h2 := mul_kDt d
      push_cast
      linear_combination (m * b) * h2
    rw [h1, kLam_intCast_mul]
    push_cast
    field_simp

lemma sum_kAddChar_mul {d : 𝓞 K7} (hd : d ≠ 0) [Fintype (QMod d)] (a : QMod d) :
    ∑ x : QMod d, kAddChar d (a * x) = if a = 0 then (nrm d : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [card_qMod hd]
  · simp only [ha, ↓reduceIte]
    obtain ⟨α, rfl⟩ := qModMk_surjective d a
    have hnd : ¬ d ∣ α := fun hdvd => ha (qModMk_eq_zero_iff.2 hdvd)
    have hne1 : (kAddChar d).mulShift (qModMk d α) ≠ 1 :=
      (kAddChar_mulShift_eq_one_iff hd α).not.2 hnd
    have hsum := AddChar.sum_eq_zero_of_ne_one hne1
    simpa [AddChar.mulShift_apply] using hsum

/-! ### Part 5: Gauss sums of primitive characters -/

/-- Gauss sum of a character mod `d` against the canonical additive character. -/
def kGaussSum {d : 𝓞 K7} [Fintype (QMod d)] (χ : QChar d) : ℂ :=
  gaussSum χ (kAddChar d)

lemma qFactorsThrough_of_gaussSum_ne_zero {d c : 𝓞 K7} (hd : d ≠ 0) (hcd : c ∣ d)
    [Fintype (QMod d)] {χ : QChar d} {e : AddChar (QMod d) ℂ}
    (he : e.mulShift (qModMk d c) = 1) (hne : gaussSum χ e ≠ 0) :
    qFactorsThrough χ c := by
  rw [qFactorsThrough_iff_ker hd hcd]
  intro u hu
  have hmul : χ (u : QMod d) * gaussSum χ e = gaussSum χ e := by
    suffices hshift : e.mulShift (u : QMod d) = e by
      conv_lhs => rw [← hshift, gaussSum_mulShift]
    obtain ⟨a, ha⟩ := qModMk_surjective d (u : QMod d)
    have hmap : qModMk c a = qModMk c 1 := by
      have h1 := congrArg Units.val hu
      have h2 : qModMap hcd (qModMk d a) = 1 := by simpa [ha] using h1
      simpa [qModMap_mk] using h2
    rcases qModMk_eq_iff.1 hmap with ⟨k, hk⟩
    have ha_eq : a = 1 + c * k := by linear_combination hk
    ext x
    have hux : (u : QMod d) * x = x + qModMk d c * (qModMk d k * x) := by
      rw [← ha, ha_eq, map_add, map_one, map_mul, add_mul, one_mul, mul_assoc]
    have hzero : e (qModMk d c * (qModMk d k * x)) = 1 := by
      have h := DFunLike.congr_fun he (qModMk d k * x)
      simpa [AddChar.mulShift_apply] using h
    rw [AddChar.mulShift_apply, hux, AddChar.map_add_eq_mul, hzero, mul_one]
  exact mul_right_cancel₀ hne (by simpa using hmul)

/-- Separability of Gauss sums of primitive characters. -/
lemma kGaussSum_mulShift_of_primitive {d : 𝓞 K7} (hd : d ≠ 0) [Fintype (QMod d)]
    {χ : QChar d} (hprim : qIsPrimitive χ) (a : QMod d) :
    gaussSum χ ((kAddChar d).mulShift a) = χ⁻¹ a * kGaussSum χ := by
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec]
    simpa [kGaussSum] using gaussSum_mulShift_eq χ (kAddChar d) ha.unit
  · rw [MulChar.map_nonunit χ⁻¹ ha, zero_mul]
    by_contra hne
    obtain ⟨α, rfl⟩ := qModMk_surjective d a
    let g := Submodule.IsPrincipal.generator (Ideal.span ({α, d} : Set (𝓞 K7)))
    have hspan : Ideal.span {g} = Ideal.span ({α, d} : Set (𝓞 K7)) :=
      Ideal.span_singleton_generator _
    have hgα : g ∣ α := by
      rw [← Ideal.mem_span_singleton, hspan]
      exact Ideal.subset_span (by simp)
    have hgd : g ∣ d := by
      rw [← Ideal.mem_span_singleton, hspan]
      exact Ideal.subset_span (by simp)
    have hg_mem : g ∈ Ideal.span ({α, d} : Set (𝓞 K7)) := by
      rw [← hspan]; exact Ideal.mem_span_singleton_self g
    obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 hg_mem
    have hg_not_unit : ¬ IsUnit g := by
      intro hgu
      apply ha
      rw [isUnit_qModMk_iff]
      obtain ⟨u, hu⟩ := hgu
      refine ⟨((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * x, ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * y, ?_⟩
      calc ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * x * α + ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * y * d
          = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (x * α + y * d) := by ring
        _ = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (u : 𝓞 K7) := by rw [hxy, hu]
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    obtain ⟨c, hc⟩ := hgd
    have hcd : c ∣ d := ⟨g, by rw [hc, mul_comm]⟩
    have hshift1 : ((kAddChar d).mulShift (qModMk d α)).mulShift (qModMk d c) = 1 := by
      have hcomp : ((kAddChar d).mulShift (qModMk d α)).mulShift (qModMk d c) =
          (kAddChar d).mulShift (qModMk d (α * c)) := by
        ext z
        simp only [AddChar.mulShift_apply, map_mul]
        congr 1; ring
      rw [hcomp, kAddChar_mulShift_eq_one_iff hd]
      obtain ⟨k, hk⟩ := hgα
      exact ⟨k, by rw [hk, hc]; ring⟩
    have hfac : qFactorsThrough χ c := qFactorsThrough_of_gaussSum_ne_zero hd hcd hshift1 hne
    obtain ⟨u, hu⟩ := hprim.2 c hfac
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hd (by rw [hc, mul_zero])
    have hgu : g = (u : 𝓞 K7) := mul_left_cancel₀ hc0 (by rw [mul_comm c g, ← hc, hu])
    exact hg_not_unit (hgu ▸ u.isUnit)

lemma sum_norm_sq_qChar_eq_qTotient {d : 𝓞 K7} (hd : d ≠ 0) [Fintype (QMod d)]
    (χ : QChar d) : ∑ a : QMod d, ‖χ a‖ ^ 2 = (qTotient d : ℝ) := by
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  have h1 : ∀ a : QMod d, ‖χ a‖ ^ 2 = if IsUnit a then (1 : ℝ) else 0 := by
    intro a; rw [norm_qChar_apply hd χ a]; split_ifs <;> norm_num
  simp_rw [h1, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun a : QMod d => IsUnit a)).card =
      Fintype.card (QMod d)ˣ := by
    symm
    refine Finset.card_bij (fun (u : (QMod d)ˣ) _ => (u : QMod d)) ?_ ?_ ?_
    · intro u _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u.isUnit⟩
    · intro u1 _ u2 _ h; exact Units.ext h
    · intro x hx
      exact ⟨(Finset.mem_filter.1 hx).2.unit, Finset.mem_univ _,
        (Finset.mem_filter.1 hx).2.unit_spec⟩
  rw [hcard, card_qMod_units_eq_qTotient hd]

/-- Exact modulus of primitive Gauss sums: `‖kGaussSum χ‖^2 = nrm d`. -/
lemma norm_sq_kGaussSum_of_primitive {d : 𝓞 K7} (hd : d ≠ 0) [Fintype (QMod d)]
    {χ : QChar d} (hprim : qIsPrimitive χ) :
    ‖kGaussSum χ‖ ^ 2 = (nrm d : ℝ) := by
  have hway1 : ∑ a : QMod d, ‖gaussSum χ ((kAddChar d).mulShift a)‖ ^ 2 =
      ‖kGaussSum χ‖ ^ 2 * (qTotient d : ℝ) := by
    have hterm : ∀ a : QMod d, ‖gaussSum χ ((kAddChar d).mulShift a)‖ ^ 2 =
        ‖kGaussSum χ‖ ^ 2 * ‖χ⁻¹ a‖ ^ 2 := by
      intro a
      rw [kGaussSum_mulShift_of_primitive hd hprim a, norm_mul, mul_pow, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_norm_sq_qChar_eq_qTotient hd χ⁻¹]
  have hway2_c : ((∑ a : QMod d, ‖gaussSum χ ((kAddChar d).mulShift a)‖ ^ 2 : ℝ) : ℂ) =
      ((nrm d : ℝ) * (qTotient d : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hnorm_sq : ∀ a : QMod d, ((‖gaussSum χ ((kAddChar d).mulShift a)‖ ^ 2 : ℝ) : ℂ) =
        gaussSum χ ((kAddChar d).mulShift a) *
          starRingEnd ℂ (gaussSum χ ((kAddChar d).mulShift a)) := by
      intro a; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm_sq, gaussSum, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    have hswap :
        ∑ a : QMod d, ∑ x : QMod d, ∑ y : QMod d,
          χ x * (kAddChar d).mulShift a x *
            (starRingEnd ℂ (χ y) * starRingEnd ℂ ((kAddChar d).mulShift a y)) =
        ∑ x : QMod d, ∑ y : QMod d,
          χ x * starRingEnd ℂ (χ y) *
            ∑ a : QMod d, kAddChar d ((x - y) * a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hconj_e : starRingEnd ℂ ((kAddChar d).mulShift a y) = kAddChar d (-(y * a)) := by
        obtain ⟨α, rfl⟩ := qModMk_surjective d a
        obtain ⟨β, rfl⟩ := qModMk_surjective d y
        simp only [AddChar.mulShift_apply, ← map_mul, ← map_neg, kAddChar_mk]
        rw [star_kE, show -(β * α) * kDt d = -(α * β * kDt d) by ring, kLam_neg]
        push_cast
        rw [neg_div]
      have he_mul : (kAddChar d).mulShift a x * starRingEnd ℂ ((kAddChar d).mulShift a y) =
          kAddChar d ((x - y) * a) := by
        rw [hconj_e, AddChar.mulShift_apply, ← AddChar.map_add_eq_mul]
        congr 1; ring
      calc χ x * (kAddChar d).mulShift a x *
            (starRingEnd ℂ (χ y) * starRingEnd ℂ ((kAddChar d).mulShift a y))
          = χ x * starRingEnd ℂ (χ y) *
            ((kAddChar d).mulShift a x * starRingEnd ℂ ((kAddChar d).mulShift a y)) := by ring
        _ = χ x * starRingEnd ℂ (χ y) * kAddChar d ((x - y) * a) := by rw [he_mul]
    rw [hswap]
    have hdiag : ∀ x : QMod d,
        ∑ y : QMod d, χ x * starRingEnd ℂ (χ y) * ∑ a : QMod d, kAddChar d ((x - y) * a) =
        (nrm d : ℂ) * ((‖χ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hinner : ∀ y : QMod d,
          χ x * starRingEnd ℂ (χ y) * ∑ a : QMod d, kAddChar d ((x - y) * a) =
          if y = x then (nrm d : ℂ) * (χ x * starRingEnd ℂ (χ x)) else 0 := by
        intro y
        rw [sum_kAddChar_mul hd (x - y)]
        by_cases hyx : y = x
        · subst hyx; simp [mul_comm]
        · have hne : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyx)
          simp [hyx, hne]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hdiag, ← Finset.mul_sum]
    have hsum := sum_norm_sq_qChar_eq_qTotient hd χ
    have hsum_c : ∑ x : QMod d, ((‖χ x‖ ^ 2 : ℝ) : ℂ) = (qTotient d : ℂ) := by
      rw [← Complex.ofReal_sum, hsum]; rfl
    rw [hsum_c]
    push_cast; rfl
  have hway2 : ∑ a : QMod d, ‖gaussSum χ ((kAddChar d).mulShift a)‖ ^ 2 =
      (nrm d : ℝ) * (qTotient d : ℝ) := by
    exact_mod_cast hway2_c
  have hphi_pos : (0 : ℝ) < (qTotient d : ℝ) := by exact_mod_cast qTotient_pos hd
  have heq : ‖kGaussSum χ‖ ^ 2 * (qTotient d : ℝ) = (nrm d : ℝ) * (qTotient d : ℝ) :=
    hway1.symm.trans hway2
  exact mul_right_cancel₀ hphi_pos.ne' heq

lemma qIsPrimitive_inv {d : 𝓞 K7} {χ : QChar d} (hprim : qIsPrimitive χ) :
    qIsPrimitive χ⁻¹ := by
  refine ⟨hprim.1, fun e he => ?_⟩
  obtain ⟨h, ψ, hψ⟩ := he
  apply hprim.2 e
  refine ⟨h, ψ⁻¹, ?_⟩
  have hmul : qChangeLevel h ψ⁻¹ * qChangeLevel h ψ = 1 := by
    rw [← qChangeLevel_mul, inv_mul_cancel, qChangeLevel_one]
  calc χ = (χ⁻¹)⁻¹ := (inv_inv χ).symm
    _ = (qChangeLevel h ψ)⁻¹ := by rw [hψ]
    _ = qChangeLevel h ψ⁻¹ := (eq_inv_of_mul_eq_one_left hmul).symm

lemma sum_qChar_inv_mul {d : 𝓞 K7} (hd : d ≠ 0) [Fintype (QChar d)] {a : QMod d}
    (ha : IsUnit a) (b : QMod d) :
    ∑ χ : QChar d, χ⁻¹ a * χ b = if b = a then (qTotient d : ℂ) else 0 := by
  have h := sum_qChar_unit_orthog hd ha.unit b
  simp only [IsUnit.unit_spec, star_qChar_apply hd] at h
  exact h

/-- Multiplicative-to-additive conversion for primitive characters mod `d`. -/
lemma sum_primitive_norm_sq_le_additive {d : 𝓞 K7} (hd : d ≠ 0)
    [Fintype (QMod d)] [Fintype (QChar d)]
    (s : Finset (𝓞 K7)) (b : 𝓞 K7 → ℂ) :
    ((nrm d : ℝ) / (qTotient d : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (QChar d)).filter qIsPrimitive,
        ‖∑ n ∈ s, b n * qCharEval χ n‖ ^ 2 ≤
      ∑ a ∈ (Finset.univ : Finset (QMod d)).filter IsUnit,
        ‖∑ n ∈ s, b n * kAddChar d (a * qModMk d n)‖ ^ 2 := by
  let S_add : QMod d → ℂ := fun a => ∑ n ∈ s, b n * kAddChar d (a * qModMk d n)
  have hconv : ∀ χ : QChar d, qIsPrimitive χ →
      kGaussSum χ⁻¹ * ∑ n ∈ s, b n * qCharEval χ n =
      ∑ a : QMod d, χ⁻¹ a * S_add a := by
    intro χ hprim
    have hprim_inv : qIsPrimitive χ⁻¹ := qIsPrimitive_inv hprim
    rw [Finset.mul_sum]
    have hterm : ∀ n ∈ s, kGaussSum χ⁻¹ * (b n * qCharEval χ n) =
        b n * gaussSum χ⁻¹ ((kAddChar d).mulShift (qModMk d n)) := by
      intro n _
      rw [kGaussSum_mulShift_of_primitive hd hprim_inv (qModMk d n), inv_inv]
      unfold qCharEval; ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [gaussSum, Finset.mul_sum, AddChar.mulShift_apply, S_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
    rw [mul_comm (qModMk d n) a]
    ring
  have hparseval_c : ((∑ χ : QChar d, ‖∑ a : QMod d, χ⁻¹ a * S_add a‖ ^ 2 : ℝ) : ℂ) =
      (qTotient d : ℂ) *
        ((∑ a ∈ (Finset.univ : Finset (QMod d)).filter IsUnit, ‖S_add a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum]
    have hnsq : ∀ χ : QChar d, ((‖∑ a : QMod d, χ⁻¹ a * S_add a‖ ^ 2 : ℝ) : ℂ) =
        (∑ a : QMod d, χ⁻¹ a * S_add a) * starRingEnd ℂ (∑ b : QMod d, χ⁻¹ b * S_add b) := by
      intro χ; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnsq, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap1 :
        ∑ a : QMod d, ∑ χ : QChar d, ∑ b : QMod d,
          χ⁻¹ a * S_add a * (starRingEnd ℂ (χ⁻¹ b) * starRingEnd ℂ (S_add b)) =
        ∑ a : QMod d, ∑ b : QMod d,
          S_add a * starRingEnd ℂ (S_add b) * ∑ χ : QChar d, χ⁻¹ a * χ b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [star_qChar_apply hd χ⁻¹ b, inv_inv]
      ring
    rw [hswap1]
    have hinner : ∀ a : QMod d,
        ∑ b : QMod d, S_add a * starRingEnd ℂ (S_add b) * ∑ χ : QChar d, χ⁻¹ a * χ b =
        if IsUnit a then (qTotient d : ℂ) * ((‖S_add a‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro a
      by_cases ha : IsUnit a
      · simp only [ha, ↓reduceIte]
        have hterm : ∀ b : QMod d,
            S_add a * starRingEnd ℂ (S_add b) * ∑ χ : QChar d, χ⁻¹ a * χ b =
            if b = a then (qTotient d : ℂ) * (S_add a * starRingEnd ℂ (S_add a)) else 0 := by
          intro b
          rw [sum_qChar_inv_mul hd ha b]
          by_cases hba : b = a
          · subst hba; simp [mul_comm]
          · simp [hba]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hzero : ∑ χ : QChar d, χ⁻¹ a * χ b = 0 :=
          Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ⁻¹ ha, zero_mul]
        rw [hzero, mul_zero]
    simp only [hinner, ← Finset.sum_filter]
  have hparseval : ∑ χ : QChar d, ‖∑ a : QMod d, χ⁻¹ a * S_add a‖ ^ 2 =
      (qTotient d : ℝ) * ∑ a ∈ (Finset.univ : Finset (QMod d)).filter IsUnit, ‖S_add a‖ ^ 2 := by
    exact_mod_cast hparseval_c
  have hprim_le :
      (nrm d : ℝ) *
        ∑ χ ∈ (Finset.univ : Finset (QChar d)).filter qIsPrimitive,
          ‖∑ n ∈ s, b n * qCharEval χ n‖ ^ 2 ≤
      ∑ χ : QChar d, ‖∑ a : QMod d, χ⁻¹ a * S_add a‖ ^ 2 := by
    rw [Finset.mul_sum]
    have heq_prim :
        ∑ χ ∈ (Finset.univ : Finset (QChar d)).filter qIsPrimitive,
          (nrm d : ℝ) * ‖∑ n ∈ s, b n * qCharEval χ n‖ ^ 2 =
        ∑ χ ∈ (Finset.univ : Finset (QChar d)).filter qIsPrimitive,
          ‖∑ a : QMod d, χ⁻¹ a * S_add a‖ ^ 2 := by
      refine Finset.sum_congr rfl fun χ hχ => ?_
      have hprim := (mem_filter.1 hχ).2
      rw [← hconv χ hprim, norm_mul, mul_pow,
        norm_sq_kGaussSum_of_primitive hd (qIsPrimitive_inv hprim)]
    rw [heq_prim]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => sq_nonneg _
  have hphi_pos : (0 : ℝ) < (qTotient d : ℝ) := by exact_mod_cast qTotient_pos hd
  rw [div_mul_eq_mul_div, div_le_iff₀ hphi_pos, mul_comm _ (qTotient d : ℝ), ← hparseval]
  exact hprim_le

end Shanks7
