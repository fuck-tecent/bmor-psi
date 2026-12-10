import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Common
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.IncompleteKloosterman

open Finset BigOperators
open scoped ComplexConjugate

namespace SwitchSqrt

/-- Complex conjugation of eC(t) = exp(2 * pi * i * t). -/
lemma conj_eC (t : ℝ) : conj (eC t) = eC (-t) := star_eC t

/-- Lipschitz bound for eC: ||eC y - eC x|| <= 2 * pi * |y - x|. -/
lemma norm_eC_sub_le (x y : ℝ) : ‖eC y - eC x‖ ≤ 2 * Real.pi * |y - x| := by
  have h1 : eC y - eC x = eC x * (eC (y - x) - 1) := by
    rw [mul_sub, mul_one, ← eC_add]; congr 2; ring
  rw [h1, norm_mul, norm_eC, one_mul, norm_sub_rev]
  have hu : ‖(1 : ℂ) - eC (y - x)‖ = 2 * |Real.sin (Real.pi * (y - x))| := by
    -- Direct complex exponential identity: 1 - exp(2 i t) = exp(i t) * (-2 i sin t).
    set t : ℝ := Real.pi * (y - x)
    have hexp : (1 : ℂ) - eC (y - x) =
        Complex.exp ((t : ℂ) * Complex.I) *
          (Complex.exp ((-(t : ℝ) : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)) := by
      unfold eC
      rw [mul_sub (Complex.exp ((t : ℂ) * Complex.I)), ← Complex.exp_add, ← Complex.exp_add]
      have ha : ((t : ℂ) * Complex.I + ((-(t : ℝ) : ℂ) * Complex.I)) = 0 := by ring
      have hb : ((t : ℂ) * Complex.I + (t : ℂ) * Complex.I) =
          (((2 * Real.pi * (y - x) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [t]; push_cast; ring
      rw [ha, hb, Complex.exp_zero]
    rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : Complex.exp ((-(t : ℝ) : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) =
        (-2 : ℂ) * Complex.I * (Real.sin t : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hsin, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hu]
  have hsin_le : |Real.sin (Real.pi * (y - x))| ≤ |Real.pi * (y - x)| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin_le
  linarith

/-- Kloosterman phase e(A * x^{-1}_q / q), defined as 0 when q = 0. -/
noncomputable def kloosPhase (A : ℤ) (x q : ℕ) : ℂ :=
  if hq : q = 0 then 0
  else
    let _ : NeZero q := ⟨hq⟩
    eC (((A : ℝ) * (((x : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))

/-- Coprime-filtered Kloosterman phase: kloosPhase A x q if Coprime x q, else 0. -/
noncomputable def kloosPhaseCop (A : ℤ) (x q : ℕ) : ℂ :=
  if Nat.Coprime x q then kloosPhase A x q else 0

lemma norm_kloosPhase_le (A : ℤ) (x q : ℕ) : ‖kloosPhase A x q‖ ≤ 1 := by
  unfold kloosPhase
  split_ifs
  · simp
  · rw [norm_eC]

lemma norm_kloosPhaseCop_le (A : ℤ) (x q : ℕ) : ‖kloosPhaseCop A x q‖ ≤ 1 := by
  unfold kloosPhaseCop
  split_ifs
  · exact norm_kloosPhase_le A x q
  · simp

lemma kloosPhase_eq_eC {A : ℤ} {x q : ℕ} [NeZero q] :
    kloosPhase A x q = eC (((A : ℝ) * (((x : ZMod q)⁻¹).val : ℝ)) / (q : ℝ)) := by
  unfold kloosPhase
  simp [NeZero.ne q]

/-- Reciprocity for kloosPhase: for coprime positive q1, q2,
kloosPhase A q2 q1 = kloosPhase (-A) q1 q2 * eC (A / (q1 * q2)). -/
lemma kloosPhase_reciprocity {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (A : ℤ) :
    kloosPhase A q₂ q₁ = kloosPhase (-A) q₁ q₂ * eC ((A : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) := by
  have h1 : q₁ ≠ 0 := by omega
  have h2 : q₂ ≠ 0 := by omega
  let : NeZero q₁ := ⟨h1⟩
  let : NeZero q₂ := ⟨h2⟩
  rw [kloosPhase_eq_eC, kloosPhase_eq_eC]
  have hbez := bezout_reciprocity_eC hq₂ hq₁ hcop.symm A
  simpa [Int.cast_neg, mul_comm (q₂ : ℝ) (q₁ : ℝ)] using hbez

/-- CRT combination of two coprime Kloosterman phases on denominators m1*m2 and m1*m2':
kloosPhaseCop (2 h1 k) q2 (m1*m2) * conj (kloosPhaseCop (2 h2 k) q2 (m1*m2'))
= kloosPhaseCop (2 k (h1 u' - h2 u)) q2 q0, where g = gcd(m2, m2'), u = m2/g, u' = m2'/g, q0 = m1*g*u*u'. -/
lemma kloosPhaseCop_mul_conj_crt {m₁ m₂ m₂' q₂ : ℕ} {h₁ h₂ k : ℤ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm₂' : 1 ≤ m₂') :
    let g := Nat.gcd m₂ m₂'
    let u := m₂ / g
    let u' := m₂' / g
    let q₀ := m₁ * g * u * u'
    kloosPhaseCop (2 * h₁ * k) q₂ (m₁ * m₂) * conj (kloosPhaseCop (2 * h₂ * k) q₂ (m₁ * m₂')) =
      kloosPhaseCop (2 * k * (h₁ * (u' : ℤ) - h₂ * (u : ℤ))) q₂ q₀ := by
  intro g u u' q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m₂' (by omega)
  have hg_dvd1 : g ∣ m₂ := Nat.gcd_dvd_left m₂ m₂'
  have hg_dvd2 : g ∣ m₂' := Nat.gcd_dvd_right m₂ m₂'
  have hm2_eq : g * u = m₂ := Nat.mul_div_cancel' hg_dvd1
  have hm2'_eq : g * u' = m₂' := Nat.mul_div_cancel' hg_dvd2
  have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd1) hg_pos
  have hu'_pos : 0 < u' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd2) hg_pos
  have hq0_eq1 : q₀ = (m₁ * m₂) * u' := by
    dsimp only [q₀]; rw [← hm2_eq]; ring
  have hq0_eq2 : q₀ = (m₁ * m₂') * u := by
    dsimp only [q₀]; rw [← hm2'_eq]; ring
  have hq0_pos : 0 < q₀ := by rw [hq0_eq1]; positivity
  have hcop_iff : (Nat.Coprime q₂ (m₁ * m₂) ∧ Nat.Coprime q₂ (m₁ * m₂')) ↔ Nat.Coprime q₂ q₀ := by
    constructor
    · rintro ⟨hc1, hc2⟩
      have hmul : Nat.Coprime q₂ ((m₁ * m₂) * (m₁ * m₂')) := hc1.mul_right hc2
      have hdvd : q₀ ∣ (m₁ * m₂) * (m₁ * m₂') := by
        refine ⟨m₁ * g, ?_⟩
        rw [hq0_eq1, ← hm2'_eq]; ring
      exact hmul.coprime_dvd_right hdvd
    · intro hc0
      exact ⟨hc0.coprime_dvd_right ⟨u', hq0_eq1⟩, hc0.coprime_dvd_right ⟨u, hq0_eq2⟩⟩
  unfold kloosPhaseCop
  by_cases hc : Nat.Coprime q₂ q₀
  · obtain ⟨hc1, hc2⟩ := hcop_iff.mpr hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc1),
      ite_eq_left_of_eq_true _ _ (eq_true hc2)]
    have hne1 : m₁ * m₂ ≠ 0 := by positivity
    have hne2 : m₁ * m₂' ≠ 0 := by positivity
    have hne0 : q₀ ≠ 0 := hq0_pos.ne'
    let : NeZero (m₁ * m₂) := ⟨hne1⟩
    let : NeZero (m₁ * m₂') := ⟨hne2⟩
    let : NeZero q₀ := ⟨hne0⟩
    rw [kloosPhase_eq_eC, kloosPhase_eq_eC, kloosPhase_eq_eC, conj_eC, ← eC_add]
    set x₀ : ℕ := ((q₂ : ZMod q₀)⁻¹).val
    set x₁ : ℕ := ((q₂ : ZMod (m₁ * m₂))⁻¹).val
    set x₂ : ℕ := ((q₂ : ZMod (m₁ * m₂'))⁻¹).val
    have hx0_mod : ((q₂ * x₀ : ℕ) : ZMod q₀) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime q₂ q₀).mpr hc)
    have hdiv1 : ((m₁ * m₂ : ℕ) : ℤ) ∣ ((x₁ : ℤ) - (x₀ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hu1 : IsUnit (q₂ : ZMod (m₁ * m₂)) := (ZMod.isUnit_iff_coprime q₂ (m₁ * m₂)).mpr hc1
      have h1 : (q₂ : ZMod (m₁ * m₂)) * (x₁ : ZMod (m₁ * m₂)) = 1 := by
        rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ hu1
      have h0 : (q₂ : ZMod (m₁ * m₂)) * (x₀ : ZMod (m₁ * m₂)) = 1 := by
        have hdvd0 : (q₀ : ℤ) ∣ ((q₂ : ℤ) * (x₀ : ℤ) - 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have : (q₂ : ZMod q₀) * (x₀ : ZMod q₀) = 1 := by simpa [Nat.cast_mul] using hx0_mod
          rw [this, sub_self]
        have hdvd1 : ((m₁ * m₂ : ℕ) : ℤ) ∣ ((q₂ : ℤ) * (x₀ : ℤ) - 1) :=
          (Int.ofNat_dvd.mpr ⟨u', hq0_eq1⟩).trans hdvd0
        have hz : (((q₂ : ℤ) * (x₀ : ℤ) - 1 : ℤ) : ZMod (m₁ * m₂)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd1
        push_cast at hz
        exact sub_eq_zero.mp hz
      have heq : (x₁ : ZMod (m₁ * m₂)) = (x₀ : ZMod (m₁ * m₂)) :=
        hu1.mul_left_cancel (h1.trans h0.symm)
      rw [heq, sub_self]
    have hdiv2 : ((m₁ * m₂' : ℕ) : ℤ) ∣ ((x₂ : ℤ) - (x₀ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hu2 : IsUnit (q₂ : ZMod (m₁ * m₂')) := (ZMod.isUnit_iff_coprime q₂ (m₁ * m₂')).mpr hc2
      have h2 : (q₂ : ZMod (m₁ * m₂')) * (x₂ : ZMod (m₁ * m₂')) = 1 := by
        rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ hu2
      have h0 : (q₂ : ZMod (m₁ * m₂')) * (x₀ : ZMod (m₁ * m₂')) = 1 := by
        have hdvd0 : (q₀ : ℤ) ∣ ((q₂ : ℤ) * (x₀ : ℤ) - 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have : (q₂ : ZMod q₀) * (x₀ : ZMod q₀) = 1 := by simpa [Nat.cast_mul] using hx0_mod
          rw [this, sub_self]
        have hdvd2 : ((m₁ * m₂' : ℕ) : ℤ) ∣ ((q₂ : ℤ) * (x₀ : ℤ) - 1) :=
          (Int.ofNat_dvd.mpr ⟨u, hq0_eq2⟩).trans hdvd0
        have hz : (((q₂ : ℤ) * (x₀ : ℤ) - 1 : ℤ) : ZMod (m₁ * m₂')) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd2
        push_cast at hz
        exact sub_eq_zero.mp hz
      have heq : (x₂ : ZMod (m₁ * m₂')) = (x₀ : ZMod (m₁ * m₂')) :=
        hu2.mul_left_cancel (h2.trans h0.symm)
      rw [heq, sub_self]
    obtain ⟨c₁, hc1_eq⟩ := hdiv1
    obtain ⟨c₂, hc2_eq⟩ := hdiv2
    apply eC_eq_of_int_sub (k := (2 * h₁ * k) * c₁ - (2 * h₂ * k) * c₂)
    have hq1R : ((m₁ * m₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hne1
    have hq2R : ((m₁ * m₂' : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hne2
    have hq0R : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hne0
    have hq0_1R : (q₀ : ℝ) = ((m₁ * m₂ : ℕ) : ℝ) * (u' : ℝ) := by exact_mod_cast hq0_eq1
    have hq0_2R : (q₀ : ℝ) = ((m₁ * m₂' : ℕ) : ℝ) * (u : ℝ) := by exact_mod_cast hq0_eq2
    have hc1R : (x₁ : ℝ) - (x₀ : ℝ) = ((m₁ * m₂ : ℕ) : ℝ) * (c₁ : ℝ) := by exact_mod_cast hc1_eq
    have hc2R : (x₂ : ℝ) - (x₀ : ℝ) = ((m₁ * m₂' : ℕ) : ℝ) * (c₂ : ℝ) := by exact_mod_cast hc2_eq
    have hu'R : (u' : ℝ) ≠ 0 := by exact_mod_cast hu'_pos.ne'
    have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu_pos.ne'
    have h1 : (((2 * h₁ * k : ℤ) : ℝ) * (x₁ : ℝ)) / ((m₁ * m₂ : ℕ) : ℝ) =
        (((2 * h₁ * k : ℤ) : ℝ) * (x₀ : ℝ) * (u' : ℝ)) / (q₀ : ℝ) + ((2 * h₁ * k : ℤ) : ℝ) * (c₁ : ℝ) := by
      rw [hq0_1R]
      field_simp [hq1R, hu'R]
      linear_combination ((2 * h₁ * k : ℤ) : ℝ) * hc1R
    have h2 : (((2 * h₂ * k : ℤ) : ℝ) * (x₂ : ℝ)) / ((m₁ * m₂' : ℕ) : ℝ) =
        (((2 * h₂ * k : ℤ) : ℝ) * (x₀ : ℝ) * (u : ℝ)) / (q₀ : ℝ) + ((2 * h₂ * k : ℤ) : ℝ) * (c₂ : ℝ) := by
      rw [hq0_2R]
      field_simp [hq2R, huR]
      linear_combination ((2 * h₂ * k : ℤ) : ℝ) * hc2R
    rw [h1, h2]
    push_cast
    field_simp [hq0R]
    ring
  · have hnot : ¬ (Nat.Coprime q₂ (m₁ * m₂) ∧ Nat.Coprime q₂ (m₁ * m₂')) :=
      fun h => hc (hcop_iff.mp h)
    rw [not_and_or] at hnot
    simp only [hc, ↓reduceIte]
    rcases hnot with h1 | h2
    · simp [h1]
    · simp [h2]

/-- General complex Abel summation bound on Finset.range L. -/
lemma abel_range_norm_le (L : ℕ) (f w : ℕ → ℂ) {M : ℝ} (_hM : 0 ≤ M)
    (hpref : ∀ j : ℕ, j ≤ L → ‖∑ t ∈ Finset.range j, f t‖ ≤ M) :
    ‖∑ t ∈ Finset.range L, w t * f t‖ ≤
      (if L = 0 then 0 else ‖w (L - 1)‖ + ∑ t ∈ Finset.range (L - 1), ‖w (t + 1) - w t‖) * M := by
  cases L with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    let S (j : ℕ) : ℂ := ∑ t ∈ Finset.range j, f t
    have hid : ∀ m : ℕ, ∑ t ∈ Finset.range (m + 1), w t * f t =
        w m * S (m + 1) - ∑ t ∈ Finset.range m, (w (t + 1) - w t) * S (t + 1) := by
      intro m
      induction m with
      | zero => simp [S]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hS : S (k + 2) = S (k + 1) + f (k + 1) := Finset.sum_range_succ f (k + 1)
        rw [hS]
        ring
    rw [hid n]
    calc ‖w n * S (n + 1) - ∑ t ∈ Finset.range n, (w (t + 1) - w t) * S (t + 1)‖
        ≤ ‖w n * S (n + 1)‖ + ‖∑ t ∈ Finset.range n, (w (t + 1) - w t) * S (t + 1)‖ := norm_sub_le _ _
      _ ≤ ‖w n‖ * M + ∑ t ∈ Finset.range n, ‖w (t + 1) - w t‖ * M := by
          apply add_le_add
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hpref (n + 1) le_rfl) (norm_nonneg _)
          · refine (norm_sum_le _ _).trans ?_
            apply Finset.sum_le_sum
            intro t ht
            rw [norm_mul]
            have ht_lt : t < n := Finset.mem_range.mp ht
            exact mul_le_mul_of_nonneg_left (hpref (t + 1) (by omega)) (norm_nonneg _)
      _ = (‖w n‖ + ∑ t ∈ Finset.range n, ‖w (t + 1) - w t‖) * M := by
          rw [← Finset.sum_mul]; ring

/-- Parametrize (Ioc A B).filter (fun n => n % k = b0) as the image of Finset.range L under t ↦ k*t + b1. -/
def apStart (A k b₀ : ℕ) : ℕ := A + 1 + (b₀ + k - (A + 1) % k) % k

def apLen (A B k b₀ : ℕ) : ℕ :=
  let b₁ := apStart A k b₀
  if B < b₁ then 0 else (B - b₁) / k + 1

lemma apStart_gt (A k b₀ : ℕ) : A < apStart A k b₀ := by
  unfold apStart; omega

lemma apStart_mod {A k b₀ : ℕ} (hk : 1 ≤ k) (hb₀ : b₀ < k) : apStart A k b₀ % k = b₀ := by
  unfold apStart
  have hlt : (A + 1) % k < k := Nat.mod_lt (A + 1) (by omega)
  have h1 : (A + 1 + (b₀ + k - (A + 1) % k) % k) % k =
      ((A + 1) % k + (b₀ + k - (A + 1) % k)) % k := by
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [h1]
  have h2 : (A + 1) % k + (b₀ + k - (A + 1) % k) = b₀ + k := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb₀]

lemma apLen_le (A B k b₀ : ℕ) (_hk : 1 ≤ k) : apLen A B k b₀ ≤ (B - A) / k + 1 := by
  dsimp only [apLen]
  split_ifs with h
  · exact Nat.zero_le _
  · have hgt := apStart_gt A k b₀
    have hsub : B - apStart A k b₀ ≤ B - A := by omega
    have := Nat.div_le_div_right (c := k) hsub
    omega

lemma filter_Ioc_mod_eq_image_range (A B k b₀ : ℕ) (hk : 1 ≤ k) (hb₀ : b₀ < k) :
    (Finset.Ioc A B).filter (fun n => n % k = b₀) =
      (Finset.range (apLen A B k b₀)).image (fun t => k * t + apStart A k b₀) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
  set b₁ := apStart A k b₀
  have hb1_gt : A < b₁ := apStart_gt A k b₀
  have hb1_mod : b₁ % k = b₀ := apStart_mod hk hb₀
  have hb1_le : b₁ ≤ A + k := by
    dsimp only [b₁, apStart]
    have := Nat.mod_lt (b₀ + k - (A + 1) % k) (by omega : 0 < k)
    omega
  constructor
  · rintro ⟨⟨hAn, hnB⟩, hmod⟩
    have hge : b₁ ≤ n := by
      by_contra hlt
      have h1 : n < b₁ := lt_of_not_ge hlt
      have hdiff : b₁ - n < k := by omega
      have hdiv : k ∣ (b₁ - n) := by
        have h1' : n % k = b₁ % k := hmod.trans hb1_mod.symm
        have hsub : (b₁ - n) % k = 0 := by
          have := Nat.div_add_mod b₁ k
          have := Nat.div_add_mod n k
          have hq : n / k ≤ b₁ / k := Nat.div_le_div_right (by omega)
          have heq : b₁ - n = k * (b₁ / k - n / k) := by
            rw [Nat.mul_sub_left_distrib]; omega
          rw [heq, Nat.mul_mod_right]
        exact Nat.dvd_of_mod_eq_zero hsub
      have hpos : 0 < b₁ - n := by omega
      have := Nat.le_of_dvd hpos hdiv
      omega
    have hB_ge : ¬ B < b₁ := by omega
    refine ⟨(n - b₁) / k, ?_, ?_⟩
    · change (n - b₁) / k < if B < b₁ then 0 else (B - b₁) / k + 1
      simp only [hB_ge, ↓reduceIte]
      have hle : (n - b₁) / k ≤ (B - b₁) / k := Nat.div_le_div_right (by omega)
      omega
    · have hsub : (n - b₁) % k = 0 := by
        have h1' : b₁ % k = n % k := hb1_mod.trans hmod.symm
        have := Nat.div_add_mod b₁ k
        have := Nat.div_add_mod n k
        have hq : b₁ / k ≤ n / k := Nat.div_le_div_right hge
        have heq : n - b₁ = k * (n / k - b₁ / k) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [heq, Nat.mul_mod_right]
      have hdm := Nat.div_add_mod (n - b₁) k
      omega
  · rintro ⟨t, ht, rfl⟩
    change t < if B < b₁ then 0 else (B - b₁) / k + 1 at ht
    by_cases hB : B < b₁
    · simp only [hB, ↓reduceIte] at ht; omega
    · simp only [hB, ↓reduceIte] at ht
      have hkt : k * t ≤ B - b₁ := by
        have ht1 : t ≤ (B - b₁) / k := by omega
        exact (Nat.mul_le_mul_left k ht1).trans (Nat.mul_div_le (B - b₁) k)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.mul_add_mod, hb1_mod]

lemma ap_map_inj {k b₁ : ℕ} (hk : 1 ≤ k) : Function.Injective (fun t : ℕ => k * t + b₁) := by
  intro t₁ t₂ h
  dsimp only at h
  have : k * t₁ = k * t₂ := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

/-- Vaughan Type I coefficient a1(m1) = sum_{d | m1, d <= U, m1/d <= V} mu(d) * Lambda(m1/d). -/
noncomputable def vaughanA1 (U V m₁ : ℕ) : ℝ :=
  ∑ d ∈ m₁.divisors,
    if d ≤ U ∧ m₁ / d ≤ V then
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (m₁ / d)
    else 0

/-- Vaughan Type II coefficient b2(b) = - sum_{d | b, d <= U} mu(d). -/
noncomputable def vaughanB2 (U b : ℕ) : ℝ :=
  - ∑ d ∈ b.divisors, if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0

lemma abs_vaughanA1_le (U V m₁ : ℕ) (_hm₁ : 1 ≤ m₁) : |vaughanA1 U V m₁| ≤ Real.log (m₁ : ℝ) := by
  unfold vaughanA1
  calc |∑ d ∈ m₁.divisors,
          if d ≤ U ∧ m₁ / d ≤ V then
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (m₁ / d)
          else 0|
      ≤ ∑ d ∈ m₁.divisors,
          |if d ≤ U ∧ m₁ / d ≤ V then
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (m₁ / d)
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ m₁.divisors, ArithmeticFunction.vonMangoldt (m₁ / d) := by
        apply Finset.sum_le_sum
        intro d _
        split_ifs
        · rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hmu
        · rw [abs_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ d ∈ m₁.divisors, ArithmeticFunction.vonMangoldt d := by
        rw [Nat.sum_div_divisors]
    _ = Real.log (m₁ : ℝ) := ArithmeticFunction.vonMangoldt_sum

lemma abs_vaughanB2_le (U b : ℕ) : |vaughanB2 U b| ≤ ((Nat.divisors b).card : ℝ) := by
  unfold vaughanB2
  rw [abs_neg]
  calc |∑ d ∈ b.divisors, if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0|
      ≤ ∑ d ∈ b.divisors, |if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ b.divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        split_ifs
        · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        · norm_num
    _ = ((Nat.divisors b).card : ℝ) := by simp

/-- Exact Vaughan's identity for n > V (1 <= U, 1 <= V). -/
theorem vaughan_identity {U V n : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hn : V < n) :
    ArithmeticFunction.vonMangoldt n =
      -(∑ d ∈ n.divisors, if d ≤ U * V then vaughanA1 U V d else 0) +
      (∑ d ∈ n.divisors, if d ≤ U then (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) else 0) +
      (∑ d ∈ n.divisors, if V < d ∧ U < n / d then ArithmeticFunction.vonMangoldt d * vaughanB2 U (n / d) else 0) := by
  have hn0 : n ≠ 0 := by omega
  let M : ArithmeticFunction ℝ :=
    ⟨fun k => if k ≤ U then (ArithmeticFunction.moebius k : ℝ) else 0, by simp⟩
  let G : ArithmeticFunction ℝ :=
    ⟨fun k => if k ≤ V then ArithmeticFunction.vonMangoldt k else 0, by simp⟩
  let Z : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let L : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
  let logF : ArithmeticFunction ℝ := ArithmeticFunction.log
  have hLZ : L * Z = logF := by
    ext k
    simp only [L, Z, logF, ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · have h1 : ∑ x ∈ k.divisorsAntidiagonal,
          ArithmeticFunction.vonMangoldt x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2 =
          ∑ x ∈ k.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.1 := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx2 : x.2 ≠ 0 := by
          have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1
          intro hz; rw [hz, mul_zero] at hm; exact hk hm.symm
        simp [ArithmeticFunction.zeta_apply, hx2]
      rw [h1, Nat.sum_divisorsAntidiagonal (fun a _ => ArithmeticFunction.vonMangoldt a),
        ArithmeticFunction.vonMangoldt_sum]
  have halg : L = G - (G * M) * Z + M * logF + (L - G) * (1 - M * Z) := by
    rw [← hLZ]; ring
  have hval := congrArg (fun f : ArithmeticFunction ℝ => f n) halg
  have hGn : G n = 0 := by
    change (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) = 0
    simp [show ¬ n ≤ V by omega]
  have hterm1 : ((G * M) * Z) n = ∑ d ∈ n.divisors, if d ≤ U * V then vaughanA1 U V d else 0 := by
    rw [ArithmeticFunction.mul_apply]
    have h1 : ∑ x ∈ n.divisorsAntidiagonal, (G * M) x.1 * Z x.2 =
        ∑ d ∈ n.divisors, (G * M) d := by
      have hstep : ∑ x ∈ n.divisorsAntidiagonal, (G * M) x.1 * Z x.2 =
          ∑ x ∈ n.divisorsAntidiagonal, (G * M) x.1 := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx2 : x.2 ≠ 0 := by
          have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1
          intro hz; rw [hz, mul_zero] at hm; exact hn0 hm.symm
        simp [Z, ArithmeticFunction.zeta_apply, hx2]
      rw [hstep, Nat.sum_divisorsAntidiagonal (fun a _ => (G * M) a)]
    rw [h1]
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : m ≠ 0 := (Nat.mem_divisors.mp hm).2 |> fun _ =>
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hm).1 (by omega)).ne'
    have hGM : (G * M) m = vaughanA1 U V m := by
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => G a * M b)]
      unfold vaughanA1
      apply Finset.sum_congr rfl
      intro d _
      change (if m / d ≤ V then ArithmeticFunction.vonMangoldt (m / d) else 0) *
        (if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0) = _
      by_cases h1 : d ≤ U <;> by_cases h2 : m / d ≤ V <;> simp [h1, h2, mul_comm]
    rw [hGM]
    by_cases hle : m ≤ U * V
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      unfold vaughanA1
      apply Finset.sum_eq_zero
      intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hnot : ¬ (d ≤ U ∧ m / d ≤ V) := by
        rintro ⟨h1, h2⟩
        have hmul : d * (m / d) ≤ U * V := Nat.mul_le_mul h1 h2
        rw [Nat.mul_div_cancel' hdvd] at hmul
        exact hle hmul
      simp [hnot]
  have hterm2 : (M * logF) n =
      ∑ d ∈ n.divisors, if d ≤ U then (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) else 0 := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => M a * logF b)]
    apply Finset.sum_congr rfl
    intro d _
    change (if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0) * Real.log ((n / d : ℕ) : ℝ) = _
    split_ifs <;> simp
  have hterm3 : ((L - G) * (1 - M * Z)) n =
      ∑ d ∈ n.divisors, if V < d ∧ U < n / d then ArithmeticFunction.vonMangoldt d * vaughanB2 U (n / d) else 0 := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => (L - G) a * (1 - M * Z) b)]
    apply Finset.sum_congr rfl
    intro d hd
    have hLG : (L - G) d = if V < d then ArithmeticFunction.vonMangoldt d else 0 := by
      change ArithmeticFunction.vonMangoldt d - (if d ≤ V then ArithmeticFunction.vonMangoldt d else 0) = _
      by_cases h : V < d
      · simp [h, show ¬ d ≤ V by omega]
      · simp [h, show d ≤ V by omega]
    have hb_pos : 0 < n / d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1)
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega))
    have hMZ : (1 - M * Z) (n / d) = if U < n / d then vaughanB2 U (n / d) else 0 := by
      set b := n / d
      have hb0 : b ≠ 0 := hb_pos.ne'
      have hMZb : (M * Z) b = ∑ e ∈ b.divisors, if e ≤ U then (ArithmeticFunction.moebius e : ℝ) else 0 := by
        rw [ArithmeticFunction.mul_apply]
        have hstep : ∑ x ∈ b.divisorsAntidiagonal, M x.1 * Z x.2 = ∑ x ∈ b.divisorsAntidiagonal, M x.1 := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx2 : x.2 ≠ 0 := by
            have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1
            intro hz; rw [hz, mul_zero] at hm; exact hb0 hm.symm
          simp [Z, ArithmeticFunction.zeta_apply, hx2]
        rw [hstep, Nat.sum_divisorsAntidiagonal (fun a _ => M a)]
        rfl
      change (if b = 1 then (1 : ℝ) else 0) - (M * Z) b = _
      rw [hMZb]
      by_cases hbU : U < b
      · have hbne1 : b ≠ 1 := by omega
        simp only [hbne1, ↓reduceIte, hbU, zero_sub]
        rfl
      · simp only [hbU, ↓reduceIte]
        have hleU : b ≤ U := by omega
        have hall : (∑ e ∈ b.divisors, if e ≤ U then (ArithmeticFunction.moebius e : ℝ) else 0) =
            ∑ e ∈ b.divisors, (ArithmeticFunction.moebius e : ℝ) := by
          apply Finset.sum_congr rfl
          intro e he
          have he_le : e ≤ U := (Nat.le_of_dvd hb_pos (Nat.mem_divisors.mp he).1).trans hleU
          simp [he_le]
        rw [hall]
        have hmob_sum : (∑ e ∈ b.divisors, (ArithmeticFunction.moebius e : ℤ)) = if b = 1 then 1 else 0 := by
          have hm := congrArg (fun f : ArithmeticFunction ℤ => f b) ArithmeticFunction.moebius_mul_coe_zeta
          simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hm
          have hs : ∑ x ∈ b.divisorsAntidiagonal,
              ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
              ∑ d ∈ b.divisors, ArithmeticFunction.moebius d := by
            have h1' : ∑ x ∈ b.divisorsAntidiagonal,
                ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
                ∑ x ∈ b.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
              apply Finset.sum_congr rfl; intro x hx
              have hx2 : x.2 ≠ 0 := by
                have h := (Nat.mem_divisorsAntidiagonal.mp hx).1
                intro hz; rw [hz, mul_zero] at h; exact hb0 h.symm
              simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
            rw [h1', Nat.sum_divisorsAntidiagonal (fun a _ => ArithmeticFunction.moebius a)]
          rwa [hs] at hm
        have hmobR : (∑ e ∈ b.divisors, (ArithmeticFunction.moebius e : ℝ)) = if b = 1 then 1 else 0 := by
          have h1 : ((∑ e ∈ b.divisors, (ArithmeticFunction.moebius e : ℤ) : ℤ) : ℝ) =
              ((if b = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hmob_sum
          push_cast at h1
          by_cases hb1 : b = 1
          · simp only [hb1, ↓reduceIte] at h1 ⊢; exact h1
          · simp only [hb1, ↓reduceIte] at h1 ⊢; exact h1
        rw [hmobR, sub_self]
    rw [hLG, hMZ]
    by_cases h1 : V < d <;> by_cases h2 : U < n / d <;> simp [h1, h2]
  change L n = (G n - ((G * M) * Z) n) + (M * logF) n + ((L - G) * (1 - M * Z)) n at hval
  rw [hGn, hterm1, hterm2, hterm3] at hval
  linarith

/-- Prime-power difference bound: sum_{n <= B, not prime} Lambda(n) / log(n) <= 4 * sqrt(B) * log(B). -/
lemma prime_power_not_prime_sum_le (B : ℕ) (hB : 2 ≤ B) :
    ∑ n ∈ (Finset.Ioc 0 B).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤
      4 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_two_gt_d9
    linarith
  have h1 : ∑ n ∈ (Finset.Ioc 0 B).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤
      2 * ∑ n ∈ (Finset.Ioc 0 B).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    by_cases hn1 : n ≤ 1
    · have hpos : 0 < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      have : n = 1 := by omega
      subst this
      simp [ArithmeticFunction.vonMangoldt_apply_one]
    · have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hlog_le : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
        hlog2_ge.trans (Real.log_le_log (by norm_num) h2n)
      have hinv : (Real.log (n : ℝ))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      rw [div_eq_mul_inv, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hinv ArithmeticFunction.vonMangoldt_nonneg
  have h2 : ∑ n ∈ (Finset.Ioc 0 B).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n =
      Chebyshev.psi (B : ℝ) - Chebyshev.theta (B : ℝ) := by
    simpa only [Nat.floor_natCast] using (Chebyshev.psi_sub_theta_eq_sum_not_prime (B : ℝ)).symm
  have h3 : Chebyshev.psi (B : ℝ) - Chebyshev.theta (B : ℝ) ≤
      2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) :=
    Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ B by omega))
  linarith

/-- Vaughan Type I trilinear sum bound via Bezout reciprocity to prime q2, complex Abel summation
along the arithmetic progression m2, and incomplete_kloosterman_ap_bound mod prime q2. -/
theorem trilinear_typeI_bound
    (k : ℤ) (b₀ A₁ B₁ A₂ B₂ D H M₁ : ℕ) (θ₁ Amax Wmax : ℝ)
    (γ : ℤ → ℂ) (c a : ℕ → ℂ) (w : ℕ → ℝ)
    (hk : 1 ≤ k.natAbs) (hb₀ : b₀ < k.natAbs) (hcop_b₀ : Nat.Coprime b₀ k.natAbs)
    (hAB₁ : A₁ < B₁) (hAB₂ : A₂ < B₂) (hB1_lt : B₁ < 2 * A₂)
    (hdisj : Disjoint (Finset.Ioc A₁ B₁) (Finset.Ioc A₂ B₂))
    (hlen₁ : B₁ - A₁ ≤ k.natAbs * D) (hlen₂ : B₂ - A₂ ≤ k.natAbs * D)
    (hD : 1 ≤ D) (hH : 1 ≤ H) (hM₁ : 1 ≤ M₁)
    (hM1_lt : M₁ < A₂) (hk_lt : k.natAbs < A₂) (h2Hk_lt : 2 * H * k.natAbs < A₂)
    (hA1_ge : 2 ≤ A₁) (hA2_ge : 2 ≤ A₂) (hD_le : D ≤ A₂)
    (hvar_small : (H : ℝ) * (k.natAbs : ℝ) ^ 2 * (D : ℝ) ≤ (A₁ : ℝ) ^ 2 * (A₂ : ℝ))
    (hAmax : 0 ≤ Amax) (hWmax : 0 ≤ Wmax)
    (hγ : ∀ h : ℤ, ‖γ h‖ ≤ 1) (hc : ∀ q₂ : ℕ, ‖c q₂‖ ≤ 1)
    (ha : ∀ m₁ ∈ Finset.Icc 1 M₁, ‖a m₁‖ ≤ Amax)
    (hw_nn : ∀ n : ℕ, 0 ≤ w n) (hw_le : ∀ n ∈ Finset.Icc 1 B₁, w n ≤ Wmax)
    (hw_mono : ∀ n₁ n₂ : ℕ, 1 ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ B₁ → w n₁ ≤ w n₂) :
    ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
      γ h *
      ∑ m₁ ∈ Finset.Icc 1 M₁,
        a m₁ *
        ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % k.natAbs = b₀),
          (w m₂ : ℂ) * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
          ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
            c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂)‖ ≤
      4000 * Amax * Wmax * (H : ℝ) * (D : ℝ) * (M₁ : ℝ) *
        Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by
  let Hset : Finset ℤ := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
  let Q2set : Finset ℕ := (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀)
  let kabs : ℕ := k.natAbs
  -- Inner bound for fixed h in Hset, m1 in Icc 1 M1, q2 in Q2set:
  have hinner : ∀ h ∈ Hset, ∀ m₁ ∈ Finset.Icc 1 M₁, ∀ q₂ ∈ Q2set,
      ‖∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
        (w m₂ : ℂ) * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) * kloosPhase (2 * h * k) q₂ (m₁ * m₂)‖ ≤
        450 * Wmax * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by
    intro h hh m₁ hm₁ q₂ hq₂
    have hm1_pos : 1 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
    have hm1_le : m₁ ≤ M₁ := (Finset.mem_Icc.mp hm₁).2
    have hq2_pr : q₂.Prime := (Finset.mem_filter.mp hq₂).2.1
    have hq2_gt : A₂ < q₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1
    have hq2_le : q₂ ≤ B₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).2
    have hq2_pos : 1 ≤ q₂ := by omega
    have hq2_ne : q₂ ≠ 0 := by omega
    let : NeZero q₂ := ⟨hq2_ne⟩
    have hh_ne : h ≠ 0 := (Finset.mem_filter.mp hh).2
    have hh_abs : h.natAbs ≤ H := by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
      omega
    -- If not Coprime m1 kabs, the m2 filter is empty.
    by_cases hcop_m1 : Nat.Coprime m₁ kabs
    swap
    · have hempty : (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m₂ _ ⟨_, hmod⟩
        apply hcop_m1
        have hcop_prod : Nat.Coprime (m₁ * m₂) kabs := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hrec := Nat.gcd_rec kabs (m₁ * m₂)
          rw [Nat.gcd_comm kabs (m₁ * m₂), hmod] at hrec
          rw [hrec, ← Nat.coprime_iff_gcd_eq_one]
          exact hcop_b₀
        exact (Nat.coprime_mul_iff_left.mp hcop_prod).1
      rw [hempty, Finset.sum_empty, norm_zero]
      have hlog_nn : 0 ≤ Real.log (B₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₂ by omega))
      positivity
    -- Now Coprime m1 kabs: find unique residue b_m2 < kabs with (m1 * b_m2) % kabs = b0.
    let : NeZero kabs := ⟨by omega⟩
    let b_m2 : ℕ := ((b₀ : ZMod kabs) * (m₁ : ZMod kabs)⁻¹).val
    have hbm2_lt : b_m2 < kabs := ZMod.val_lt _
    have hu_m1 : IsUnit (m₁ : ZMod kabs) := (ZMod.isUnit_iff_coprime m₁ kabs).mpr hcop_m1
    have hmod_iff : ∀ m₂ : ℕ, (m₁ * m₂) % kabs = b₀ ↔ m₂ % kabs = b_m2 := by
      intro m₂
      have h1 : (m₁ * m₂) % kabs = b₀ ↔ ((m₁ * m₂ : ℕ) : ZMod kabs) = (b₀ : ZMod kabs) := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb₀]
      have h2 : m₂ % kabs = b_m2 ↔ (m₂ : ZMod kabs) = (b_m2 : ZMod kabs) := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hbm2_lt]
      rw [h1, h2, Nat.cast_mul, ZMod.natCast_zmod_val]
      constructor
      · intro heq
        have hmul := congrArg (· * (m₁ : ZMod kabs)⁻¹) heq
        rw [mul_comm (m₁ : ZMod kabs), mul_assoc, ZMod.mul_inv_of_unit _ hu_m1, mul_one] at hmul
        exact hmul
      · intro heq
        rw [heq, ← mul_assoc, mul_comm (m₁ : ZMod kabs), mul_assoc, ZMod.mul_inv_of_unit _ hu_m1, mul_one]
    -- Rewrite the m2 domain as (Ioc (A1/m1) (B1/m1)).filter (fun m2 => m2 % kabs = b_m2).
    have hdom_eq : (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀) =
        (Finset.Ioc (A₁ / m₁) (B₁ / m₁)).filter (fun m₂ => m₂ % kabs = b_m2) := by
      ext m₂
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, hmod_iff]
      constructor
      · rintro ⟨_, ⟨hlo, hhi⟩, hmod⟩
        refine ⟨⟨?_, ?_⟩, hmod⟩
        · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hlo)
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hhi)
      · rintro ⟨⟨hlo, hhi⟩, hmod⟩
        have h1 : A₁ < m₁ * m₂ := by
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m₁)).mp hlo
          rw [mul_comm] at this; exact this
        have h2 : m₁ * m₂ ≤ B₁ := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < m₁)).mp hhi
          rw [mul_comm] at this; exact this
        have h3 : 1 ≤ m₂ := by
          by_contra hm0
          have hm_eq : m₂ = 0 := by omega
          rw [hm_eq, mul_zero] at h1; omega
        have h4 : m₂ ≤ B₁ := (Nat.le_mul_of_pos_left m₂ (by omega)).trans h2
        exact ⟨⟨h3, h4⟩, ⟨h1, h2⟩, hmod⟩
    rw [hdom_eq, filter_Ioc_mod_eq_image_range (A₁ / m₁) (B₁ / m₁) kabs b_m2 hk hbm2_lt]
    set b₁ : ℕ := apStart (A₁ / m₁) kabs b_m2
    set L₂ : ℕ := apLen (A₁ / m₁) (B₁ / m₁) kabs b_m2
    rw [Finset.sum_image (fun t₁ _ t₂ _ heq => ap_map_inj hk heq)]
    -- Check L2 <= D + 2 and every t in range L2 has m1 * (kabs * t + b1) in (A1, B1], coprime to q2.
    have hL2_le : L₂ ≤ D + 2 := by
      have h1 := apLen_le (A₁ / m₁) (B₁ / m₁) kabs b_m2 hk
      have hsub : B₁ / m₁ - A₁ / m₁ ≤ (B₁ - A₁) / m₁ + 1 := by
        have hAB_div : A₁ / m₁ ≤ B₁ / m₁ := Nat.div_le_div_right hAB₁.le
        have ha1 := Nat.div_add_mod A₁ m₁
        have hb1 := Nat.div_add_mod B₁ m₁
        have ha_mod : A₁ % m₁ < m₁ := Nat.mod_lt A₁ (by omega)
        have hdm := Nat.div_add_mod (B₁ - A₁) m₁
        have hd_mod : (B₁ - A₁) % m₁ < m₁ := Nat.mod_lt (B₁ - A₁) (by omega)
        have hmul_lt : m₁ * (B₁ / m₁ - A₁ / m₁) < m₁ * ((B₁ - A₁) / m₁ + 2) := by
          rw [Nat.mul_sub_left_distrib, mul_add]
          have hle_m : m₁ * (A₁ / m₁) ≤ m₁ * (B₁ / m₁) := Nat.mul_le_mul_left m₁ hAB_div
          omega
        have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
        omega
      have hlen1' : B₁ - A₁ ≤ kabs * D := hlen₁
      have hdiv_le : (B₁ / m₁ - A₁ / m₁) / kabs ≤ D + 1 := by
        have h2 : (B₁ - A₁) / m₁ ≤ B₁ - A₁ := Nat.div_le_self _ _
        have h3 : B₁ / m₁ - A₁ / m₁ ≤ kabs * D + 1 := by omega
        have h4 : (kabs * D + 1) / kabs ≤ D + 1 := by
          rw [Nat.add_div_of_dvd_right (dvd_mul_right kabs D), Nat.mul_div_cancel_left D (by omega)]
          have : 1 / kabs ≤ 1 := Nat.div_le_self 1 kabs
          omega
        exact (Nat.div_le_div_right h3).trans h4
      omega
    have ht_in : ∀ t ∈ Finset.range L₂, A₁ < m₁ * (kabs * t + b₁) ∧ m₁ * (kabs * t + b₁) ≤ B₁ := by
      intro t ht
      have hmem : kabs * t + b₁ ∈ (Finset.Ioc (A₁ / m₁) (B₁ / m₁)).filter (fun m₂ => m₂ % kabs = b_m2) := by
        rw [filter_Ioc_mod_eq_image_range (A₁ / m₁) (B₁ / m₁) kabs b_m2 hk hbm2_lt]
        exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
      rw [← hdom_eq] at hmem
      exact Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).2.1
    -- Every t in range L2 has m1 * (kabs*t + b1) in (A1, B1], disjoint from (A2, B2], and < 2*q2, so coprime to prime q2.
    have ht_cop : ∀ t ∈ Finset.range L₂, Nat.Coprime (m₁ * (kabs * t + b₁)) q₂ := by
      intro t ht
      have ⟨hlo, hhi⟩ := ht_in t ht
      have hmem1 : m₁ * (kabs * t + b₁) ∈ Finset.Ioc A₁ B₁ := Finset.mem_Ioc.mpr ⟨hlo, hhi⟩
      have hmem2 : q₂ ∈ Finset.Ioc A₂ B₂ := (Finset.mem_filter.mp hq₂).1
      have hne : m₁ * (kabs * t + b₁) ≠ q₂ := by
        intro heq
        exact Finset.disjoint_left.mp hdisj hmem1 (heq ▸ hmem2)
      have hndvd : ¬ q₂ ∣ m₁ * (kabs * t + b₁) := by
        rintro ⟨r, hr⟩
        have hr_pos : 1 ≤ r := by
          by_contra hr0
          have hr_eq : r = 0 := by omega
          rw [hr_eq, mul_zero] at hr; omega
        have hr_ne1 : r ≠ 1 := by
          intro hr1; rw [hr1, mul_one] at hr; exact hne hr
        have hr_ge2 : 2 ≤ r := by omega
        have hge2q : 2 * q₂ ≤ m₁ * (kabs * t + b₁) := by
          rw [hr, mul_comm 2 q₂]; exact Nat.mul_le_mul_left q₂ hr_ge2
        omega
      exact (hq2_pr.coprime_iff_not_dvd.mpr hndvd).symm
    -- Handle L2 = 0 trivially; for L2 >= 1 apply reciprocity + Abel summation + incomplete_kloosterman_ap_bound.
    by_cases hL2_0 : L₂ = 0
    · rw [hL2_0, Finset.range_zero, Finset.sum_empty, norm_zero]
      have hlog_nn : 0 ≤ Real.log (B₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₂ by omega))
      positivity
    -- Set up the Abel weight W_ab and oscillatory kernel F_os on Finset.range L2.
    let φ (t : ℕ) : ℝ :=
      ((2 * h * k : ℤ) : ℝ) / (((m₁ * (kabs * t + b₁) : ℕ) : ℝ) * (q₂ : ℝ))
    let W_ab (t : ℕ) : ℂ := (w (kabs * t + b₁) : ℂ) * eC (φ t)
    let F_os (t : ℕ) : ℂ :=
      eC (θ₁ * ((m₁ * (kabs * t + b₁) : ℕ) : ℝ)) *
        kloosPhase (-(2 * h * k)) (m₁ * (kabs * t + b₁)) q₂
    have hrew_sum :
        ∑ t ∈ Finset.range L₂,
          (w (kabs * t + b₁) : ℂ) * eC (θ₁ * ((m₁ * (kabs * t + b₁) : ℕ) : ℝ)) *
            kloosPhase (2 * h * k) q₂ (m₁ * (kabs * t + b₁)) =
        ∑ t ∈ Finset.range L₂, W_ab t * F_os t := by
      apply Finset.sum_congr rfl
      intro t ht
      have hpos : 1 ≤ m₁ * (kabs * t + b₁) := by have := (ht_in t ht).1; omega
      have hrec := kloosPhase_reciprocity hpos hq2_pos (ht_cop t ht) (2 * h * k)
      rw [hrec]
      dsimp only [W_ab, F_os, φ]
      push_cast
      ring
    rw [hrew_sum]
    -- Prefix bound for F_os via incomplete_kloosterman_ap_bound mod prime q2.
    have hcop_kap : Nat.Coprime (m₁ * kabs) q₂ := by
      have hm1_ndvd : ¬ q₂ ∣ m₁ := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hk_ndvd : ¬ q₂ ∣ kabs := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      exact ((hq2_pr.coprime_iff_not_dvd.mpr hm1_ndvd).symm).mul_left
        ((hq2_pr.coprime_iff_not_dvd.mpr hk_ndvd).symm)
    have hgcd_A : Nat.gcd (-(2 * h * k)).natAbs q₂ = 1 := by
      have habs : (-(2 * h * k)).natAbs = 2 * h.natAbs * kabs := by
        rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul]; norm_num [kabs]
      have hpos_A : 0 < (-(2 * h * k)).natAbs := by
        rw [habs]
        have hh_pos : 0 < h.natAbs := Int.natAbs_pos.mpr hh_ne
        positivity
      have hlt_A : (-(2 * h * k)).natAbs < q₂ := by
        have h2Hk' : 2 * H * kabs < A₂ := h2Hk_lt
        have h1 : 2 * h.natAbs * kabs ≤ 2 * H * kabs :=
          Nat.mul_le_mul_right kabs (Nat.mul_le_mul_left 2 hh_abs)
        calc (-(2 * h * k)).natAbs = 2 * h.natAbs * kabs := habs
          _ ≤ 2 * H * kabs := h1
          _ < q₂ := by omega
      have hndvd : ¬ q₂ ∣ (-(2 * h * k)).natAbs := Nat.not_dvd_of_pos_of_lt hpos_A hlt_A
      exact (hq2_pr.coprime_iff_not_dvd.mpr hndvd).symm.gcd_eq_one
    have htau_q2 : (Nat.divisors q₂).card = 2 := by
      rw [hq2_pr.divisors]
      exact Finset.card_pair hq2_pr.ne_one.symm
    have hlogB2_nn : 0 ≤ Real.log (B₂ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₂ by omega))
    have hsqrtB2_ge1 : (1 : ℝ) ≤ Real.sqrt (B₂ : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ B₂ by omega))
    let M_pref : ℝ := 6 * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3)
    have hM_pref_nn : 0 ≤ M_pref := by positivity
    have hpref : ∀ j : ℕ, j ≤ L₂ → ‖∑ t ∈ Finset.range j, F_os t‖ ≤ M_pref := by
      intro j hj
      let α_ap : ℝ := θ₁ * ((m₁ * kabs : ℕ) : ℝ)
      let c_phase : ℂ := eC (θ₁ * ((m₁ * b₁ : ℕ) : ℝ))
      have hF_eq : ∑ t ∈ Finset.range j, F_os t =
          c_phase * ∑ t ∈ (Finset.range j).filter
              (fun t : ℕ => IsUnit ((((m₁ * kabs : ℕ) : ℤ) * (t : ℤ) + ((m₁ * b₁ : ℕ) : ℤ) : ℤ) : ZMod q₂)),
            eC (α_ap * (t : ℝ)) *
              eC ((((-(2 * h * k) : ℤ) : ℝ) *
                ((((((m₁ * kabs : ℕ) : ℤ) * (t : ℤ) + ((m₁ * b₁ : ℕ) : ℤ) : ℤ) : ZMod q₂)⁻¹).val : ℝ)) / (q₂ : ℝ)) := by
        rw [Finset.mul_sum]
        have hfilt : (Finset.range j).filter
            (fun t : ℕ => IsUnit ((((m₁ * kabs : ℕ) : ℤ) * (t : ℤ) + ((m₁ * b₁ : ℕ) : ℤ) : ℤ) : ZMod q₂)) =
            Finset.range j := by
          rw [Finset.filter_eq_self]
          intro t ht
          have htL : t ∈ Finset.range L₂ := Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht) hj)
          have hcast : ((((m₁ * kabs : ℕ) : ℤ) * (t : ℤ) + ((m₁ * b₁ : ℕ) : ℤ) : ℤ) : ZMod q₂) =
              ((m₁ * (kabs * t + b₁) : ℕ) : ZMod q₂) := by
            push_cast; ring
          rw [hcast]
          exact (ZMod.isUnit_iff_coprime _ q₂).mpr (ht_cop t htL)
        rw [hfilt]
        apply Finset.sum_congr rfl
        intro t _
        dsimp only [F_os, c_phase, α_ap]
        rw [kloosPhase_eq_eC]
        have hcast : ((((m₁ * kabs : ℕ) : ℤ) * (t : ℤ) + ((m₁ * b₁ : ℕ) : ℤ) : ℤ) : ZMod q₂) =
            ((m₁ * (kabs * t + b₁) : ℕ) : ZMod q₂) := by
          push_cast; ring
        rw [hcast]
        simp only [← eC_add]
        congr 1
        push_cast; ring
      rw [hF_eq, norm_mul, norm_eC, one_mul]
      have hkl := incomplete_kloosterman_ap_bound q₂ j (m₁ * kabs) ((m₁ * b₁ : ℕ) : ℤ) (-(2 * h * k)) α_ap hcop_kap
      rw [htau_q2, hgcd_A] at hkl
      simp only [Nat.cast_ofNat, Nat.cast_one] at hkl
      have hj_div : (j : ℝ) / (q₂ : ℝ) ≤ 2 := by
        have h1 : j ≤ 2 * q₂ := by omega
        have hq2R : (0 : ℝ) < (q₂ : ℝ) := by positivity
        rw [div_le_iff₀ hq2R]
        exact_mod_cast h1
      have hsqrt_q2 : Real.sqrt (q₂ : ℝ) ≤ Real.sqrt (B₂ : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hq2_le)
      have hlog_q2 : Real.log (q₂ : ℝ) ≤ Real.log (B₂ : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hq2_le)
      have hlog_q2_nn : 0 ≤ Real.log (q₂ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hq2_pos)
      calc ‖∑ t ∈ (Finset.range j).filter
              (fun t : ℕ => IsUnit ((((m₁ * kabs : ℕ) : ℤ) * (t : ℤ) + ((m₁ * b₁ : ℕ) : ℤ) : ℤ) : ZMod q₂)),
            eC (α_ap * (t : ℝ)) *
              eC ((((-(2 * h * k) : ℤ) : ℝ) *
                ((((((m₁ * kabs : ℕ) : ℤ) * (t : ℤ) + ((m₁ * b₁ : ℕ) : ℤ) : ℤ) : ZMod q₂)⁻¹).val : ℝ)) / (q₂ : ℝ))‖
          ≤ ((j : ℝ) / (q₂ : ℝ)) * (2 : ℝ) * (1 : ℝ) +
              (2 : ℝ) * Real.sqrt ((1 : ℝ) * (q₂ : ℝ)) * ((j : ℝ) / (q₂ : ℝ) + 2 * (Real.log (q₂ : ℝ) + 2)) := hkl
        _ ≤ 2 * 2 * 1 + 2 * Real.sqrt (B₂ : ℝ) * (2 + 2 * (Real.log (B₂ : ℝ) + 2)) := by
            rw [one_mul]
            apply add_le_add
            · linarith
            · apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left hsqrt_q2 (by norm_num)
              · linarith
              · positivity
              · positivity
        _ = 4 + 4 * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by ring
        _ ≤ 2 * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) +
              4 * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by
            apply add_le_add _ le_rfl
            have h1 : (4 : ℝ) ≤ 2 * 1 * 3 := by norm_num
            have h2 : 2 * 1 * 3 ≤ 2 * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrtB2_ge1 (by norm_num))
                (by linarith : (3 : ℝ) ≤ Real.log (B₂ : ℝ) + 3) (by norm_num) (by positivity)
            exact h1.trans h2
        _ = M_pref := by dsimp only [M_pref]; ring
    -- Apply complex Abel summation on range L2.
    have habel := abel_range_norm_le L₂ F_os W_ab hM_pref_nn hpref
    simp only [hL2_0, ↓reduceIte] at habel
    -- Bound ||W_ab (L2 - 1)|| <= Wmax and sum ||W_ab (t+1) - W_ab t|| <= 17 * Wmax.
    have hm2_mem : ∀ t ∈ Finset.range L₂, kabs * t + b₁ ∈ Finset.Icc 1 B₁ := by
      intro t ht
      have ⟨hlo, hhi⟩ := ht_in t ht
      have h1 : 1 ≤ kabs * t + b₁ := by
        by_contra h0
        have heq : kabs * t + b₁ = 0 := by omega
        rw [heq, mul_zero] at hlo; omega
      have h2 : kabs * t + b₁ ≤ B₁ := (Nat.le_mul_of_pos_left _ (by omega)).trans hhi
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hW_end : ‖W_ab (L₂ - 1)‖ ≤ Wmax := by
      dsimp only [W_ab]
      rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn _)]
      exact hw_le _ (hm2_mem (L₂ - 1) (Finset.mem_range.mpr (by omega)))
    have hW_var : ∑ t ∈ Finset.range (L₂ - 1), ‖W_ab (t + 1) - W_ab t‖ ≤ 17 * Wmax := by
      -- Split each difference into w-increment (telescoping <= Wmax) + phase-increment (telescoping <= 16*Wmax).
      have hstep : ∀ t ∈ Finset.range (L₂ - 1),
          ‖W_ab (t + 1) - W_ab t‖ ≤
            (w (kabs * (t + 1) + b₁) - w (kabs * t + b₁)) +
              (2 * Real.pi * Wmax * (|((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ))) *
                (1 / ((m₁ * (kabs * t + b₁) : ℕ) : ℝ) - 1 / ((m₁ * (kabs * (t + 1) + b₁) : ℕ) : ℝ)) := by
        intro t ht
        have ht_lt : t < L₂ - 1 := Finset.mem_range.mp ht
        have ht_mem : t ∈ Finset.range L₂ := Finset.mem_range.mpr (by omega)
        have ht1_mem : t + 1 ∈ Finset.range L₂ := Finset.mem_range.mpr (by omega)
        have hdiff_id : W_ab (t + 1) - W_ab t =
            ((w (kabs * (t + 1) + b₁) - w (kabs * t + b₁) : ℝ) : ℂ) * eC (φ (t + 1)) +
              (w (kabs * t + b₁) : ℂ) * (eC (φ (t + 1)) - eC (φ t)) := by
          dsimp only [W_ab]; push_cast; ring
        rw [hdiff_id]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hle_w : w (kabs * t + b₁) ≤ w (kabs * (t + 1) + b₁) := by
            have hm1 := Finset.mem_Icc.mp (hm2_mem t ht_mem)
            have hm2 := Finset.mem_Icc.mp (hm2_mem (t + 1) ht1_mem)
            exact hw_mono _ _ hm1.1 (Nat.add_le_add_right (Nat.mul_le_mul_left kabs (Nat.le_succ t)) b₁) hm2.2
          rw [abs_of_nonneg (sub_nonneg.mpr hle_w)]
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn _)]
          have hw_t : w (kabs * t + b₁) ≤ Wmax := hw_le _ (hm2_mem t ht_mem)
          have hph := norm_eC_sub_le (φ t) (φ (t + 1))
          have hph_abs : |φ (t + 1) - φ t| =
              (|((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ)) *
                (1 / ((m₁ * (kabs * t + b₁) : ℕ) : ℝ) - 1 / ((m₁ * (kabs * (t + 1) + b₁) : ℕ) : ℝ)) := by
            have h1 : φ (t + 1) - φ t =
                -((((2 * h * k : ℤ) : ℝ) / (q₂ : ℝ)) *
                  (1 / ((m₁ * (kabs * t + b₁) : ℕ) : ℝ) - 1 / ((m₁ * (kabs * (t + 1) + b₁) : ℕ) : ℝ))) := by
              dsimp only [φ]; ring
            rw [h1, abs_neg, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q₂ : ℝ))]
            have hpos1 : (0 : ℝ) < ((m₁ * (kabs * t + b₁) : ℕ) : ℝ) := by
              have := (ht_in t ht_mem).1; exact_mod_cast (show 0 < m₁ * (kabs * t + b₁) by omega)
            have hle12 : ((m₁ * (kabs * t + b₁) : ℕ) : ℝ) ≤ ((m₁ * (kabs * (t + 1) + b₁) : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_le_mul_left m₁
                (Nat.add_le_add_right (Nat.mul_le_mul_left kabs (Nat.le_succ t)) b₁))
            have hsub_nn : 0 ≤ 1 / ((m₁ * (kabs * t + b₁) : ℕ) : ℝ) -
                1 / ((m₁ * (kabs * (t + 1) + b₁) : ℕ) : ℝ) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le hpos1 hle12)
            rw [abs_of_nonneg hsub_nn]
          rw [hph_abs] at hph
          calc w (kabs * t + b₁) * ‖eC (φ (t + 1)) - eC (φ t)‖
              ≤ Wmax * (2 * Real.pi * ((|((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ)) *
                  (1 / ((m₁ * (kabs * t + b₁) : ℕ) : ℝ) - 1 / ((m₁ * (kabs * (t + 1) + b₁) : ℕ) : ℝ)))) :=
                mul_le_mul hw_t hph (norm_nonneg _) hWmax
            _ = (2 * Real.pi * Wmax * (|((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ))) *
                  (1 / ((m₁ * (kabs * t + b₁) : ℕ) : ℝ) - 1 / ((m₁ * (kabs * (t + 1) + b₁) : ℕ) : ℝ)) := by
                ring
      refine (Finset.sum_le_sum hstep).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have htel_w : ∑ t ∈ Finset.range (L₂ - 1), (w (kabs * (t + 1) + b₁) - w (kabs * t + b₁)) ≤ Wmax := by
        rw [Finset.sum_range_sub (fun t => w (kabs * t + b₁)) (L₂ - 1)]
        have h1 := hw_le _ (hm2_mem (L₂ - 1) (Finset.mem_range.mpr (by omega)))
        have h2 := hw_nn (kabs * 0 + b₁)
        linarith
      have htel_inv : ∑ t ∈ Finset.range (L₂ - 1),
            (1 / ((m₁ * (kabs * t + b₁) : ℕ) : ℝ) - 1 / ((m₁ * (kabs * (t + 1) + b₁) : ℕ) : ℝ)) ≤
            ((kabs : ℝ) * (D : ℝ)) / (A₁ : ℝ) ^ 2 := by
        rw [Finset.sum_range_sub' (fun t => 1 / ((m₁ * (kabs * t + b₁) : ℕ) : ℝ)) (L₂ - 1)]
        have h0_mem : 0 ∈ Finset.range L₂ := Finset.mem_range.mpr (by omega)
        have hend_mem : L₂ - 1 ∈ Finset.range L₂ := Finset.mem_range.mpr (by omega)
        have hlo0 : (A₁ : ℝ) ≤ ((m₁ * (kabs * 0 + b₁) : ℕ) : ℝ) := by
          exact_mod_cast (ht_in 0 h0_mem).1.le
        have hloE : (A₁ : ℝ) ≤ ((m₁ * (kabs * (L₂ - 1) + b₁) : ℕ) : ℝ) := by
          exact_mod_cast (ht_in (L₂ - 1) hend_mem).1.le
        have hhiE : ((m₁ * (kabs * (L₂ - 1) + b₁) : ℕ) : ℝ) ≤ (B₁ : ℝ) := by
          exact_mod_cast (ht_in (L₂ - 1) hend_mem).2
        have hA1_pos : (0 : ℝ) < (A₁ : ℝ) := by positivity
        have ha_pos : (0 : ℝ) < ((m₁ * (kabs * 0 + b₁) : ℕ) : ℝ) := lt_of_lt_of_le hA1_pos hlo0
        have hb_pos : (0 : ℝ) < ((m₁ * (kabs * (L₂ - 1) + b₁) : ℕ) : ℝ) := lt_of_lt_of_le hA1_pos hloE
        have hdiff_le : ((m₁ * (kabs * (L₂ - 1) + b₁) : ℕ) : ℝ) - ((m₁ * (kabs * 0 + b₁) : ℕ) : ℝ) ≤
            (kabs : ℝ) * (D : ℝ) := by
          have h1 : (B₁ : ℝ) - (A₁ : ℝ) ≤ (kabs : ℝ) * (D : ℝ) := by
            have hlen1' : B₁ - A₁ ≤ kabs * D := hlen₁
            have hnat : B₁ ≤ A₁ + kabs * D := by omega
            have hR : (B₁ : ℝ) ≤ (A₁ : ℝ) + (kabs : ℝ) * (D : ℝ) := by exact_mod_cast hnat
            linarith
          linarith
        have hden_ge : (A₁ : ℝ) ^ 2 ≤ ((m₁ * (kabs * 0 + b₁) : ℕ) : ℝ) * ((m₁ * (kabs * (L₂ - 1) + b₁) : ℕ) : ℝ) := by
          rw [sq]; exact mul_le_mul hlo0 hloE hA1_pos.le ha_pos.le
        have hdiff_nn : 0 ≤ ((m₁ * (kabs * (L₂ - 1) + b₁) : ℕ) : ℝ) - ((m₁ * (kabs * 0 + b₁) : ℕ) : ℝ) := by
          have hle_nat : m₁ * (kabs * 0 + b₁) ≤ m₁ * (kabs * (L₂ - 1) + b₁) :=
            Nat.mul_le_mul_left m₁ (by omega)
          exact sub_nonneg.mpr (by exact_mod_cast hle_nat)
        calc 1 / ((m₁ * (kabs * 0 + b₁) : ℕ) : ℝ) - 1 / ((m₁ * (kabs * (L₂ - 1) + b₁) : ℕ) : ℝ)
            = (((m₁ * (kabs * (L₂ - 1) + b₁) : ℕ) : ℝ) - ((m₁ * (kabs * 0 + b₁) : ℕ) : ℝ)) /
                (((m₁ * (kabs * 0 + b₁) : ℕ) : ℝ) * ((m₁ * (kabs * (L₂ - 1) + b₁) : ℕ) : ℝ)) := by
              field_simp [ha_pos.ne', hb_pos.ne']
          _ ≤ ((kabs : ℝ) * (D : ℝ)) / (A₁ : ℝ) ^ 2 := by
              exact div_le_div₀ (by positivity) hdiff_le (by positivity) hden_ge
      have hcoef_bd : 2 * Real.pi * Wmax * (|((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ)) *
            (((kabs : ℝ) * (D : ℝ)) / (A₁ : ℝ) ^ 2) ≤ 16 * Wmax := by
        have habs_le : |((2 * h * k : ℤ) : ℝ)| ≤ 2 * (H : ℝ) * (kabs : ℝ) := by
          have hnat : (2 * h * k).natAbs ≤ 2 * H * kabs := by
            rw [Int.natAbs_mul, Int.natAbs_mul]; norm_num [kabs]
            exact Nat.mul_le_mul_right kabs (Nat.mul_le_mul_left 2 hh_abs)
          have h1 : |((2 * h * k : ℤ) : ℝ)| = ((2 * h * k).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h1]
          exact_mod_cast hnat
        have hq2_ge : (A₂ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq2_gt.le
        have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
        have hfrac : (|((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ)) * (((kabs : ℝ) * (D : ℝ)) / (A₁ : ℝ) ^ 2) ≤ 2 := by
          have h1 : |((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ) ≤ (2 * (H : ℝ) * (kabs : ℝ)) / (A₂ : ℝ) :=
            div_le_div₀ (by positivity) habs_le (by positivity) hq2_ge
          calc (|((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ)) * (((kabs : ℝ) * (D : ℝ)) / (A₁ : ℝ) ^ 2)
              ≤ ((2 * (H : ℝ) * (kabs : ℝ)) / (A₂ : ℝ)) * (((kabs : ℝ) * (D : ℝ)) / (A₁ : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 2 * (((H : ℝ) * (kabs : ℝ) ^ 2 * (D : ℝ)) / ((A₁ : ℝ) ^ 2 * (A₂ : ℝ))) := by ring
            _ ≤ 2 * 1 := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                rw [div_le_one (by positivity)]
                exact hvar_small
            _ = 2 := by ring
        calc 2 * Real.pi * Wmax * (|((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ)) *
                (((kabs : ℝ) * (D : ℝ)) / (A₁ : ℝ) ^ 2)
            = 2 * Real.pi * Wmax *
                ((|((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ)) * (((kabs : ℝ) * (D : ℝ)) / (A₁ : ℝ) ^ 2)) := by ring
          _ ≤ 2 * 4 * Wmax * 2 := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_le (by norm_num)) hWmax
              · exact hfrac
              · positivity
              · positivity
          _ = 16 * Wmax := by ring
      have hterm2 : 2 * Real.pi * Wmax * (|((2 * h * k : ℤ) : ℝ)| / (q₂ : ℝ)) *
            ∑ t ∈ Finset.range (L₂ - 1),
              (1 / ((m₁ * (kabs * t + b₁) : ℕ) : ℝ) - 1 / ((m₁ * (kabs * (t + 1) + b₁) : ℕ) : ℝ)) ≤ 16 * Wmax :=
        (mul_le_mul_of_nonneg_left htel_inv (by positivity)).trans hcoef_bd
      linarith
    calc ‖∑ t ∈ Finset.range L₂, W_ab t * F_os t‖
        ≤ (‖W_ab (L₂ - 1)‖ + ∑ t ∈ Finset.range (L₂ - 1), ‖W_ab (t + 1) - W_ab t‖) * M_pref := habel
      _ ≤ (Wmax + 17 * Wmax) * M_pref :=
          mul_le_mul_of_nonneg_right (add_le_add hW_end hW_var) hM_pref_nn
      _ = 108 * Wmax * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by dsimp only [M_pref]; ring
      _ ≤ 450 * Wmax * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by
          have : 0 ≤ Wmax * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by positivity
          linarith
  -- Now sum the inner bound over h in Hset, m1 in Icc 1 M1, and q2 in Q2set.
  have hH_card : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
      intro h hh
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard : Hset.card ≤ 2 * H := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc] at h1
      omega
    exact_mod_cast hcard
  have hQ2_card : (Q2set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have hsub : Q2set ⊆ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂ % kabs = b₀) := by
      intro q₂ hq₂
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq₂).1, (Finset.mem_filter.mp hq₂).2.2⟩
    have hcard_le : Q2set.card ≤ apLen A₂ B₂ kabs b₀ := by
      calc Q2set.card ≤ ((Finset.Ioc A₂ B₂).filter (fun q₂ => q₂ % kabs = b₀)).card :=
            Finset.card_le_card hsub
        _ = ((Finset.range (apLen A₂ B₂ kabs b₀)).image (fun t => kabs * t + apStart A₂ kabs b₀)).card := by
            rw [filter_Ioc_mod_eq_image_range A₂ B₂ kabs b₀ hk hb₀]
        _ ≤ (Finset.range (apLen A₂ B₂ kabs b₀)).card := Finset.card_image_le
        _ = apLen A₂ B₂ kabs b₀ := Finset.card_range _
    have hap : apLen A₂ B₂ kabs b₀ ≤ D + 1 := by
      have h1 := apLen_le A₂ B₂ kabs b₀ hk
      have h2 : (B₂ - A₂) / kabs ≤ D := by
        calc (B₂ - A₂) / kabs ≤ (kabs * D) / kabs := Nat.div_le_div_right hlen₂
          _ = D := Nat.mul_div_cancel_left D (by omega)
      omega
    have hcard : Q2set.card ≤ 2 * D := by omega
    exact_mod_cast hcard
  have hM1_card : ((Finset.Icc 1 M₁).card : ℝ) = (M₁ : ℝ) := by
    rw [Nat.card_Icc]; simp
  have hlogB2_nn : 0 ≤ Real.log (B₂ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₂ by omega))
  -- Apply triangle inequality across h, m1, and q2 (after swapping m2 and q2).
  calc ‖∑ h ∈ Hset, γ h * ∑ m₁ ∈ Finset.Icc 1 M₁, a m₁ *
          ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
            (w m₂ : ℂ) * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
            ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂)‖
      ≤ ∑ h ∈ Hset, ‖γ h‖ *
          ∑ m₁ ∈ Finset.Icc 1 M₁, ‖a m₁‖ *
            ∑ q₂ ∈ Q2set, ‖c q₂‖ *
              ‖∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
                (w m₂ : ℂ) * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) * kloosPhase (2 * h * k) q₂ (m₁ * m₂)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₁ _ => ?_)
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hswap :
            ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
              (w m₂ : ℂ) * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) *
              ∑ q₂ ∈ Q2set, c q₂ * kloosPhase (2 * h * k) q₂ (m₁ * m₂) =
            ∑ q₂ ∈ Q2set, c q₂ *
              ∑ m₂ ∈ (Finset.Icc 1 B₁).filter (fun m₂ => m₁ * m₂ ∈ Finset.Ioc A₁ B₁ ∧ (m₁ * m₂) % kabs = b₀),
                (w m₂ : ℂ) * eC (θ₁ * ((m₁ * m₂ : ℕ) : ℝ)) * kloosPhase (2 * h * k) q₂ (m₁ * m₂) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q₂ _
          apply Finset.sum_congr rfl; intro m₂ _
          ring
        rw [hswap]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ => ?_)
        rw [norm_mul]
    _ ≤ ∑ _h ∈ Hset, (1 : ℝ) *
          ∑ _m₁ ∈ Finset.Icc 1 M₁, Amax *
            ∑ _q₂ ∈ Q2set, (1 : ℝ) * (450 * Wmax * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3)) := by
        apply Finset.sum_le_sum; intro h hh
        apply mul_le_mul (hγ h) _ (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        apply Finset.sum_le_sum; intro m₁ hm₁
        apply mul_le_mul (ha m₁ hm₁) _ (Finset.sum_nonneg fun _ _ => by positivity) hAmax
        apply Finset.sum_le_sum; intro q₂ hq₂
        exact mul_le_mul (hc q₂) (hinner h hh m₁ hm₁ q₂ hq₂) (norm_nonneg _) (by norm_num)
    _ = (Hset.card : ℝ) * (M₁ : ℝ) * (Q2set.card : ℝ) *
          (Amax * (450 * Wmax * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3))) := by
        simp only [one_mul, Finset.sum_const, nsmul_eq_mul, hM1_card]
        ring
    _ ≤ (2 * (H : ℝ)) * (M₁ : ℝ) * (2 * (D : ℝ)) *
          (Amax * (450 * Wmax * Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3))) := by
        gcongr
    _ = 1800 * Amax * Wmax * (H : ℝ) * (D : ℝ) * (M₁ : ℝ) *
          Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by ring
    _ ≤ 4000 * Amax * Wmax * (H : ℝ) * (D : ℝ) * (M₁ : ℝ) *
          Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by
        have : 0 ≤ Amax * Wmax * (H : ℝ) * (D : ℝ) * (M₁ : ℝ) *
            Real.sqrt (B₂ : ℝ) * (Real.log (B₂ : ℝ) + 3) := by positivity
        linarith

end SwitchSqrt

