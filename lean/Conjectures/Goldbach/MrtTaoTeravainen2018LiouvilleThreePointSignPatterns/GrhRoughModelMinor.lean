import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelSieve
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Additive Characters, Dirichlet Approximation, and Minor-Arc Type I Bounds

Defines `ee θ = exp(2π i θ)`, proves `geom_sum_bound`, Dirichlet's rational approximation
`grh_dirichlet_approx`, Vinogradov's spacing lemma `vino_spacing`, and the Type I minor-arc
sum bound `sum_geom_Icc_minor_le`.
-/

namespace MrtTt2018

open Finset Real Complex

noncomputable section

/-- Additive character `e(θ) = exp(2π i θ)`. -/
def ee (θ : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))

lemma norm_ee (θ : ℝ) : ‖ee θ‖ = 1 := by
  unfold ee
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ee_add (a b : ℝ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma ee_nat_mul (m : ℕ) (β : ℝ) : ee ((m : ℝ) * β) = ee β ^ m := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma norm_ee_sub_one_le (θ : ℝ) : ‖ee θ - 1‖ ≤ 2 * Real.pi * |θ| := by
  have h : ee θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
    unfold ee; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h1 : |Real.sin (2 * Real.pi * θ / 2)| ≤ |Real.pi * θ| := by
    rw [show 2 * Real.pi * θ / 2 = Real.pi * θ by ring]
    exact Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  linarith

private lemma sin_ge_two_abs {z : ℝ} (hz : |z| ≤ 1 / 2) : 2 * |z| ≤ |Real.sin (Real.pi * z)| := by
  have hpi := Real.pi_pos
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h] at hz ⊢
    have h1 := Real.mul_le_sin (x := Real.pi * z) (by positivity) (by nlinarith)
    have : 2 / Real.pi * (Real.pi * z) = 2 * z := by field_simp
    rw [this] at h1; exact h1.trans (le_abs_self _)
  · rw [abs_of_neg h] at hz ⊢
    have h1 := Real.mul_le_sin (x := Real.pi * (-z)) (by nlinarith) (by nlinarith)
    have : 2 / Real.pi * (Real.pi * (-z)) = 2 * (-z) := by field_simp
    rw [this, show Real.pi * -z = -(Real.pi * z) by ring, Real.sin_neg] at h1
    exact h1.trans (neg_le_abs _)

lemma norm_ee_sub_one_ge {z : ℝ} (hz : |z| ≤ 1 / 2) : 4 * |z| ≤ ‖ee z - 1‖ := by
  have h : ee z = Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ)) := by
    unfold ee; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  rw [show 2 * Real.pi * z / 2 = Real.pi * z by ring]
  linarith [sin_ge_two_abs hz]

/-- Geometric sum over an interval: `‖∑_{m=lo}^{hi} e(mβ)‖ · (2‖β‖) ≤ 1`. -/
lemma geom_sum_bound (lo hi : ℕ) (β : ℝ) :
    ‖∑ m ∈ Finset.Icc lo hi, ee ((m : ℝ) * β)‖ * (2 * |β - round β|) ≤ 1 := by
  set z : ℝ := β - round β
  have hz : |z| ≤ 1 / 2 := abs_sub_round β
  have hr : ee β = ee z := by
    have : β = z + ((round β : ℤ) : ℝ) := by dsimp only [z]; ring
    rw [this, ee_add, ee_int, mul_one]
  have hsum : ∀ m : ℕ, ee ((m : ℝ) * β) = ee z ^ m := fun m => by rw [ee_nat_mul, hr]
  simp only [hsum]
  rcases lt_or_ge hi lo with h | h
  · rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty, norm_zero, zero_mul]; norm_num
  · have hI : Finset.Icc lo hi = Finset.Ico lo (hi + 1) := by
      ext m; simp only [mem_Icc, mem_Ico]; omega
    rw [hI]
    have hg := geom_sum_Ico_mul (ee z) (show lo ≤ hi + 1 by omega)
    have h2 : ‖ee z ^ (hi + 1) - ee z ^ lo‖ ≤ 2 := by
      calc _ ≤ ‖ee z ^ (hi + 1)‖ + ‖ee z ^ lo‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_pow, norm_ee]; norm_num
    have h4 := norm_ee_sub_one_ge hz
    have h5 : ‖∑ i ∈ Finset.Ico lo (hi + 1), ee z ^ i‖ * ‖ee z - 1‖ ≤ 2 := by
      rw [← norm_mul, hg]; exact h2
    nlinarith [norm_nonneg (∑ i ∈ Finset.Ico lo (hi + 1), ee z ^ i), abs_nonneg z]

/-- Dirichlet's approximation theorem: for any `α : ℝ` and `R ≥ 1`, there exist coprime `a, q`
with `1 ≤ q ≤ R` and `|α - a / q| ≤ 1 / (q * R)`. -/
lemma grh_dirichlet_approx (α : ℝ) {R : ℕ} (hR : 1 ≤ R) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ R ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (R : ℝ)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  let bucket : ℕ → ℕ := fun k => ⌊(R : ℝ) * Int.fract ((k : ℝ) * α)⌋₊
  have hmaps : ∀ k ∈ Finset.range (R + 1), bucket k ∈ Finset.range R := by
    intro k _
    rw [mem_range, Nat.floor_lt (mul_nonneg hRpos.le (Int.fract_nonneg _))]
    have hlt : Int.fract ((k : ℝ) * α) < 1 := Int.fract_lt_one _
    nlinarith
  have hcard : (Finset.range R).card < (Finset.range (R + 1)).card := by simp
  obtain ⟨k₁, hk₁, k₂, hk₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hpair : ∃ u v : ℕ, u < v ∧ v ≤ R ∧ bucket u = bucket v := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k₁, k₂, h, Nat.lt_succ_iff.mp (mem_range.mp hk₂), heq⟩
    · exact ⟨k₂, k₁, h, Nat.lt_succ_iff.mp (mem_range.mp hk₁), heq.symm⟩
  obtain ⟨u, v, huv, hvR, hbuv⟩ := hpair
  let q₀ : ℕ := v - u
  let a₀ : ℤ := ⌊(v : ℝ) * α⌋ - ⌊(u : ℝ) * α⌋
  have hq₀1 : 1 ≤ q₀ := by omega
  have hq₀R : q₀ ≤ R := by omega
  have hdiff_fract : |Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α)| ≤ 1 / (R : ℝ) := by
    have h1 := Nat.floor_le (mul_nonneg hRpos.le (Int.fract_nonneg ((u : ℝ) * α)))
    have h2 := Nat.lt_floor_add_one ((R : ℝ) * Int.fract ((u : ℝ) * α))
    have h3 := Nat.floor_le (mul_nonneg hRpos.le (Int.fract_nonneg ((v : ℝ) * α)))
    have h4 := Nat.lt_floor_add_one ((R : ℝ) * Int.fract ((v : ℝ) * α))
    dsimp only [bucket] at hbuv
    rw [← hbuv] at h3 h4
    rw [abs_le]
    constructor
    · rw [neg_le, neg_sub, le_div_iff₀ hRpos]; nlinarith
    · rw [le_div_iff₀ hRpos]; nlinarith
  have hqa : |(q₀ : ℝ) * α - (a₀ : ℝ)| ≤ 1 / (R : ℝ) := by
    have hcast : (q₀ : ℝ) * α - (a₀ : ℝ) = Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α) := by
      dsimp only [q₀, a₀]; rw [Nat.cast_sub huv.le, Int.cast_sub]
      simp only [Int.fract]; ring
    rwa [hcast]
  let g : ℕ := Nat.gcd a₀.natAbs q₀
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h => by
    have hq0 := Nat.gcd_eq_zero_iff.mp h; omega
  have hgdvd_q : g ∣ q₀ := Nat.gcd_dvd_right _ _
  have hgdvd_a : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  let q : ℕ := q₀ / g
  let a : ℤ := a₀ / (g : ℤ)
  have hqg : q * g = q₀ := Nat.div_mul_cancel hgdvd_q
  have hag : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hgdvd_a
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | hp
    · rw [h0, zero_mul] at hqg; omega
    · exact hp
  have hqR : q ≤ R := (Nat.div_le_self q₀ g).trans hq₀R
  have hcop : Nat.Coprime a.natAbs q := by
    have ha_abs : a.natAbs * g = a₀.natAbs := by
      have h1 := congrArg Int.natAbs hag
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hcop0 := Nat.coprime_div_gcd_div_gcd (show 0 < Nat.gcd a₀.natAbs q₀ by omega)
    have ha_eq : a.natAbs = a₀.natAbs / g := by
      rw [← ha_abs, Nat.mul_div_cancel _ (by omega : 0 < g)]
    rwa [ha_eq]
  refine ⟨a, q, hq1, hqR, hcop, ?_⟩
  have hq₀pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hgposR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hfrac : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have h1 : (a₀ : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast hag.symm
    have h2 : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hqg.symm
    rw [h1, h2]; field_simp [hqpos.ne', hgposR.ne']
  have hdiv : |α - (a₀ : ℝ) / (q₀ : ℝ)| ≤ 1 / ((q₀ : ℝ) * (R : ℝ)) := by
    have hrew : α - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * α - (a₀ : ℝ)) / (q₀ : ℝ) := by
      field_simp [hq₀pos.ne']
    rw [hrew, abs_div, abs_of_pos hq₀pos, div_le_iff₀ hq₀pos]
    calc _ ≤ 1 / (R : ℝ) := hqa
      _ = 1 / ((q₀ : ℝ) * (R : ℝ)) * (q₀ : ℝ) := by field_simp [hq₀pos.ne', hRpos.ne']
  rw [hfrac]
  have hqle : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self q₀ g
  exact hdiv.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right hqle hRpos.le))

lemma vino_spacing {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) {δ k : ℤ} (hδ : δ ≠ 0)
    (hδq : 2 * |δ| ≤ (q : ℤ)) :
    1 / (2 * (q : ℝ)) ≤ |(δ : ℝ) * α - k| := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hgcd : Int.gcd a q = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]; exact hcop.gcd_eq_one
  have hne : δ * a - k * (q : ℤ) ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ δ * a := ⟨k, by linarith⟩
    have hcopZ : IsCoprime (q : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hgcd
    have hqd : (q : ℤ) ∣ δ := hcopZ.dvd_of_dvd_mul_right hdvd
    have hle := Int.le_of_dvd (abs_pos.mpr hδ) ((dvd_abs _ _).mpr hqd)
    have h1 : 0 < |δ| := abs_pos.mpr hδ
    omega
  have h1 : (1 : ℝ) ≤ |((δ * a - k * (q : ℤ) : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have h2 : |(δ : ℝ) * ((a : ℝ) / (q : ℝ)) - k| = |((δ * a - k * (q : ℤ) : ℤ) : ℝ)| / (q : ℝ) := by
    rw [eq_div_iff hqpos.ne', ← abs_of_pos hqpos, ← abs_mul, abs_of_pos hqpos]
    congr 1; push_cast; field_simp
  have h3 : |(δ : ℝ)| * |α - (a : ℝ) / (q : ℝ)| ≤ (q : ℝ) / 2 * (1 / (q : ℝ) ^ 2) := by
    have : 2 * |(δ : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hδq
    exact mul_le_mul (by linarith) hα (abs_nonneg _) (by positivity)
  have h4 : (q : ℝ) / 2 * (1 / (q : ℝ) ^ 2) = 1 / (2 * (q : ℝ)) := by field_simp
  have h5 : |(δ : ℝ) * ((a : ℝ) / (q : ℝ)) - k| ≤
      |(δ : ℝ) * α - k| + |(δ : ℝ)| * |α - (a : ℝ) / (q : ℝ)| := by
    rw [← abs_mul]
    calc _ = |((δ : ℝ) * α - k) - (δ : ℝ) * (α - (a : ℝ) / (q : ℝ))| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have h6 : 1 / (q : ℝ) ≤ |(δ : ℝ) * ((a : ℝ) / (q : ℝ)) - k| := by
    rw [h2]; exact div_le_div_of_nonneg_right h1 hqpos.le
  have h7 : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by field_simp
  linarith

private lemma vino_single_block {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (S : Finset ℕ) (hS_diam : ∀ d₁ ∈ S, ∀ d₂ ∈ S, 2 * |((d₁ : ℤ) - (d₂ : ℤ))| ≤ (q : ℤ))
    (M : ℝ) (hM : 0 ≤ M) (f : ℕ → ℝ) (hf0 : ∀ d ∈ S, 0 ≤ f d)
    (hfM : ∀ d ∈ S, ⌊2 * (q : ℝ) * |((d : ℕ) : ℝ) * α - round (((d : ℕ) : ℝ) * α)|⌋₊ = 0 → f d ≤ M)
    (hft : ∀ d ∈ S, f d * |((d : ℕ) : ℝ) * α - round (((d : ℕ) : ℝ) * α)| ≤ 1) :
    ∑ d ∈ S, f d ≤ 2 * (M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let z : ℕ → ℝ := fun d => (d : ℝ) * α - round ((d : ℝ) * α)
  let g : ℕ → Bool × ℕ := fun d => (decide (0 ≤ z d), ⌊2 * (q : ℝ) * |z d|⌋₊)
  let F : ℕ → ℝ := fun j => if j = 0 then M else 2 * (q : ℝ) / (j : ℝ)
  let T : Finset (Bool × ℕ) := (Finset.univ : Finset Bool) ×ˢ Finset.range (q + 1)
  have hmaps : ∀ d ∈ S, g d ∈ T := by
    intro d _
    simp only [T, g, mem_product, mem_univ, true_and, mem_range]
    rw [Nat.floor_lt (by positivity)]
    have hz : |z d| ≤ 1 / 2 := abs_sub_round _
    push_cast; nlinarith
  have hinj : Set.InjOn g (S : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    simp only [g, Prod.mk.injEq] at heq; obtain ⟨hs, hfl⟩ := heq
    by_contra hne
    have hsep := vino_spacing hq hcop hα (δ := (d₁ : ℤ) - (d₂ : ℤ))
      (k := round ((d₁ : ℝ) * α) - round ((d₂ : ℝ) * α))
      (by omega) (hS_diam d₁ (mem_coe.mp hd₁) d₂ (mem_coe.mp hd₂))
    have hzz : (((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℝ) * α -
        ((round ((d₁ : ℝ) * α) - round ((d₂ : ℝ) * α) : ℤ) : ℝ) = z d₁ - z d₂ := by
      dsimp only [z]; push_cast; ring
    rw [hzz] at hsep
    have hA1 := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * |z d₁| by positivity)
    have hA2 := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * |z d₂| by positivity)
    have hB1 := Nat.lt_floor_add_one (2 * (q : ℝ) * |z d₁|)
    have hB2 := Nat.lt_floor_add_one (2 * (q : ℝ) * |z d₂|)
    rw [hfl] at hA1 hB1
    have habs : |z d₁ - z d₂| = |(|z d₁| - |z d₂|)| := by
      by_cases h1 : 0 ≤ z d₁
      · have h2 : 0 ≤ z d₂ := by
          by_contra h2; simp only [h1, decide_true, h2, decide_false] at hs; exact absurd hs (by decide)
        rw [abs_of_nonneg h1, abs_of_nonneg h2]
      · have h2 : ¬ 0 ≤ z d₂ := by
          intro h2; simp only [h1, decide_true, h2, decide_false] at hs; exact absurd hs (by decide)
        push Not at h1 h2
        rw [abs_of_neg h1, abs_of_neg h2, show z d₁ - z d₂ = -(-z d₁ - -z d₂) by ring, abs_neg]
    have hlt : 2 * (q : ℝ) * |z d₁ - z d₂| < 1 := by
      rw [habs, ← abs_of_pos (show (0 : ℝ) < 2 * (q : ℝ) by positivity), ← abs_mul, abs_lt]
      constructor <;> nlinarith
    have : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by field_simp
    nlinarith
  have hfF : ∀ d ∈ S, f d ≤ F (g d).2 := by
    intro d hd; simp only [F, g]
    split_ifs with hj
    · exact hfM d hd hj
    · rw [le_div_iff₀ (by positivity)]
      have h1 := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * |z d| by positivity)
      calc f d * (⌊2 * (q : ℝ) * |z d|⌋₊ : ℝ) ≤ f d * (2 * (q : ℝ) * |z d|) :=
            mul_le_mul_of_nonneg_left h1 (hf0 d hd)
        _ = 2 * (q : ℝ) * (f d * |z d|) := by ring
        _ ≤ 2 * (q : ℝ) * 1 := mul_le_mul_of_nonneg_left (hft d hd) (by positivity)
        _ = 2 * (q : ℝ) := mul_one _
  have hsumF : ∑ j ∈ Finset.range (q + 1), F j ≤ M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    rw [Finset.sum_range_succ']
    have hF1 : ∀ j ∈ Finset.range q, F (j + 1) = 2 * (q : ℝ) * ((j + 1 : ℕ) : ℝ)⁻¹ := fun j _ => by
      simp only [F, Nat.add_one_ne_zero, ↓reduceIte, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hF1, ← Finset.mul_sum]
    have hH : ∑ j ∈ Finset.range q, ((j + 1 : ℕ) : ℝ)⁻¹ = (harmonic q : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [hH]; have := harmonic_le_one_add_log q
    have hF0 : F 0 = M := by simp [F]
    rw [hF0]; nlinarith
  have hF0 : ∀ j, 0 ≤ F j := fun j => by dsimp only [F]; split_ifs <;> positivity
  calc ∑ d ∈ S, f d ≤ ∑ d ∈ S, F (g d).2 := Finset.sum_le_sum hfF
    _ = ∑ t ∈ S.image g, F t.2 := (Finset.sum_image (f := fun t : Bool × ℕ => F t.2) hinj).symm
    _ ≤ ∑ t ∈ T, F t.2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmaps) fun t _ _ => hF0 t.2
    _ = 2 * ∑ j ∈ Finset.range (q + 1), F j := by
        dsimp only [T]; rw [Finset.sum_product]; simp [two_mul]
    _ ≤ 2 * (M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by linarith

/-- Type I minor-arc geometric-sum bound over `d ∈ Icc 1 D`. -/
lemma sum_geom_Icc_minor_le {N D q : ℕ} {a : ℤ} {α : ℝ}
    (hN : 1 ≤ N) (hD : 1 ≤ D) (hDN : D ≤ N) (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ d ∈ Finset.Icc 1 D, ‖∑ m ∈ Finset.Icc 1 (N / d), ee (((d : ℝ) * α) * (m : ℝ))‖ ≤
      4 * (N : ℝ) * (1 + Real.log (N : ℝ)) / (q : ℝ) +
      (4 * (q : ℝ) + 8 * (D : ℝ)) * (1 + Real.log (q : ℝ)) := by
  let f : ℕ → ℝ := fun d => ‖∑ m ∈ Finset.Icc 1 (N / d), ee (((d : ℝ) * α) * (m : ℝ))‖
  have hf0 : ∀ d, 0 ≤ f d := fun _ => norm_nonneg _
  have hf_triv : ∀ d, 1 ≤ d → f d ≤ (N : ℝ) / (d : ℝ) := fun d hd => by
    have h1 : f d ≤ ((N / d : ℕ) : ℝ) :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun m _ => le_of_eq (norm_ee _)).trans (by simp)
    have h2 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N d)
    exact h1.trans h2
  have hft : ∀ d, f d * |((d : ℕ) : ℝ) * α - round (((d : ℕ) : ℝ) * α)| ≤ 1 := fun d => by
    have hg := geom_sum_bound 1 (N / d) ((d : ℝ) * α)
    have hrew : ∑ m ∈ Finset.Icc 1 (N / d), ee (((d : ℝ) * α) * (m : ℝ)) =
        ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α)) :=
      Finset.sum_congr rfl fun m _ => by ring_nf
    dsimp only [f]; rw [hrew]
    nlinarith [norm_nonneg (∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α))),
      abs_nonneg ((d : ℝ) * α - round ((d : ℝ) * α))]
  let ℓ : ℕ := q / 2 + 1
  let B : ℕ := D / ℓ
  let blk : ℕ → Finset ℕ := fun b =>
    (Finset.Icc 1 D).filter (fun d => b * ℓ ≤ d ∧ d < (b + 1) * ℓ)
  have hpart : Finset.Icc 1 D = (Finset.range (B + 1)).biUnion blk := by
    ext d; simp only [blk, mem_biUnion, mem_range, mem_filter]
    constructor
    · intro hd
      have hdiv := Nat.div_add_mod d ℓ; have hmod := Nat.mod_lt d (by omega : 0 < ℓ)
      refine ⟨d / ℓ, Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hd).2), hd, ?_, ?_⟩
      · rw [mul_comm]; omega
      · rw [add_mul, one_mul, mul_comm]; omega
    · rintro ⟨_, _, hd, _, _⟩; exact hd
  have hdisj : Set.PairwiseDisjoint (Finset.range (B + 1) : Set ℕ) blk := by
    intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun d h1 h2 => hne ?_
    rcases (mem_filter.mp h1).2 with ⟨a1, c1⟩; rcases (mem_filter.mp h2).2 with ⟨a2, c2⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have : (b₁ + 1) * ℓ ≤ b₂ * ℓ := Nat.mul_le_mul_right ℓ h; omega
    · have : (b₂ + 1) * ℓ ≤ b₁ * ℓ := Nat.mul_le_mul_right ℓ h; omega
  have hdiam : ∀ b, ∀ d₁ ∈ blk b, ∀ d₂ ∈ blk b, 2 * |((d₁ : ℤ) - (d₂ : ℤ))| ≤ (q : ℤ) := by
    intro b d₁ h1 d₂ h2
    rcases (mem_filter.mp h1).2 with ⟨a1, c1⟩; rcases (mem_filter.mp h2).2 with ⟨a2, c2⟩
    have : (b + 1) * ℓ = b * ℓ + ℓ := by ring
    have habs : |((d₁ : ℤ) - (d₂ : ℤ))| ≤ (ℓ - 1 : ℕ) := by rw [abs_le]; constructor <;> omega
    omega
  have hblk0 : ∑ d ∈ blk 0, f d ≤ 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hno0 : ∀ d ∈ blk 0, 1 ≤ ⌊2 * (q : ℝ) * |((d : ℕ) : ℝ) * α - round (((d : ℕ) : ℝ) * α)|⌋₊ := by
      intro d hd
      have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
      have hdlt : d < ℓ := by have := (mem_filter.mp hd).2.2; simpa using this
      have hsep := vino_spacing hq hcop hα (δ := (d : ℤ)) (k := round ((d : ℝ) * α))
        (by omega) (by rw [abs_of_nonneg (by omega)]; omega)
      refine Nat.le_floor ?_
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hmul : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by field_simp
      have : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) ≤ 2 * (q : ℝ) * |(d : ℝ) * α - round ((d : ℝ) * α)| :=
        mul_le_mul_of_nonneg_left (by simpa using hsep) (by positivity)
      norm_num; linarith
    have h1 := vino_single_block hq hcop hα (blk 0) (hdiam 0) 0 le_rfl f (fun d _ => hf0 d)
      (fun d hd hj => by have := hno0 d hd; omega) (fun d _ => hft d)
    linarith
  have hblkb : ∀ b : ℕ, 1 ≤ b →
      ∑ d ∈ blk b, f d ≤ 4 * (N : ℝ) / ((b : ℝ) * (q : ℝ)) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    intro b hb
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have h1 := vino_single_block hq hcop hα (blk b) (hdiam b)
      (2 * (N : ℝ) / ((b : ℝ) * (q : ℝ))) (by positivity) f (fun d _ => hf0 d)
      (fun d hd _ => by
        have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hdb : b * ℓ ≤ d := (mem_filter.mp hd).2.1
        have h2ℓ : q ≤ 2 * ℓ := by dsimp only [ℓ]; omega
        have hbq : b * q ≤ 2 * d := by nlinarith
        have hbqR : (b : ℝ) * (q : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hbq
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        calc f d ≤ (N : ℝ) / (d : ℝ) := hf_triv d hd1
          _ = 2 * (N : ℝ) / (2 * (d : ℝ)) := by field_simp [hdR.ne']
          _ ≤ 2 * (N : ℝ) / ((b : ℝ) * (q : ℝ)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hbqR)
      (fun d _ => hft d)
    have h2 : 2 * (2 * (N : ℝ) / ((b : ℝ) * (q : ℝ)) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) =
        4 * (N : ℝ) / ((b : ℝ) * (q : ℝ)) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
    linarith
  rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_range_succ']
  have htail_sum :
      ∑ b ∈ Finset.range B, ∑ d ∈ blk (b + 1), f d ≤
        4 * (N : ℝ) * (1 + Real.log (N : ℝ)) / (q : ℝ) +
          8 * (D : ℝ) * (1 + Real.log (q : ℝ)) := by
    have h1 : ∑ b ∈ Finset.range B, ∑ d ∈ blk (b + 1), f d ≤
        ∑ b ∈ Finset.range B, (4 * (N : ℝ) / (((b + 1 : ℕ) : ℝ) * (q : ℝ)) +
          4 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
      Finset.sum_le_sum fun b _ => hblkb (b + 1) (by omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hharm : ∑ b ∈ Finset.range B, 4 * (N : ℝ) / (((b + 1 : ℕ) : ℝ) * (q : ℝ)) =
        (4 * (N : ℝ) / (q : ℝ)) * (harmonic B : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hBN : B ≤ N := (Nat.div_le_self D ℓ).trans hDN
    have hlogB : (harmonic B : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have hB1 := harmonic_le_one_add_log B
      rcases Nat.eq_zero_or_pos B with hB0 | hBpos
      · rw [hB0]; simp only [harmonic_zero, Rat.cast_zero]
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)]
      · have : Real.log (B : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast hBpos) (by exact_mod_cast hBN)
        linarith
    have hBq : (B : ℝ) * (q : ℝ) ≤ 2 * (D : ℝ) := by
      have h2ℓ : q ≤ 2 * ℓ := by dsimp only [ℓ]; omega
      have hBℓ : B * ℓ ≤ D := Nat.div_mul_le_self D ℓ
      have : B * q ≤ 2 * D := by nlinarith
      exact_mod_cast this
    have hlogq_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq)]
    have hterm1 : (4 * (N : ℝ) / (q : ℝ)) * (harmonic B : ℝ) ≤
        4 * (N : ℝ) * (1 + Real.log (N : ℝ)) / (q : ℝ) := by
      rw [show 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) / (q : ℝ) =
        (4 * (N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hlogB (by positivity)
    have hterm2 : (B : ℝ) * (4 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤ 8 * (D : ℝ) * (1 + Real.log (q : ℝ)) := by
      have : (B : ℝ) * (4 * (q : ℝ) * (1 + Real.log (q : ℝ))) = 4 * ((B : ℝ) * (q : ℝ)) * (1 + Real.log (q : ℝ)) := by ring
      rw [this]; nlinarith
    linarith
  linarith

end

end MrtTt2018
