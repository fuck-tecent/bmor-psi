import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.SparseBilinearCount

/-!
Layer 4 (Part 2b): Single-tuple `costAt` reduction and per-`c` 4-case combinatorial bounds
for Pascadi (2024) sparse-Fourier bilinear-difference exceptional Maass large sieve (`Contract 2`).

Exports:
- `bilValid`, `bilValid_dvd_rr'`, `bilValid_dvd_ss'`
- `bilDiff_costAt_le`: reduces `R15.costAt` at `q = c * u * v` to the `x, y`-free finite sum over `(w, r, r', k, l)`
- `B2N02_div_le_T1`, `B2D2N02_div_le_T1`
- `bilDiff_caseA_c_le`, `bilDiff_caseB_c_le`, `bilDiff_caseC1_c_le`, `bilDiff_caseC2_c_le`.
-/

noncomputable section

namespace Bfi47Spec.Bilinear

open Finset Filter MeasureTheory Set Real
open scoped UpperHalfPlane ComplexConjugate BigOperators

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse
open Bfi47Spec.Weighted
open Bfi47Spec.Watt

/-! ### 1. Periodicity of `R15Gram.packet` and congruence predicate `bilValid` -/

private theorem packet_point_add_int (ε : ℤ) (F : ℝ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ)
    {z y : ℝ} (k : ℤ) (hy : 0 < y) :
    R15Gram.packet ε F S c (R15Gram.point (z + (k : ℝ)) y) =
      R15Gram.packet ε F S c (R15Gram.point z y) := by
  rw [R15Gram.packet_point _ _ _ _ _ hy, R15Gram.packet_point _ _ _ _ _ hy]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  unfold cuspPhase
  have hexp :
      2 * ↑Real.pi * Complex.I * ↑(ε * (n : ℤ)) * ↑(z + (k : ℝ)) =
        2 * ↑Real.pi * Complex.I * ↑(ε * (n : ℤ)) * (z : ℂ) +
          ((ε * (n : ℤ) * k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Congruence predicate tying `(r, r', k, l)` to `w ∈ (ZMod (c * u * v))ˣ`. -/
def bilValid (scale c u v : ℕ) (ε : ℤ) [NeZero (c * u * v)]
    (w : (ZMod (c * u * v))ˣ) (r r' k l : ℤ) : Prop :=
  r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
  r + (c : ℤ) * k ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] ∧
  r' ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
  r' + (c : ℤ) * l ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)]

instance (scale c u v : ℕ) (ε : ℤ) [NeZero (c * u * v)]
    (w : (ZMod (c * u * v))ˣ) (r r' k l : ℤ) :
    Decidable (bilValid scale c u v ε w r r' k l) := by
  unfold bilValid; infer_instance

theorem bilValid_dvd_rr' {scale c u v : ℕ} {ε : ℤ} [NeZero (c * u * v)]
    {w : (ZMod (c * u * v))ˣ} {r r' k l : ℤ} (hε : |ε| = 1)
    (hv : bilValid scale c u v ε w r r' k l) :
    ((c * v : ℕ) : ℤ) ∣ r * r' + (scale : ℤ) ^ 2 := by
  have hε2 : ε * ε = 1 := by rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> decide
  have hmul : r * r' ≡ (ε * (scale : ℤ) * unitRep w) * (-ε * (scale : ℤ) * unitRep w⁻¹)
      [ZMOD ((c * v : ℕ) : ℤ)] := hv.1.mul hv.2.2.1
  have h1 : unitRep w * unitRep w⁻¹ ≡ 1 [ZMOD ((c * v : ℕ) : ℤ)] := by
    have hq := unitRep_mul_inv_modEq w
    exact hq.of_dvd ⟨(u : ℤ), by push_cast; ring⟩
  have h2 : (ε * (scale : ℤ) * unitRep w) * (-ε * (scale : ℤ) * unitRep w⁻¹) ≡
      -((scale : ℤ) ^ 2) [ZMOD ((c * v : ℕ) : ℤ)] := by
    have heq : (ε * (scale : ℤ) * unitRep w) * (-ε * (scale : ℤ) * unitRep w⁻¹) =
        -((scale : ℤ) ^ 2) * (unitRep w * unitRep w⁻¹) := by
      have : -(ε * ε) = -1 := by rw [hε2]
      calc
        (ε * (scale : ℤ) * unitRep w) * (-ε * (scale : ℤ) * unitRep w⁻¹)
            = -(ε * ε) * (scale : ℤ) ^ 2 * (unitRep w * unitRep w⁻¹) := by ring
        _ = -((scale : ℤ) ^ 2) * (unitRep w * unitRep w⁻¹) := by rw [hε2]; ring
    rw [heq]
    simpa only [mul_one] using (Int.ModEq.refl (-((scale : ℤ) ^ 2))).mul h1
  have htot := hmul.trans h2
  have hd := Int.modEq_iff_dvd.mp htot
  convert hd.neg_right using 1; ring

theorem bilValid_dvd_ss' {scale c u v : ℕ} {ε : ℤ} [NeZero (c * u * v)]
    {w : (ZMod (c * u * v))ˣ} {r r' k l : ℤ} (hε : |ε| = 1)
    (hv : bilValid scale c u v ε w r r' k l) :
    ((c * u : ℕ) : ℤ) ∣ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 := by
  have hε2 : ε * ε = 1 := by rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> decide
  have hmul : (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) ≡
      (ε * (scale : ℤ) * unitRep w) * (-ε * (scale : ℤ) * unitRep w⁻¹)
      [ZMOD ((c * u : ℕ) : ℤ)] := hv.2.1.mul hv.2.2.2
  have h1 : unitRep w * unitRep w⁻¹ ≡ 1 [ZMOD ((c * u : ℕ) : ℤ)] := by
    have hq := unitRep_mul_inv_modEq w
    exact hq.of_dvd ⟨(v : ℤ), by push_cast; ring⟩
  have h2 : (ε * (scale : ℤ) * unitRep w) * (-ε * (scale : ℤ) * unitRep w⁻¹) ≡
      -((scale : ℤ) ^ 2) [ZMOD ((c * u : ℕ) : ℤ)] := by
    have heq : (ε * (scale : ℤ) * unitRep w) * (-ε * (scale : ℤ) * unitRep w⁻¹) =
        -((scale : ℤ) ^ 2) * (unitRep w * unitRep w⁻¹) := by
      calc
        (ε * (scale : ℤ) * unitRep w) * (-ε * (scale : ℤ) * unitRep w⁻¹)
            = -(ε * ε) * (scale : ℤ) ^ 2 * (unitRep w * unitRep w⁻¹) := by ring
        _ = -((scale : ℤ) ^ 2) * (unitRep w * unitRep w⁻¹) := by rw [hε2]; ring
    rw [heq]
    simpa only [mul_one] using (Int.ModEq.refl (-((scale : ℤ) ^ 2))).mul h1
  have htot := hmul.trans h2
  have hd := Int.modEq_iff_dvd.mp htot
  convert hd.neg_right using 1; ring

/-! ### 2. Single-tuple `costAt` reduction to the `(w, r, r', k, l)` sum -/

/-- Re-index a single `(m₁, m₂)` grid sum at `z = x - sgn * unitRep w / q` into `(r, k)`. -/
private theorem grid_sum_le_rk_sum {T₀ scale c u v : ℕ} {B N₀ x : ℝ} {ε sgn : ℤ}
    [NeZero (c * u * v)] (w : (ZMod (c * u * v))ˣ)
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c)
    (hu1 : T₀ ^ 2 ≤ u) (hu2 : u ≤ 4 * T₀ ^ 2) (hv1 : T₀ ^ 2 ≤ v) (hv2 : v ≤ 4 * T₀ ^ 2)
    (hN1 : 1 ≤ N₀) (hε : |ε| = 1) (_hsgn : |sgn| = 1)
    (hx : |x| ≤ heightK / ((c * u * v : ℕ) : ℝ)) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    let q : ℕ := c * u * v
    let z : ℝ := x - (sgn : ℝ) * (unitRep w : ℝ) / (q : ℝ)
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (T₀ : ℤ) ^ 2)) (4 * (T₀ : ℤ) ^ 2)
    (∑ m₁ ∈ mBox (scale * u) ((ε : ℝ) * z), ∑ m₂ ∈ mBox (scale * v) ((ε : ℝ) * z),
      if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (T₀ : ℤ) ^ 2 then
        gapWeight B T₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
          (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
      else 0) ≤
    ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
      if r ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r + (c : ℤ) * k ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeight B T₀ k ^ 2 * radWeightQ N₀ scale c Q_lev r
      else 0 := by
  intro Q_lev q z R_max K_box
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  have hu_pos : 0 < u := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hu1
  have hv_pos : 0 < v := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hv1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq_le : (q : ℝ) ≤ 16 * (c : ℝ) * Q_lev := by
    have huR : (u : ℝ) ≤ 4 * (T₀ : ℝ) ^ 2 := by exact_mod_cast hu2
    have hvR : (v : ℝ) ≤ 4 * (T₀ : ℝ) ^ 2 := by exact_mod_cast hv2
    unfold q Q_lev; push_cast
    calc
      (c : ℝ) * (u : ℝ) * (v : ℝ) ≤ (c : ℝ) * (4 * (T₀ : ℝ) ^ 2) * (4 * (T₀ : ℝ) ^ 2) := by gcongr
      _ = 16 * (c : ℝ) * (T₀ : ℝ) ^ 4 := by ring
  have hU'1 : 1 ≤ scale * u := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale) hu_pos
  have hεR : |(ε : ℝ)| = 1 := by exact_mod_cast hε
  -- Map `φ (m₁, m₂) = (c * v * m₁ + ε * sgn * scale * unitRep w, u * m₂ - v * m₁)`.
  let φ : ℤ × ℤ → ℤ × ℤ := fun p =>
    (((c * v : ℕ) : ℤ) * p.1 + (ε * sgn) * (scale : ℤ) * unitRep w, (u : ℤ) * p.2 - (v : ℤ) * p.1)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab
    dsimp only [φ] at h1 h2
    have hcv_ne : (((c * v : ℕ) : ℤ)) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hc) hv_pos).ne'
    have hu_ne : (u : ℤ) ≠ 0 := by exact_mod_cast hu_pos.ne'
    have hp1 : a.1 = b.1 := mul_left_cancel₀ hcv_ne (by linarith)
    have hp2 : a.2 = b.2 := mul_left_cancel₀ hu_ne (by rw [hp1] at h2; linarith)
    exact Prod.ext hp1 hp2
  set Dom : Finset (ℤ × ℤ) :=
    (mBox (scale * u) ((ε : ℝ) * z) ×ˢ mBox (scale * v) ((ε : ℝ) * z)).filter
      (fun p => |(v : ℤ) * p.1 - (u : ℤ) * p.2| ≤ 4 * (T₀ : ℤ) ^ 2)
  set Cod : Finset (ℤ × ℤ) :=
    (Finset.Icc (-R_max) R_max ×ˢ K_box).filter (fun rk =>
      rk.1 ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
      rk.1 + (c : ℤ) * rk.2 ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)])
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_product', ← Finset.sum_filter]
  -- Bound each `p ∈ Dom` by `gapWeight² * radWeightQ` at `φ p`, and show `φ p ∈ Cod`.
  have hmaps : ∀ p ∈ Dom, φ p ∈ Cod := by
    intro p hp
    obtain ⟨hpB, hgap⟩ := Finset.mem_filter.mp hp
    have hm1 := (Finset.mem_product.mp hpB).1
    have hdiff : |((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)| ≤ 3 :=
      abs_mBox_div_sub_le hU'1 hm1
    have hratio : ((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ)) =
        ((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z) + (ε : ℝ) * x := by
      dsimp only [φ, z, q]
      push_cast
      have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu_pos.ne'
      have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
      field_simp [hscpos.ne', hcpos.ne', huR, hvR]
      ring
    have hr_abs : |((φ p).1 : ℝ)| ≤ 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev := by
      have h1 : |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ))| ≤ 4 * heightK := by
        rw [hratio]
        have hεx : |(ε : ℝ) * x| ≤ heightK := by
          rw [abs_mul, hεR, one_mul]
          exact hx.trans (div_le_self (by positivity) (by exact_mod_cast NeZero.pos q))
        exact (abs_add_le _ _).trans (by linarith)
      rw [abs_div, abs_of_pos (mul_pos hscpos hqpos), div_le_iff₀ (mul_pos hscpos hqpos)] at h1
      calc
        |((φ p).1 : ℝ)| ≤ 4 * heightK * ((scale : ℝ) * (q : ℝ)) := h1
        _ ≤ 4 * heightK * ((scale : ℝ) * (16 * (c : ℝ) * Q_lev)) := by gcongr
        _ = 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev := by ring
    have hr_mem : (φ p).1 ∈ Finset.Icc (-R_max) R_max := by
      have hcast : ((|(φ p).1| : ℤ) : ℝ) ≤ (R_max : ℝ) := by
        rw [Int.cast_abs]; exact hr_abs.trans (Int.le_ceil _)
      exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hcast))
    have hk_mem : (φ p).2 ∈ K_box := by
      dsimp only [φ, K_box]
      refine Finset.mem_Icc.mpr (abs_le.mp ?_)
      simpa only [abs_sub_comm] using hgap
    have hmod1 : (φ p).1 ≡ (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] := by
      dsimp only [φ]
      rw [Int.modEq_iff_dvd]
      refine ⟨-p.1, ?_⟩; ring
    have hmod2 : (φ p).1 + (c : ℤ) * (φ p).2 ≡
        (ε * sgn) * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] := by
      dsimp only [φ]
      rw [Int.modEq_iff_dvd]
      refine ⟨-p.2, ?_⟩; push_cast; ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr_mem, hk_mem⟩, hmod1, hmod2⟩
  have hterm (p : ℤ × ℤ) (hp : p ∈ Dom) :
      gapWeight B T₀ ((u : ℤ) * p.2 - (v : ℤ) * p.1) ^ 2 *
          (max 1 (N₀ * |((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2 ≤
        gapWeight B T₀ (φ p).2 ^ 2 * radWeightQ N₀ scale c Q_lev (φ p).1 := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    unfold radWeightQ
    split_ifs with hsm
    · exact (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ (le_max_left _ _)) 2).trans_eq (one_pow 2)
    · push Not at hsm
      have hratio : ((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z) =
          ((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ)) - (ε : ℝ) * x := by
        dsimp only [φ, z, q]; push_cast
        have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu_pos.ne'
        have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
        field_simp [hscpos.ne', hcpos.ne', huR, hvR]; ring
      rw [hratio]
      have hlower : |((φ p).1 : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_lev) ≤
          |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ)) - (ε : ℝ) * x| := by
        have htri : |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ))| - |(ε : ℝ) * x| ≤
            |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ)) - (ε : ℝ) * x| := abs_sub_abs_le_abs_sub _ _
        have h1 : |((φ p).1 : ℝ)| / (2 * (scale : ℝ) * (q : ℝ)) ≤
            |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ))| - |(ε : ℝ) * x| := by
          rw [abs_div, abs_of_pos (mul_pos hscpos hqpos), abs_mul, hεR, one_mul]
          have hkx : heightK / (q : ℝ) ≤ |((φ p).1 : ℝ)| / (2 * (scale : ℝ) * (q : ℝ)) := by
            rw [div_le_div_iff₀ hqpos (by positivity)]
            nlinarith
          have hhalf : |((φ p).1 : ℝ)| / ((scale : ℝ) * (q : ℝ)) -
              |((φ p).1 : ℝ)| / (2 * (scale : ℝ) * (q : ℝ)) =
              |((φ p).1 : ℝ)| / (2 * (scale : ℝ) * (q : ℝ)) := by
            field_simp [hscpos.ne', hqpos.ne']; ring
          linarith
        have h2 : |((φ p).1 : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_lev) ≤
            |((φ p).1 : ℝ)| / (2 * (scale : ℝ) * (q : ℝ)) := by
          refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
          calc
            2 * (scale : ℝ) * (q : ℝ) ≤ 2 * (scale : ℝ) * (16 * (c : ℝ) * Q_lev) := by gcongr
            _ = 32 * (scale : ℝ) * (c : ℝ) * Q_lev := by ring
        linarith
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl ?_)
      calc
        N₀ * |((φ p).1 : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_lev)
            = N₀ * (|((φ p).1 : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_lev)) := by ring
        _ ≤ N₀ * |((φ p).1 : ℝ) / ((scale : ℝ) * (q : ℝ)) - (ε : ℝ) * x| :=
          mul_le_mul_of_nonneg_left hlower hNpos.le
  calc
    ∑ p ∈ Dom, gapWeight B T₀ ((u : ℤ) * p.2 - (v : ℤ) * p.1) ^ 2 *
        (max 1 (N₀ * |((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
        ≤ ∑ p ∈ Dom, gapWeight B T₀ (φ p).2 ^ 2 * radWeightQ N₀ scale c Q_lev (φ p).1 :=
      Finset.sum_le_sum hterm
    _ = ∑ rk ∈ Dom.image φ, gapWeight B T₀ rk.2 ^ 2 * radWeightQ N₀ scale c Q_lev rk.1 :=
      (Finset.sum_image (f := fun rk : ℤ × ℤ =>
        gapWeight B T₀ rk.2 ^ 2 * radWeightQ N₀ scale c Q_lev rk.1)
        (fun a _ b _ h => hφ_inj h)).symm
    _ ≤ ∑ rk ∈ Cod, gapWeight B T₀ rk.2 ^ 2 * radWeightQ N₀ scale c Q_lev rk.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun rk _ _ => mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le)

/-- Single-tuple `costAt` bound at `q = c * u * v`: eliminates both the `x`- and `y`-integrals
and yields a purely combinatorial sum over `(w, r, r', k, l)`. -/
theorem bilDiff_costAt_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β U d : ℝ}
    {T₀ scale c u v : ℕ} {ε : ℤ} [NeZero (c * u * v)]
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c)
    (hu1 : T₀ ^ 2 ≤ u) (hu2 : u ≤ 4 * T₀ ^ 2) (hv1 : T₀ ^ 2 ≤ v) (hv2 : v ≤ 4 * T₀ ^ 2)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2)
    (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw) (hU : |U| ≤ 4) (hd : 0 < d) (hε : |ε| = 1)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    let Z : ℝ := bilPacketConst * Kχ * Kw ^ 2 * phaseFactor B N₀ α β scale T₀ *
      (B * N₀ / ((scale : ℝ) * (T₀ : ℝ) ^ 2))
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (T₀ : ℤ) ^ 2)) (4 * (T₀ : ℤ) ^ 2)
    let s : ℍ → ℂ := R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
      (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v)
    R15.costAt s s (lowHeight d N₀) (2 * highHeight d N₀) (c * u * v) ≤
      36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ *
        ∑ w : (ZMod (c * u * v))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c u v ε w r r' k l then
                gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
              else 0 := by
  intro Q_lev Z R_max K_box s
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  set a := lowHeight d N₀
  set b := 2 * highHeight d N₀
  set q := c * u * v
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_ge : (c : ℝ) * Q_lev ≤ (q : ℝ) := by
    unfold q Q_lev; push_cast
    have huR : (T₀ : ℝ) ^ 2 ≤ (u : ℝ) := by exact_mod_cast hu1
    have hvR : (T₀ : ℝ) ^ 2 ≤ (v : ℝ) := by exact_mod_cast hv1
    calc
      (c : ℝ) * (T₀ : ℝ) ^ 4 = (c : ℝ) * (T₀ : ℝ) ^ 2 * (T₀ : ℝ) ^ 2 := by ring
      _ ≤ (c : ℝ) * (u : ℝ) * (v : ℝ) := by gcongr
  obtain ⟨ha, hab, hlog_le⟩ := R15.broad_heights hd hNpos
  have hba : b ≤ heightK ^ 2 * a := two_highHeight_le_heightK_sq hd hNpos
  have hZ_nn : 0 ≤ Z := by
    have := bilPacketConst_pos
    have := one_le_phaseFactor (B := B) (N₀ := N₀) (α := α) (β := β) (scale := scale) (T₀ := T₀)
      (by linarith) hNpos.le
    unfold Z; positivity
  -- Show `s` is continuous and supported on `[a, b]`.
  have hs_cont : Continuous s :=
    R15Gram.packet_continuous ε (R15Spec.profile_smooth U hd).continuous _ _
  have hs_eq_band : s = R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand N₀)
      (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) := by
    funext z
    unfold s R15Gram.packet
    symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
      exact Finset.mem_Icc.mpr ⟨by
        have : (0 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this, Nat.le_floor h2⟩
    · intro m hm hnot
      have hnot_mem : (m : ℝ) / N₀ ∉ Set.Icc (1 / 2 : ℝ) 2 := by
        intro hmem; apply hnot
        refine (R15.mem_leftBand hNpos).mpr ⟨?_, ?_⟩
        · have := (le_div_iff₀ hNpos).mp hmem.1; linarith
        · have := (div_le_iff₀ hNpos).mp hmem.2; linarith
      unfold bilDiffCoeff
      rw [hχ_supp _ hnot_mem, zero_mul, zero_mul]
  have hs_supp : R15Gram.Supported s a b :=
    hs_eq_band ▸ R15Gram.packet_supported ε
      (R15.broad_scaled U hd hNpos fun _ hm => (R15.mem_leftBand hNpos).mp hm) _
  -- Define `F(w)` as the product of the two `(r, k)` and `(r', l)` sums.
  let F1 (w : (ZMod q)ˣ) : ℝ :=
    ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
      if r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r + (c : ℤ) * k ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeight B T₀ k ^ 2 * radWeightQ N₀ scale c Q_lev r
      else 0
  let F2 (w : (ZMod q)ˣ) : ℝ :=
    ∑ r' ∈ Finset.Icc (-R_max) R_max, ∑ l ∈ K_box,
      if r' ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r' + (c : ℤ) * l ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeight B T₀ l ^ 2 * radWeightQ N₀ scale c Q_lev r'
      else 0
  have hF1_nn (w : (ZMod q)ˣ) : 0 ≤ F1 w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  have hF2_nn (w : (ZMod q)ˣ) : 0 ≤ F2 w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  -- Product identity `F1 w * F2 w = ∑ r, ∑ r', ∑ k, ∑ l, if bilValid ...`.
  have hF_prod (w : (ZMod q)ˣ) :
      F1 w * F2 w =
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            if bilValid scale c u v ε w r r' k l then
              gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
            else 0 := by
    unfold F1 F2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold bilValid
    by_cases h1 : r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
        r + (c : ℤ) * k ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)]
    · by_cases h2 : r' ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
          r' + (c : ℤ) * l ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)]
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2.1, h2.2⟩]; ring
      · rw [ite_eq_left h1, ite_eq_right h2, mul_zero,
          ite_eq_right (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
  -- For each `w` and `y ∈ Icc a b`, bound `∫ x, mixedKernel s s q w y x ≤ y * heightK * Z² * (2 * heightK / q) * (F1 w * F2 w)`.
  have hx_int (w : (ZMod q)ˣ) (y : ℝ) (hy : y ∈ Set.Icc a b) :
      (∫ x, R15Gram.mixedKernel s s q w y x) ≤
        y * heightK * Z ^ 2 * (2 * heightK / (q : ℝ)) * (F1 w * F2 w) := by
    have hypos : 0 < y := ha.trans_le hy.1
    set Lx : ℝ := heightK / (q : ℝ)
    have hLx_pos : 0 < Lx := div_pos (by linarith) hqpos
    let Mval : ℝ := y * heightK * Z ^ 2 * (F1 w * F2 w)
    have hMval_nn : 0 ≤ Mval := mul_nonneg (by positivity) (mul_nonneg (hF1_nn w) (hF2_nn w))
    let maj (x : ℝ) : ℝ := (Set.Icc (-Lx) Lx).indicator (fun _ => Mval) x
    have hint_k : Integrable (R15Gram.mixedKernel s s q w y) :=
      R15Gram.mixed_integrable ha hs_cont hs_cont hs_supp hs_supp w hypos
    have hint_maj : Integrable maj :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hmono : (∫ x, R15Gram.mixedKernel s s q w y x) ≤ ∫ x, maj x := by
      refine integral_mono hint_k hint_maj fun x => ?_
      by_cases hpos : 0 < R15Gram.mixedKernel s s q w y x
      · set Δ := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
        have hΔpos : 0 < Δ := by unfold Δ; positivity
        have hyΔ : y / Δ ∈ Set.Icc a b := by
          by_contra hne
          have h0 := hs_supp (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))
            (by rw [R15Gram.point_im _ (div_pos hypos hΔpos)]; exact hne)
          change 0 < ‖s _‖ * ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ at hpos
          simp [h0] at hpos
        have hret := R15.return_of_band ha hqpos hK1 hba hy hyΔ
        have hx1 : |x| ≤ Lx := by
          have h1 := hret.hx; rw [abs_mul, abs_of_pos hqpos] at h1; exact (le_div_iff₀' hqpos).mpr h1
        have hx2 : |x / Δ| ≤ Lx := by
          have h1 := hret.ht; rw [abs_mul, abs_of_pos hqpos] at h1; exact (le_div_iff₀' hqpos).mpr h1
        have hΔ_inv : Δ⁻¹ ≤ heightK ^ 2 := by
          have h1 : y / Δ ≤ heightK ^ 2 * y :=
            hyΔ.2.trans (hba.trans (mul_le_mul_of_nonneg_left hy.1 (sq_nonneg heightK)))
          rw [div_eq_mul_inv] at h1
          exact le_of_mul_le_mul_left (show y * Δ⁻¹ ≤ y * heightK ^ 2 by linarith) hypos
        have hsqrt_prod : Real.sqrt y * Real.sqrt (y / Δ) ≤ y * heightK := by
          rw [Real.sqrt_div hypos.le, mul_div_assoc', ← sq (Real.sqrt y), Real.sq_sqrt hypos.le,
            div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hypos.le
          rw [← Real.sqrt_inv]
          exact (Real.sqrt_le_sqrt hΔ_inv).trans_eq (Real.sqrt_sq (by linarith))
        -- Shift `shift q w` to `unitRep w / q` using `packet_point_add_int`.
        obtain ⟨k₁, hk₁⟩ := shift_sub_unitRep_div w
        obtain ⟨k₂, hk₂⟩ := shift_sub_unitRep_div w⁻¹
        have hs1_eq : s (R15Gram.point (x - R15Gram.shift q w) y) =
            s (R15Gram.point (x - (unitRep w : ℝ) / (q : ℝ)) y) := by
          have harg : x - R15Gram.shift q w = (x - (unitRep w : ℝ) / (q : ℝ)) + ((-k₁ : ℤ) : ℝ) := by
            push_cast; linarith
          rw [harg]
          exact packet_point_add_int _ _ _ _ (-k₁) hypos
        have hs2_eq : s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ)) =
            s (R15Gram.point (-(x / Δ) - (-1 : ℤ) * (unitRep w⁻¹ : ℝ) / (q : ℝ)) (y / Δ)) := by
          have harg : R15Gram.shift q w⁻¹ - x / Δ =
              (-(x / Δ) - ((-1 : ℤ) : ℝ) * (unitRep w⁻¹ : ℝ) / (q : ℝ)) + (k₂ : ℝ) := by
            push_cast
            rw [neg_mul, one_mul, neg_div, sub_neg_eq_add]
            linarith
          rw [harg]
          exact packet_point_add_int _ _ _ _ k₂ (div_pos hypos hΔpos)
        have hb1 : ‖s (R15Gram.point (x - R15Gram.shift q w) y)‖ ≤ Real.sqrt y * Z * F1 w := by
          rw [hs1_eq]
          have hpk := bilDiff_packet_bound (α := α) (β := β)
            (z := x - (1 : ℤ) * (unitRep w : ℝ) / (q : ℝ))
            (ε := ε) hT₀ hscale hu1 hu2 hv1 hv2 hB hN1 hN2 hKχ hKw hU hd hypos
            hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
          have hgrid := grid_sum_le_rk_sum (B := B) (N₀ := N₀) (x := x) (ε := ε) (sgn := 1) w
            hT₀ hscale hc hu1 hu2 hv1 hv2 hN1 hε (by decide) hx1
          simp only [Int.cast_one, one_mul, mul_one] at hpk hgrid
          exact hpk.trans (mul_le_mul_of_nonneg_left hgrid (mul_nonneg (Real.sqrt_nonneg y) hZ_nn))
        have hb2 : ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ ≤
            Real.sqrt (y / Δ) * Z * F2 w := by
          rw [hs2_eq]
          have hpk := bilDiff_packet_bound (α := α) (β := β)
            (z := -(x / Δ) - (-1 : ℤ) * (unitRep w⁻¹ : ℝ) / (q : ℝ))
            (ε := ε) hT₀ hscale hu1 hu2 hv1 hv2 hB hN1 hN2 hKχ hKw hU hd (div_pos hypos hΔpos)
            hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
          have hgrid := grid_sum_le_rk_sum (B := B) (N₀ := N₀) (x := -(x / Δ)) (ε := ε) (sgn := -1) w⁻¹
            hT₀ hscale hc hu1 hu2 hv1 hv2 hN1 hε (by decide) (by simpa only [abs_neg, Lx, q] using hx2)
          have heq_f2 :
              (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
                if r ≡ ε * -1 * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
                   r + (c : ℤ) * k ≡ ε * -1 * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)] then
                  gapWeight B T₀ k ^ 2 * radWeightQ N₀ scale c Q_lev r
                else 0) = F2 w := by
            unfold F2; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
            have hneg : ε * -1 * (scale : ℤ) * unitRep w⁻¹ = -ε * (scale : ℤ) * unitRep w⁻¹ := by ring
            rw [hneg]
          dsimp only at hgrid
          rw [heq_f2] at hgrid
          exact hpk.trans (mul_le_mul_of_nonneg_left hgrid (mul_nonneg (Real.sqrt_nonneg _) hZ_nn))
        unfold maj
        rw [Set.indicator_of_mem (abs_le.mp hx1)]
        change ‖s (R15Gram.point (x - R15Gram.shift q w) y)‖ *
            ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ ≤ Mval
        calc
          _ ≤ (Real.sqrt y * Z * F1 w) * (Real.sqrt (y / Δ) * Z * F2 w) :=
            mul_le_mul hb1 hb2 (norm_nonneg _) ((norm_nonneg _).trans hb1)
          _ = (Real.sqrt y * Real.sqrt (y / Δ)) * (Z ^ 2 * (F1 w * F2 w)) := by ring
          _ ≤ (y * heightK) * (Z ^ 2 * (F1 w * F2 w)) :=
            mul_le_mul_of_nonneg_right hsqrt_prod (mul_nonneg (sq_nonneg Z) (mul_nonneg (hF1_nn w) (hF2_nn w)))
          _ = Mval := by unfold Mval; ring
      · have h0 : R15Gram.mixedKernel s s q w y x ≤ 0 := le_of_not_gt hpos
        exact h0.trans (Set.indicator_nonneg (fun _ _ => hMval_nn) x)
    refine hmono.trans ?_
    unfold maj
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    unfold Mval Lx
    ring_nf
    exact le_rfl
  -- Integrate over `y ∈ [a, b]` using `∫_{a}^{b} y⁻¹ dy = log (b / a) ≤ 18`.
  have hy_int (w : (ZMod q)ˣ) :
      (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ * (F1 w * F2 w) := by
    have hf := R15Gram.mixed_orbital_integrable ha hs_cont hs_cont hs_supp hs_supp w
    set Cw : ℝ := heightK * Z ^ 2 * (2 * heightK / (q : ℝ)) * (F1 w * F2 w)
    have hCw_nn : 0 ≤ Cw := mul_nonneg (by positivity) (mul_nonneg (hF1_nn w) (hF2_nn w))
    have hcont_inv : ContinuousOn (fun y : ℝ => y⁻¹) (Set.Icc a b) :=
      continuousOn_inv₀.mono fun y hy => (ha.trans_le hy.1).ne'
    have hint_inv : IntegrableOn (fun y : ℝ => Cw * y⁻¹) (Set.Icc a b) :=
      (continuousOn_const.mul hcont_inv).integrableOn_Icc
    have hmono_y :
        (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
          ∫ y in Set.Icc a b, Cw * y⁻¹ := by
      refine integral_mono_ae hf hint_inv ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hypos : 0 < y := ha.trans_le hy.1
      have hx := hx_int w y hy
      refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
      unfold Cw
      field_simp [hypos.ne', hqpos.ne']
    have hlog_eq : (∫ y in Set.Icc a b, y⁻¹) = Real.log (b / a) := by
      have h1 : (∫ y in Set.Icc a b, y⁻¹) = ∫ y in a..b, y⁻¹ := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
          integral_Icc_eq_integral_Ioo]
      rw [h1]
      have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt Real.log y⁻¹ y := by
        intro y hy
        rw [Set.uIcc_of_le hab] at hy
        exact Real.hasDerivAt_log (ha.trans_le hy.1).ne'
      have hint : IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b := by
        have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (Set.uIcc a b) :=
          continuousOn_id.inv₀ fun y hy => by
            rw [Set.uIcc_of_le hab] at hy
            exact (ha.trans_le hy.1).ne'
        exact hcont.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        Real.log_div (ha.trans_le hab).ne' ha.ne']
    refine hmono_y.trans ?_
    rw [integral_const_mul, hlog_eq]
    have hq_inv : (q : ℝ)⁻¹ ≤ ((c : ℝ) * Q_lev)⁻¹ := inv_anti₀ (by positivity) hq_ge
    have hK_le : heightK ^ 2 ≤ heightK ^ 3 := by
      rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hK1
    have hFF : 0 ≤ F1 w * F2 w := mul_nonneg (hF1_nn w) (hF2_nn w)
    calc
      Cw * Real.log (b / a)
          = Real.log (b / a) * (2 * heightK ^ 2 * Z ^ 2 * (q : ℝ)⁻¹ * (F1 w * F2 w)) := by
            unfold Cw; ring
      _ ≤ 18 * (2 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ * (F1 w * F2 w)) := by
            gcongr
      _ = 36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ * (F1 w * F2 w) := by ring
  unfold R15.costAt
  refine (Finset.sum_le_sum fun w _ => hy_int w).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ => hF_prod w

/-! ### 3. Combinatorial helpers for the 4-case tuple-averaged off-diagonal sum -/

/-- Unified tuple fiber bound: for `Uset, Vset ⊆ [T₀², 4 T₀²]`, at most
`Uset.card * Vset.card * τ_div²` tuples `τ ∈ Tuples` have `(u τ, v τ) ∈ Uset × Vset`. -/
private theorem card_tuples_uv_mem_le {T₀ X τ_div : ℕ} (hT₀ : 1 ≤ T₀) (hX : 4 * T₀ ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div)
    (Tuples : Finset (ℕ × ℕ × ℕ × ℕ)) (Uset Vset : Finset ℕ)
    (hU : Uset ⊆ Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2))
    (hV : Vset ⊆ Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)) :
    (Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 ∈ Uset ∧ τ.1 * τ.2.2.1 ∈ Vset)).card ≤
      Uset.card * Vset.card * τ_div ^ 2 := by
  let F := Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 ∈ Uset ∧ τ.1 * τ.2.2.1 ∈ Vset)
  have hmaps : ∀ τ ∈ F, (τ.2.1 * τ.2.2.2, τ.1 * τ.2.2.1) ∈ Uset ×ˢ Vset := fun τ hτf =>
    Finset.mem_product.mpr (Finset.mem_filter.mp hτf).2
  have hfib_sum : F.card =
      ∑ p ∈ Uset ×ˢ Vset, (F.filter (fun τ => (τ.2.1 * τ.2.2.2, τ.1 * τ.2.2.1) = p)).card := by
    have h1 := Finset.sum_fiberwise_of_maps_to (f := fun _ : ℕ × ℕ × ℕ × ℕ => (1 : ℕ)) hmaps
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h1.symm
  rw [hfib_sum]
  have heach (p : ℕ × ℕ) (hp : p ∈ Uset ×ˢ Vset) :
      (F.filter (fun τ => (τ.2.1 * τ.2.2.2, τ.1 * τ.2.2.1) = p)).card ≤ τ_div ^ 2 := by
    have hpU := Finset.mem_Icc.mp (hU (Finset.mem_product.mp hp).1)
    have hpV := Finset.mem_Icc.mp (hV (Finset.mem_product.mp hp).2)
    have hsub : F.filter (fun τ => (τ.2.1 * τ.2.2.2, τ.1 * τ.2.2.1) = p) ⊆
        Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 = p.1 ∧ τ.1 * τ.2.2.1 = p.2) := by
      intro τ hτf
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hτf
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, Prod.ext_iff.mp h2⟩
    exact (Finset.card_le_card hsub).trans (card_tuples_uv_le hT₀ hX hτ Tuples hpU.1 hpU.2 hpV.1 hpV.2)
  refine (Finset.sum_le_sum heach).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_product]

private theorem card_tuples_box_le {T₀ : ℕ} (hT₀ : 1 ≤ T₀)
    (Tuples : Finset (ℕ × ℕ × ℕ × ℕ))
    (hTuples : ∀ τ ∈ Tuples,
      T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
      T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
      (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1)) :
    (Tuples.card : ℝ) ≤ 16 * (T₀ : ℝ) ^ 4 := by
  set I := Finset.Icc T₀ (2 * T₀)
  have hsub : Tuples ⊆ I ×ˢ (I ×ˢ (I ×ˢ I)) := by
    intro τ hτm
    have h := hTuples τ hτm
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2.1⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
          Finset.mem_Icc.mpr ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩⟩⟩⟩
  have hc : Tuples.card ≤ (T₀ + 1) ^ 4 := by
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product, I, Nat.card_Icc, show 2 * T₀ + 1 - T₀ = T₀ + 1 by omega]
    ring_nf; rfl
  have hT1 : (T₀ : ℝ) + 1 ≤ 2 * (T₀ : ℝ) := by
    have : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
    linarith
  have hcast : (Tuples.card : ℝ) ≤ ((T₀ : ℝ) + 1) ^ 4 := by exact_mod_cast hc
  exact hcast.trans ((pow_le_pow_left₀ (by positivity) hT1 4).trans_eq (by ring))

private theorem card_units_bilValid_le {scale c u v : ℕ} {ε : ℤ} [NeZero (c * u * v)]
    (hc : 1 ≤ c) (hcop : u.Coprime v) (hscale : 1 ≤ scale) (hε : |ε| = 1) (r r' k l : ℤ) :
    ((Finset.univ : Finset (ZMod (c * u * v))ˣ).filter
      (fun w => bilValid scale c u v ε w r r' k l)).card ≤ scale := by
  have hsub :
      (Finset.univ : Finset (ZMod (c * u * v))ˣ).filter (fun w => bilValid scale c u v ε w r r' k l) ⊆
      (Finset.univ : Finset (ZMod (c * u * v))ˣ).filter (fun w =>
        r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
        r + (c : ℤ) * k ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)]) := by
    intro w hw
    have hv := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hv.1, hv.2.1⟩
  exact (Finset.card_le_card hsub).trans (card_units_congruence_le hc hcop hscale hε)

private theorem natAbs_Mv_le {scale : ℕ} {r r' : ℤ} {R_max : ℤ}
    (hR : 0 ≤ R_max) (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max) :
    (r * r' + (scale : ℤ) ^ 2).natAbs ≤ R_max.toNat ^ 2 + scale ^ 2 := by
  have h1 := Finset.mem_Icc.mp hr
  have h2 := Finset.mem_Icc.mp hr'
  have ha1 : r.natAbs ≤ R_max.toNat := by omega
  have ha2 : r'.natAbs ≤ R_max.toNat := by omega
  have htri : (r * r' + (scale : ℤ) ^ 2).natAbs ≤ (r * r').natAbs + ((scale : ℤ) ^ 2).natAbs :=
    Int.natAbs_add_le _ _
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at htri
  exact htri.trans (Nat.add_le_add ((Nat.mul_le_mul ha1 ha2).trans_eq (sq _).symm) le_rfl)

private theorem natAbs_Mu_le {scale c T₀ : ℕ} {r r' k l : ℤ} {R_max : ℤ}
    (hR_ge : 4 * (c : ℤ) * (T₀ : ℤ) ^ 2 ≤ R_max)
    (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
    (hk : k ∈ Finset.Icc (-(4 * (T₀ : ℤ) ^ 2)) (4 * (T₀ : ℤ) ^ 2))
    (hl : l ∈ Finset.Icc (-(4 * (T₀ : ℤ) ^ 2)) (4 * (T₀ : ℤ) ^ 2)) :
    ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2).natAbs ≤
      4 * R_max.toNat ^ 2 + scale ^ 2 := by
  have h1 := Finset.mem_Icc.mp hr
  have h2 := Finset.mem_Icc.mp hr'
  have hk' := Finset.mem_Icc.mp hk
  have hl' := Finset.mem_Icc.mp hl
  have hc_nn : (0 : ℤ) ≤ (c : ℤ) := Nat.cast_nonneg c
  have hck1 : -R_max ≤ (c : ℤ) * k := by nlinarith
  have hck2 : (c : ℤ) * k ≤ R_max := by nlinarith
  have hcl1 : -R_max ≤ (c : ℤ) * l := by nlinarith
  have hcl2 : (c : ℤ) * l ≤ R_max := by nlinarith
  have hs1 : (r + (c : ℤ) * k).natAbs ≤ 2 * R_max.toNat := by omega
  have hs2 : (r' + (c : ℤ) * l).natAbs ≤ 2 * R_max.toNat := by omega
  have htri := Int.natAbs_add_le ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l)) ((scale : ℤ) ^ 2)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at htri
  exact htri.trans (Nat.add_le_add
    ((Nat.mul_le_mul hs1 hs2).trans_eq (by ring)) le_rfl)

/-- Algebraic domination: `B² N₀² / (scale * Q_lev) ≤ 4096 * scale * T₁`. -/
theorem B2N02_div_le_T1 {T₀ scale : ℕ} {B N₀ : ℝ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B) (hB2 : B ≤ 4 * (T₀ : ℝ) ^ 2)
    (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    B ^ 2 * N₀ ^ 2 / ((scale : ℝ) * Q_lev) ≤
      4096 * (scale : ℝ) * (Q_lev * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2))) := by
  intro Q_lev
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hBpos : 0 < B := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hQpos : 0 < Q_lev := by unfold Q_lev; positivity
  have hB2_le : B ^ 2 ≤ 16 * Q_lev := by
    unfold Q_lev
    exact (pow_le_pow_left₀ hBpos.le hB2 2).trans_eq (by ring)
  rcases le_total 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) with h1 | h2
  · rw [min_eq_left h1, mul_one]
    have hN2_sq : N₀ ^ 2 ≤ 256 * (scale : ℝ) ^ 2 * B ^ 2 * Q_lev := by
      unfold Q_lev
      exact (pow_le_pow_left₀ hNpos.le hN2 2).trans_eq (by ring)
    calc
      B ^ 2 * N₀ ^ 2 / ((scale : ℝ) * Q_lev)
          ≤ B ^ 2 * (256 * (scale : ℝ) ^ 2 * B ^ 2 * Q_lev) / ((scale : ℝ) * Q_lev) := by gcongr
      _ = 256 * (scale : ℝ) * B ^ 2 * B ^ 2 := by field_simp [hscpos.ne', hQpos.ne']
      _ ≤ 256 * (scale : ℝ) * (16 * Q_lev) * B ^ 2 := by gcongr
      _ = 4096 * (scale : ℝ) * (Q_lev * B ^ 2) := by ring
  · rw [min_eq_right h2]
    have hN_le : N₀ ≤ (scale : ℝ) * B * (T₀ : ℝ) ^ 2 := (div_le_one (by positivity)).mp h2
    calc
      B ^ 2 * N₀ ^ 2 / ((scale : ℝ) * Q_lev)
          = B ^ 2 * N₀ * N₀ / ((scale : ℝ) * Q_lev) := by ring
      _ ≤ B ^ 2 * ((scale : ℝ) * B * (T₀ : ℝ) ^ 2) * N₀ / ((scale : ℝ) * Q_lev) := by gcongr
      _ = B ^ 2 * (B * (T₀ : ℝ) ^ 2 * N₀ / Q_lev) := by field_simp [hscpos.ne', hQpos.ne']
      _ ≤ (16 * Q_lev) * (B * (T₀ : ℝ) ^ 2 * N₀ / Q_lev) := by gcongr
      _ = 16 * (B * (T₀ : ℝ) ^ 2 * N₀) := by field_simp [hQpos.ne']
      _ ≤ 4096 * (B * (T₀ : ℝ) ^ 2 * N₀) := by nlinarith [show 0 ≤ B * (T₀ : ℝ) ^ 2 * N₀ by positivity]
      _ = 4096 * (scale : ℝ) * (Q_lev * B ^ 2 * (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2))) := by
        unfold Q_lev; field_simp [hscpos.ne', hBpos.ne', hT0pos.ne']

/-- Algebraic domination: `B² D_g² N₀² / (scale * T₀⁶) ≤ 4096 * scale * T₁`. -/
theorem B2D2N02_div_le_T1 {T₀ scale : ℕ} {B N₀ : ℝ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B) (hB2 : B ≤ 4 * (T₀ : ℝ) ^ 2)
    (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    let D_g : ℝ := max 1 ((T₀ : ℝ) ^ 2 / B)
    B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) * (T₀ : ℝ) ^ 6) ≤
      4096 * (scale : ℝ) * (Q_lev * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2))) := by
  intro Q_lev D_g
  have hT0_1 : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by linarith
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hBpos : 0 < B := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hBD : B * D_g ≤ 4 * (T₀ : ℝ) ^ 2 := by
    unfold D_g
    rw [mul_max_of_nonneg _ _ hBpos.le, mul_one, mul_div_cancel₀ _ hBpos.ne']
    exact max_le hB2 (by nlinarith)
  have hBD2 : B ^ 2 * D_g ^ 2 ≤ 16 * (T₀ : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by unfold D_g; positivity) hBD 2
    linarith [show (B * D_g) ^ 2 = B ^ 2 * D_g ^ 2 by ring,
      show (4 * (T₀ : ℝ) ^ 2) ^ 2 = 16 * (T₀ : ℝ) ^ 4 by ring]
  have hstep : B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) * (T₀ : ℝ) ^ 6) ≤
      16 * (N₀ ^ 2 / ((scale : ℝ) * (T₀ : ℝ) ^ 2)) := by
    calc
      B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) * (T₀ : ℝ) ^ 6)
          ≤ (16 * (T₀ : ℝ) ^ 4) * N₀ ^ 2 / ((scale : ℝ) * (T₀ : ℝ) ^ 6) := by gcongr
      _ = 16 * (N₀ ^ 2 / ((scale : ℝ) * (T₀ : ℝ) ^ 2)) := by field_simp [hscpos.ne', hT0pos.ne']
  refine hstep.trans ?_
  rcases le_total 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) with h1 | h2
  · rw [min_eq_left h1, mul_one]
    have hN2_sq : N₀ ^ 2 ≤ 256 * (scale : ℝ) ^ 2 * B ^ 2 * (T₀ : ℝ) ^ 4 :=
      (pow_le_pow_left₀ hNpos.le hN2 2).trans_eq (by ring)
    have hT2_le_T4 : (T₀ : ℝ) ^ 2 ≤ Q_lev := by
      unfold Q_lev
      have : (1 : ℝ) ≤ (T₀ : ℝ) ^ 2 := one_le_pow₀ hT0_1
      nlinarith [sq_nonneg (T₀ : ℝ)]
    calc
      16 * (N₀ ^ 2 / ((scale : ℝ) * (T₀ : ℝ) ^ 2))
          ≤ 16 * ((256 * (scale : ℝ) ^ 2 * B ^ 2 * (T₀ : ℝ) ^ 4) / ((scale : ℝ) * (T₀ : ℝ) ^ 2)) := by gcongr
      _ = 4096 * (scale : ℝ) * ((T₀ : ℝ) ^ 2 * B ^ 2) := by field_simp [hscpos.ne', hT0pos.ne']; ring
      _ ≤ 4096 * (scale : ℝ) * (Q_lev * B ^ 2) := by gcongr
  · rw [min_eq_right h2]
    have hN_le : N₀ ≤ (scale : ℝ) * B * (T₀ : ℝ) ^ 2 := (div_le_one (by positivity)).mp h2
    have hT2_1 : (1 : ℝ) ≤ (T₀ : ℝ) ^ 2 := one_le_pow₀ hT0_1
    calc
      16 * (N₀ ^ 2 / ((scale : ℝ) * (T₀ : ℝ) ^ 2))
          = 16 * (N₀ * N₀ / ((scale : ℝ) * (T₀ : ℝ) ^ 2)) := by ring
      _ ≤ 16 * (((scale : ℝ) * B * (T₀ : ℝ) ^ 2) * N₀ / ((scale : ℝ) * (T₀ : ℝ) ^ 2)) := by gcongr
      _ = 16 * (B * N₀) := by field_simp [hscpos.ne', hT0pos.ne']
      _ ≤ 4096 * ((T₀ : ℝ) ^ 2 * (B * N₀)) := by
        have h1 : B * N₀ ≤ (T₀ : ℝ) ^ 2 * (B * N₀) := le_mul_of_one_le_left (by positivity) hT2_1
        have h2 : 0 ≤ B * N₀ := by positivity
        linarith
      _ = 4096 * (scale : ℝ) * (Q_lev * B ^ 2 * (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2))) := by
        unfold Q_lev; field_simp [hscpos.ne', hBpos.ne', hT0pos.ne']

/-! ### 4. Per-`c` bounds for Cases A, B, C1, C2 -/

set_option maxHeartbeats 600000 in
theorem bilDiff_caseA_c_le {T₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c) (hB1 : 1 ≤ B) (hN1 : 1 ≤ N₀)
    (Tuples : Finset (ℕ × ℕ × ℕ × ℕ))
    (hTuples : ∀ τ ∈ Tuples,
      T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
      T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
      (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1))
    (ετ : (ℕ × ℕ × ℕ × ℕ) → ℤ) (hετ : ∀ τ ∈ Tuples, |ετ τ| = 1)
    (hX1 : 4 * T₀ ^ 2 ≤ X)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) * (c : ℝ) * (T₀ : ℝ) ^ 4⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (T₀ : ℤ) ^ 2)) (4 * (T₀ : ℤ) ^ 2)
    let R_star : ℝ := 32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀
    (∑ τ ∈ Tuples,
      if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
        haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
              else 0
      else 0) ≤
    (scale : ℝ) * (τ_div : ℝ) ^ 4 * (49 * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 *
      ((if c ∣ scale ^ 2 then 2 * (4 * heightK * (scale : ℝ) + 1 + 8 * R_star) else 0) +
        (if c ≤ 2 * scale ^ 2 then 2 * (τ_div : ℝ) else 0) +
        36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / (c : ℝ) +
        288 * heightK * (scale : ℝ) * (τ_div : ℝ) * (R_star / (c : ℝ)) +
        512 * (τ_div : ℝ) * (R_star ^ 2 / (c : ℝ))) := by
  intro Q_lev R_max K_box R_star
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hQpos : 0 < Q_lev := by unfold Q_lev; positivity
  have hRmax_nn : 0 ≤ R_max := Int.ceil_nonneg (by positivity)
  have hR_ge : 4 * (c : ℤ) * (T₀ : ℤ) ^ 2 ≤ R_max := by
    have h1 : (4 * (c : ℤ) * (T₀ : ℤ) ^ 2 : ℝ) ≤ 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev := by
      unfold Q_lev; push_cast
      have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
      have hT1 : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
      have hT24 : (T₀ : ℝ) ^ 2 ≤ (T₀ : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ (T₀ : ℝ) ^ 2 := one_le_pow₀ hT1
        nlinarith [sq_nonneg (T₀ : ℝ)]
      have h4_64 : (4 : ℝ) ≤ 64 * heightK * (scale : ℝ) := by nlinarith
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      calc
        4 * (c : ℝ) * (T₀ : ℝ) ^ 2 ≤ (64 * heightK * (scale : ℝ)) * (c : ℝ) * (T₀ : ℝ) ^ 2 := by gcongr
        _ ≤ (64 * heightK * (scale : ℝ)) * (c : ℝ) * (T₀ : ℝ) ^ 4 := by gcongr
        _ = 64 * heightK * (scale : ℝ) * (c : ℝ) * (T₀ : ℝ) ^ 4 := by ring
    exact_mod_cast h1.trans (Int.le_ceil _)
  -- Rewrite the LHS by pulling `r, r', k, l` outside `τ, w`.
  let cntA (r r' k l : ℤ) : ℝ :=
    ∑ τ ∈ Tuples,
      if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
        haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        (((Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
          (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
            r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
            (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0)).card : ℝ)
      else 0
  have hswap :
      (∑ τ ∈ Tuples,
        if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
          haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                else 0
        else 0) =
      ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          cntA r r' k l *
            (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
              radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r') := by
    have hinner (τ : ℕ × ℕ × ℕ × ℕ) :
        (if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
          haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                else 0
        else 0) =
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
              haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0)).card : ℝ)
            else 0) *
              (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r') := by
      split_ifs with hq
      · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
  rw [hswap]
  -- Pointwise bound on `cntA r r' k l`.
  have hcntA (r : ℤ) (hr : r ∈ Finset.Icc (-R_max) R_max)
      (r' : ℤ) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
      (k : ℤ) (hk : k ∈ K_box) (l : ℤ) (hl : l ∈ K_box) :
      cntA r r' k l ≤
        if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
          (scale : ℝ) * (τ_div : ℝ) ^ 4
        else 0 := by
    set Mv : ℤ := r * r' + (scale : ℤ) ^ 2
    set Mu : ℤ := (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2
    by_cases hcond : ((c : ℤ) ∣ Mv) ∧ Mv ≠ 0 ∧ Mu ≠ 0
    · rw [ite_eq_left ⟨hcond.1, hcond.2.1⟩]
      set Iuv := Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)
      set Uset := Iuv.filter (fun u : ℕ => (u : ℤ) ∣ Mu)
      set Vset := Iuv.filter (fun v : ℕ => (v : ℤ) ∣ Mv)
      have hU_card : Uset.card ≤ τ_div :=
        card_int_divisors_le hcond.2.2 ((natAbs_Mu_le hR_ge hr hr' hk hl).trans hX2) hτ Iuv
      have hV_card : Vset.card ≤ τ_div :=
        card_int_divisors_le hcond.2.1
          ((natAbs_Mv_le hRmax_nn hr hr').trans (by unfold R_max Q_lev at *; omega)) hτ Iuv
      let Good := Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 ∈ Uset ∧ τ.1 * τ.2.2.1 ∈ Vset)
      have hGood_card : Good.card ≤ τ_div ^ 4 := by
        have h1 := card_tuples_uv_mem_le hT₀ hX1 hτ Tuples Uset Vset
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        calc
          Good.card ≤ Uset.card * Vset.card * τ_div ^ 2 := h1
          _ ≤ τ_div * τ_div * τ_div ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hU_card hV_card)
          _ = τ_div ^ 4 := by ring
      have hterm (τ : ℕ × ℕ × ℕ × ℕ) (hτm : τ ∈ Tuples) :
          (if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
            haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
              (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                Mv ≠ 0 ∧ Mu ≠ 0)).card : ℝ)
          else 0) ≤ if τ ∈ Good then (scale : ℝ) else 0 := by
        have hp := hTuples τ hτm
        have hu_mem : τ.2.1 * τ.2.2.2 ∈ Iuv := Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
        have hv_mem : τ.1 * τ.2.2.1 ∈ Iuv := Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
        split_ifs with hq hG
        · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          have hsub :
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  Mv ≠ 0 ∧ Mu ≠ 0) ⊆
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l) :=
            fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
          exact_mod_cast (Finset.card_le_card hsub).trans
            (card_units_bilValid_le hc hp.2.2.2.2.2.2.2.2 hscale (hετ τ hτm) r r' k l)
        · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  Mv ≠ 0 ∧ Mu ≠ 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            have hv := (Finset.mem_filter.mp hw).2.1
            have hd_v : ((τ.1 * τ.2.2.1 : ℕ) : ℤ) ∣ Mv :=
              dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ (bilValid_dvd_rr' (hετ τ hτm) hv)
            have hd_u : ((τ.2.1 * τ.2.2.2 : ℕ) : ℤ) ∣ Mu :=
              dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ (bilValid_dvd_ss' (hετ τ hτm) hv)
            exact hG (Finset.mem_filter.mpr ⟨hτm, Finset.mem_filter.mpr ⟨hu_mem, hd_u⟩,
              Finset.mem_filter.mpr ⟨hv_mem, hd_v⟩⟩)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · exact Nat.cast_nonneg _
        · exact le_rfl
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter, show Tuples.filter (fun τ => τ ∈ Good) = Good by
        ext τ; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro h; exact (Finset.mem_filter.mp h).1,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hGood_card) (Nat.cast_nonneg _)
    · have hzero : cntA r r' k l = 0 := by
        refine Finset.sum_eq_zero fun τ hτm => ?_
        split_ifs with hq
        · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  Mv ≠ 0 ∧ Mu ≠ 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            have hwf := (Finset.mem_filter.mp hw).2
            have hdc : (c : ℤ) ∣ Mv :=
              dvd_trans ⟨((τ.1 * τ.2.2.1 : ℕ) : ℤ), by push_cast; ring⟩
                (bilValid_dvd_rr' (hετ τ hτm) hwf.1)
            exact hcond ⟨hdc, hwf.2.1, hwf.2.2⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · rfl
      rw [hzero]
      split_ifs <;> positivity
  -- Apply `hcntA`, factor out `(k, l)` and `(r, r')`, and apply `sum_gapWeight_sq_le` + `sum_radWeightQ_hyperbola_le`.
  have h1 :
      (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          cntA r r' k l *
            (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
              radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r')) ≤
      (scale : ℝ) * (τ_div : ℝ) ^ 4 *
        (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 *
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
            radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
          else 0) := by
    have hstep :
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            cntA r r' k l *
              (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r')) ≤
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
              (scale : ℝ) * (τ_div : ℝ) ^ 4
            else 0) *
              (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r') :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' =>
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_right (hcntA r hr r' hr' k hk l hl)
            (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (radWeightQ_pos _ _ _ _ _).le) (radWeightQ_pos _ _ _ _ _).le)
    refine hstep.trans_eq ?_
    have hkl :
        (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 =
          ∑ k ∈ K_box, ∑ l ∈ K_box, gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    rw [hkl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    by_cases hcrr : ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0
    · simp only [ite_eq_left hcrr]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    · simp only [ite_eq_right hcrr, zero_mul, mul_zero, Finset.sum_const_zero]
  refine h1.trans ?_
  have hg := sum_gapWeight_sq_le hT₀ hB1
  have hg_sq : (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 ≤ (49 * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hg 2
  have hhyp := sum_radWeightQ_hyperbola_le (R_max := R_max) hNpos hQpos hscale hc hRmax_nn
    (by unfold R_max Q_lev at *; omega) hτ
  have hrr_nn : 0 ≤ ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
      if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
        radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
      else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (radWeightQ_pos _ _ _ _ _).le (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  gcongr

theorem bilDiff_caseB_c_le {T₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c)
    (Tuples : Finset (ℕ × ℕ × ℕ × ℕ))
    (hTuples : ∀ τ ∈ Tuples,
      T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
      T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
      (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1))
    (ετ : (ℕ × ℕ × ℕ × ℕ) → ℤ) (hετ : ∀ τ ∈ Tuples, |ετ τ| = 1)
    (hXsc : scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (T₀ : ℤ) ^ 2)) (4 * (T₀ : ℤ) ^ 2)
    (∑ τ ∈ Tuples,
      if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
        haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
              else 0
      else 0) ≤
    64 * (τ_div : ℝ) ^ 2 * (scale : ℝ) * Q_lev := by
  intro Q_lev R_max K_box
  have hM_ne : -((scale : ℤ) ^ 2) ≠ 0 := by
    have : (0 : ℤ) < (scale : ℤ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
    exact neg_ne_zero.mpr (by positivity)
  have hM_abs : (-((scale : ℤ) ^ 2)).natAbs ≤ X := by
    rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]; exact hXsc
  have hc_ne : (c : ℤ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hc).ne'
  set BoxR : Finset (ℤ × ℤ) := Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max
  set BoxK : Finset (ℤ × ℤ) := K_box ×ˢ K_box
  have hR_card : (BoxR.filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2))).card ≤ 2 * τ_div :=
    card_int_mul_eq_le hM_ne hM_abs hτ BoxR
  have hK_card (r r' : ℤ) :
      (BoxK.filter (fun kl => (r + (c : ℤ) * kl.1) * (r' + (c : ℤ) * kl.2) = -((scale : ℤ) ^ 2))).card ≤
        2 * τ_div := by
    let φ (kl : ℤ × ℤ) : ℤ × ℤ := (r + (c : ℤ) * kl.1, r' + (c : ℤ) * kl.2)
    have hinj : Function.Injective φ := by
      intro a b hab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab
      dsimp only [φ] at h1 h2
      exact Prod.ext (mul_left_cancel₀ hc_ne (by linarith)) (mul_left_cancel₀ hc_ne (by linarith))
    set F := BoxK.filter (fun kl => (r + (c : ℤ) * kl.1) * (r' + (c : ℤ) * kl.2) = -((scale : ℤ) ^ 2))
    have hsub : F.image φ ⊆ (BoxK.image φ).filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2)) := by
      intro p hp
      obtain ⟨kl, hkl, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨kl, (Finset.mem_filter.mp hkl).1, rfl⟩, (Finset.mem_filter.mp hkl).2⟩
    calc
      F.card = (F.image φ).card := (Finset.card_image_of_injOn (fun a _ b _ h => hinj h)).symm
      _ ≤ ((BoxK.image φ).filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2))).card := Finset.card_le_card hsub
      _ ≤ 2 * τ_div := card_int_mul_eq_le hM_ne hM_abs hτ (BoxK.image φ)
  have hper_tau (τ : ℕ × ℕ × ℕ × ℕ) (hτm : τ ∈ Tuples) :
      (if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
        haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
              else 0
      else 0) ≤ 4 * (τ_div : ℝ) ^ 2 * (scale : ℝ) := by
    split_ifs with hq
    · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
      have hcop := (hTuples τ hτm).2.2.2.2.2.2.2.2
      -- Swap `w` inside `(r, r', k, l)` and bound every weight by `1`.
      have hle1 :
          (∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                else 0) ≤
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if r * r' = -((scale : ℤ) ^ 2) ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -((scale : ℤ) ^ 2) then
                (scale : ℝ)
              else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun r' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases heq : r * r' = -((scale : ℤ) ^ 2) ∧
            (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -((scale : ℤ) ^ 2)
        · rw [ite_eq_left heq]
          have hw1 : gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
              radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r' ≤ 1 := by
            have g1 : gapWeight B T₀ k ^ 2 ≤ 1 :=
              (pow_le_pow_left₀ (gapWeight_pos _ _ _).le (gapWeight_le_one _ _ _) 2).trans_eq (one_pow 2)
            have g2 : gapWeight B T₀ l ^ 2 ≤ 1 :=
              (pow_le_pow_left₀ (gapWeight_pos _ _ _).le (gapWeight_le_one _ _ _) 2).trans_eq (one_pow 2)
            have r1 := radWeightQ_le_one N₀ scale c Q_lev r
            have r2 := radWeightQ_le_one N₀ scale c Q_lev r'
            have h12 : gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 ≤ 1 :=
              (mul_le_mul g1 g2 (sq_nonneg _) zero_le_one).trans_eq (mul_one 1)
            have h123 : gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 * radWeightQ N₀ scale c Q_lev r ≤ 1 :=
              (mul_le_mul h12 r1 (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
            exact (mul_le_mul h123 r2 (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
          have hsum_w :
              (∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
                if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                else 0) ≤
              ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
                if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs with h1 h2
            · exact hw1
            · exact absurd h1.1 h2
            · exact zero_le_one
            · exact le_rfl
          refine hsum_w.trans ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_units_bilValid_le hc hcop hscale (hετ τ hτm) r r' k l
        · rw [ite_eq_right heq]
          have hz :
              (∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
                if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                else 0) = 0 :=
            Finset.sum_eq_zero fun w _ => ite_eq_right fun h => heq ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
          rw [hz]
      refine hle1.trans ?_
      rw [← Finset.sum_product']
      have hinner (p : ℤ × ℤ) :
          (∑ k ∈ K_box, ∑ l ∈ K_box,
            if p.1 * p.2 = -((scale : ℤ) ^ 2) ∧
                (p.1 + (c : ℤ) * k) * (p.2 + (c : ℤ) * l) = -((scale : ℤ) ^ 2) then
              (scale : ℝ)
            else 0) ≤
          if p.1 * p.2 = -((scale : ℤ) ^ 2) then 2 * (τ_div : ℝ) * (scale : ℝ) else 0 := by
        by_cases hp : p.1 * p.2 = -((scale : ℤ) ^ 2)
        · rw [ite_eq_left hp, ← Finset.sum_product']
          have hrew :
              (∑ kl ∈ BoxK,
                if p.1 * p.2 = -((scale : ℤ) ^ 2) ∧
                    (p.1 + (c : ℤ) * kl.1) * (p.2 + (c : ℤ) * kl.2) = -((scale : ℤ) ^ 2) then
                  (scale : ℝ)
                else 0) =
              ((BoxK.filter (fun kl => (p.1 + (c : ℤ) * kl.1) * (p.2 + (c : ℤ) * kl.2) = -((scale : ℤ) ^ 2))).card : ℝ) *
                (scale : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hfilt :
                BoxK.filter (fun kl => p.1 * p.2 = -((scale : ℤ) ^ 2) ∧
                  (p.1 + (c : ℤ) * kl.1) * (p.2 + (c : ℤ) * kl.2) = -((scale : ℤ) ^ 2)) =
                BoxK.filter (fun kl => (p.1 + (c : ℤ) * kl.1) * (p.2 + (c : ℤ) * kl.2) = -((scale : ℤ) ^ 2)) := by
              ext kl; simp [hp]
            rw [hfilt]
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK_card p.1 p.2) (Nat.cast_nonneg _)
        · rw [ite_eq_right hp]
          simp [hp]
      refine (Finset.sum_le_sum fun p _ => hinner p).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      calc
        ((BoxR.filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2))).card : ℝ) * (2 * (τ_div : ℝ) * (scale : ℝ))
            ≤ (2 * (τ_div : ℝ)) * (2 * (τ_div : ℝ) * (scale : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hR_card) (by positivity)
        _ = 4 * (τ_div : ℝ) ^ 2 * (scale : ℝ) := by ring
    · positivity
  refine (Finset.sum_le_sum hper_tau).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (Tuples.card : ℝ) * (4 * (τ_div : ℝ) ^ 2 * (scale : ℝ))
        ≤ (16 * Q_lev) * (4 * (τ_div : ℝ) ^ 2 * (scale : ℝ)) :=
      mul_le_mul_of_nonneg_right (card_tuples_box_le hT₀ Tuples hTuples) (by positivity)
    _ = 64 * (τ_div : ℝ) ^ 2 * (scale : ℝ) * Q_lev := by ring

set_option maxHeartbeats 600000 in
theorem bilDiff_caseC1_c_le {T₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c) (hB1 : 1 ≤ B)
    (Tuples : Finset (ℕ × ℕ × ℕ × ℕ))
    (hTuples : ∀ τ ∈ Tuples,
      T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
      T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
      (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1))
    (ετ : (ℕ × ℕ × ℕ × ℕ) → ℤ) (hετ : ∀ τ ∈ Tuples, |ετ τ| = 1)
    (hX1 : 4 * T₀ ^ 2 ≤ X)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) * (c : ℝ) * (T₀ : ℝ) ^ 4⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (T₀ : ℤ) ^ 2)) (4 * (T₀ : ℤ) ^ 2)
    (∑ τ ∈ Tuples,
      if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
        haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
              else 0
      else 0) ≤
    8 * (49 * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) * (T₀ : ℝ) ^ 2 := by
  intro Q_lev R_max K_box
  have hK1 := one_le_heightK
  have hR_ge : 4 * (c : ℤ) * (T₀ : ℤ) ^ 2 ≤ R_max := by
    have h1 : (4 * (c : ℤ) * (T₀ : ℤ) ^ 2 : ℝ) ≤ 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev := by
      unfold Q_lev; push_cast
      have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
      have hT1 : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
      have hT24 : (T₀ : ℝ) ^ 2 ≤ (T₀ : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ (T₀ : ℝ) ^ 2 := one_le_pow₀ hT1
        nlinarith [sq_nonneg (T₀ : ℝ)]
      have h4_64 : (4 : ℝ) ≤ 64 * heightK * (scale : ℝ) := by nlinarith
      calc
        4 * (c : ℝ) * (T₀ : ℝ) ^ 2 ≤ (64 * heightK * (scale : ℝ)) * (c : ℝ) * (T₀ : ℝ) ^ 2 := by gcongr
        _ ≤ (64 * heightK * (scale : ℝ)) * (c : ℝ) * (T₀ : ℝ) ^ 4 := by gcongr
        _ = 64 * heightK * (scale : ℝ) * (c : ℝ) * (T₀ : ℝ) ^ 4 := by ring
    exact_mod_cast h1.trans (Int.le_ceil _)
  have hM_ne : -((scale : ℤ) ^ 2) ≠ 0 := by
    have : (0 : ℤ) < (scale : ℤ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
    exact neg_ne_zero.mpr (by positivity)
  have hM_abs : (-((scale : ℤ) ^ 2)).natAbs ≤ X := by
    rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]; omega
  set Iuv := Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)
  have hIuv_card : Iuv.card ≤ 4 * T₀ ^ 2 := by
    rw [Nat.card_Icc]
    have : 1 ≤ T₀ ^ 2 := one_le_pow₀ hT₀
    omega
  let cntC1 (r r' k l : ℤ) : ℝ :=
    ∑ τ ∈ Tuples,
      if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
        haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        (((Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
          (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
            r * r' + (scale : ℤ) ^ 2 = 0 ∧
            (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0)).card : ℝ)
      else 0
  have hswap :
      (∑ τ ∈ Tuples,
        if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
          haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                else 0
        else 0) =
      ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          cntC1 r r' k l *
            (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
              radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r') := by
    have hinner (τ : ℕ × ℕ × ℕ × ℕ) :
        (if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
          haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                else 0
        else 0) =
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
              haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0)).card : ℝ)
            else 0) *
              (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r') := by
      split_ifs with hq
      · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
  rw [hswap]
  have hcnt (r : ℤ) (hr : r ∈ Finset.Icc (-R_max) R_max)
      (r' : ℤ) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
      (k : ℤ) (hk : k ∈ K_box) (l : ℤ) (hl : l ∈ K_box) :
      cntC1 r r' k l ≤
        if r * r' = -((scale : ℤ) ^ 2) then 4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ) else 0 := by
    set Mu : ℤ := (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2
    by_cases hcond : r * r' = -((scale : ℤ) ^ 2) ∧ Mu ≠ 0
    · rw [ite_eq_left hcond.1]
      set Uset := Iuv.filter (fun u : ℕ => (u : ℤ) ∣ Mu)
      have hU_card : Uset.card ≤ τ_div :=
        card_int_divisors_le hcond.2 ((natAbs_Mu_le hR_ge hr hr' hk hl).trans hX2) hτ Iuv
      let Good := Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 ∈ Uset ∧ τ.1 * τ.2.2.1 ∈ Iuv)
      have hGood_card : Good.card ≤ 4 * T₀ ^ 2 * τ_div ^ 3 := by
        have h1 := card_tuples_uv_mem_le hT₀ hX1 hτ Tuples Uset Iuv (Finset.filter_subset _ _) Finset.Subset.rfl
        calc
          Good.card ≤ Uset.card * Iuv.card * τ_div ^ 2 := h1
          _ ≤ τ_div * (4 * T₀ ^ 2) * τ_div ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hU_card hIuv_card)
          _ = 4 * T₀ ^ 2 * τ_div ^ 3 := by ring
      have hterm (τ : ℕ × ℕ × ℕ × ℕ) (hτm : τ ∈ Tuples) :
          (if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
            haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
              (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 = 0 ∧ Mu ≠ 0)).card : ℝ)
          else 0) ≤ if τ ∈ Good then (scale : ℝ) else 0 := by
        have hp := hTuples τ hτm
        have hu_mem : τ.2.1 * τ.2.2.2 ∈ Iuv := Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
        have hv_mem : τ.1 * τ.2.2.1 ∈ Iuv := Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
        split_ifs with hq hG
        · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          have hsub :
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧ Mu ≠ 0) ⊆
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l) :=
            fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
          exact_mod_cast (Finset.card_le_card hsub).trans
            (card_units_bilValid_le hc hp.2.2.2.2.2.2.2.2 hscale (hετ τ hτm) r r' k l)
        · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧ Mu ≠ 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            have hd_u : ((τ.2.1 * τ.2.2.2 : ℕ) : ℤ) ∣ Mu :=
              dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ (bilValid_dvd_ss' (hετ τ hτm) (Finset.mem_filter.mp hw).2.1)
            exact hG (Finset.mem_filter.mpr ⟨hτm, Finset.mem_filter.mpr ⟨hu_mem, hd_u⟩, hv_mem⟩)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · exact Nat.cast_nonneg _
        · exact le_rfl
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter, show Tuples.filter (fun τ => τ ∈ Good) = Good by
        ext τ; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro h; exact (Finset.mem_filter.mp h).1,
        Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hGood_card) (Nat.cast_nonneg _)
    · have hzero : cntC1 r r' k l = 0 := by
        refine Finset.sum_eq_zero fun τ _ => ?_
        split_ifs with hq
        · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧ Mu ≠ 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            have hwf := (Finset.mem_filter.mp hw).2
            exact hcond ⟨by linarith [hwf.2.1], hwf.2.2⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · rfl
      rw [hzero]
      split_ifs <;> positivity
  set BoxR : Finset (ℤ × ℤ) := Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max
  have h1 :
      (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          cntC1 r r' k l *
            (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
              radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r')) ≤
      4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ) *
        (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 *
        ((BoxR.filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2))).card : ℝ) := by
    have hcnt_nn (r r' k l : ℤ) : 0 ≤ cntC1 r r' k l :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hstep :
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            cntC1 r r' k l *
              (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r')) ≤
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            (if r * r' = -((scale : ℤ) ^ 2) then
              4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ)
            else 0) * (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2) :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' =>
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => by
          have hr12 : radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r' ≤ 1 :=
            (mul_le_mul (radWeightQ_le_one _ _ _ _ _) (radWeightQ_le_one _ _ _ _ _)
              (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
          have hdrop :
              cntC1 r r' k l *
                (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r') ≤
              cntC1 r r' k l * (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2) := by
            rw [mul_assoc (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hr12) (hcnt_nn r r' k l)
          exact hdrop.trans (mul_le_mul_of_nonneg_right (hcnt r hr r' hr' k hk l hl)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine hstep.trans_eq ?_
    rw [← Finset.sum_product']
    have hkl :
        (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 =
          ∑ k ∈ K_box, ∑ l ∈ K_box, gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    have hrew :
        (∑ p ∈ BoxR, ∑ k ∈ K_box, ∑ l ∈ K_box,
          (if p.1 * p.2 = -((scale : ℤ) ^ 2) then
            4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ)
          else 0) * (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2)) =
        ∑ p ∈ BoxR.filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2)),
          4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ) *
            (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 * p.2 = -((scale : ℤ) ^ 2)
      · simp only [hp, ite_true]
        rw [hkl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      · simp only [hp, ite_false, zero_mul, Finset.sum_const_zero]
    rw [hrew, Finset.sum_const, nsmul_eq_mul]
    ring
  refine h1.trans ?_
  have hg_sq : (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 ≤ (49 * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sum_gapWeight_sq_le hT₀ hB1) 2
  have hR_card : ((BoxR.filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2))).card : ℝ) ≤ 2 * (τ_div : ℝ) := by
    exact_mod_cast card_int_mul_eq_le hM_ne hM_abs hτ BoxR
  calc
    4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ) *
        (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 *
        ((BoxR.filter (fun p => p.1 * p.2 = -((scale : ℤ) ^ 2))).card : ℝ)
        ≤ 4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ) *
            (49 * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (2 * (τ_div : ℝ)) := by gcongr
    _ = 8 * (49 * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) * (T₀ : ℝ) ^ 2 := by ring

set_option maxHeartbeats 600000 in
theorem bilDiff_caseC2_c_le {T₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c) (hB1 : 1 ≤ B)
    (Tuples : Finset (ℕ × ℕ × ℕ × ℕ))
    (hTuples : ∀ τ ∈ Tuples,
      T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
      T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
      (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1))
    (ετ : (ℕ × ℕ × ℕ × ℕ) → ℤ) (hετ : ∀ τ ∈ Tuples, |ετ τ| = 1)
    (hX1 : 4 * T₀ ^ 2 ≤ X)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) * (c : ℝ) * (T₀ : ℝ) ^ 4⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (T₀ : ℤ) ^ 2)) (4 * (T₀ : ℤ) ^ 2)
    (∑ τ ∈ Tuples,
      if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
        haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
              else 0
      else 0) ≤
    8 * (49 * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) * (T₀ : ℝ) ^ 2 := by
  intro Q_lev R_max K_box
  have hK1 := one_le_heightK
  have hRmax_nn : 0 ≤ R_max := Int.ceil_nonneg (by positivity)
  have hM_ne : -((scale : ℤ) ^ 2) ≠ 0 := by
    have : (0 : ℤ) < (scale : ℤ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
    exact neg_ne_zero.mpr (by positivity)
  have hM_abs : (-((scale : ℤ) ^ 2)).natAbs ≤ X := by
    rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]; omega
  set Iuv := Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)
  have hIuv_card : Iuv.card ≤ 4 * T₀ ^ 2 := by
    rw [Nat.card_Icc]
    have : 1 ≤ T₀ ^ 2 := one_le_pow₀ hT₀
    omega
  let cntC2 (r r' k l : ℤ) : ℝ :=
    ∑ τ ∈ Tuples,
      if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
        haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        (((Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
          (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
            r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
            (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0)).card : ℝ)
      else 0
  have hswap :
      (∑ τ ∈ Tuples,
        if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
          haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                else 0
        else 0) =
      ∑ k ∈ K_box, ∑ l ∈ K_box,
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          cntC2 r r' k l *
            (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
              radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r') := by
    have hinner (τ : ℕ × ℕ × ℕ × ℕ) :
        (if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
          haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                else 0
        else 0) =
        ∑ k ∈ K_box, ∑ l ∈ K_box,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            (if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
              haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0)).card : ℝ)
            else 0) *
              (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r') := by
      split_ifs with hq
      · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
        have hstep1 :
            (∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
              ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
                ∑ k ∈ K_box, ∑ l ∈ K_box,
                  if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                      r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                      (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                    gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                      radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                  else 0) =
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                (((Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                  (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0)).card : ℝ) *
                  (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r') := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hstep1]
        have hswap_r_kl :
            ∀ f : ℤ → ℤ → ℤ → ℤ → ℝ,
              (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
                ∑ k ∈ K_box, ∑ l ∈ K_box, f r r' k l) =
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max, f r r' k l := by
          intro f
          calc
            _ = ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box, ∑ r' ∈ Finset.Icc (-R_max) R_max,
                  ∑ l ∈ K_box, f r r' k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k ∈ K_box, ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
                  ∑ l ∈ K_box, f r r' k l := Finset.sum_comm
            _ = ∑ k ∈ K_box, ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ l ∈ K_box,
                  ∑ r' ∈ Finset.Icc (-R_max) R_max, f r r' k l :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        exact hswap_r_kl _
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [← Finset.sum_mul]
  rw [hswap]
  have hcnt (r : ℤ) (hr : r ∈ Finset.Icc (-R_max) R_max)
      (r' : ℤ) (hr' : r' ∈ Finset.Icc (-R_max) R_max) (k l : ℤ) :
      cntC2 r r' k l ≤
        if (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -((scale : ℤ) ^ 2) then
          4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ)
        else 0 := by
    set Mv : ℤ := r * r' + (scale : ℤ) ^ 2
    by_cases hcond : (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -((scale : ℤ) ^ 2) ∧ Mv ≠ 0
    · rw [ite_eq_left hcond.1]
      set Vset := Iuv.filter (fun v : ℕ => (v : ℤ) ∣ Mv)
      have hV_card : Vset.card ≤ τ_div :=
        card_int_divisors_le hcond.2
          ((natAbs_Mv_le hRmax_nn hr hr').trans (by unfold R_max Q_lev at *; omega)) hτ Iuv
      let Good := Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 ∈ Iuv ∧ τ.1 * τ.2.2.1 ∈ Vset)
      have hGood_card : Good.card ≤ 4 * T₀ ^ 2 * τ_div ^ 3 := by
        have h1 := card_tuples_uv_mem_le hT₀ hX1 hτ Tuples Iuv Vset Finset.Subset.rfl (Finset.filter_subset _ _)
        calc
          Good.card ≤ Iuv.card * Vset.card * τ_div ^ 2 := h1
          _ ≤ (4 * T₀ ^ 2) * τ_div * τ_div ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hIuv_card hV_card)
          _ = 4 * T₀ ^ 2 * τ_div ^ 3 := by ring
      have hterm (τ : ℕ × ℕ × ℕ × ℕ) (hτm : τ ∈ Tuples) :
          (if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
            haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
              (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                Mv ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0)).card : ℝ)
          else 0) ≤ if τ ∈ Good then (scale : ℝ) else 0 := by
        have hp := hTuples τ hτm
        have hu_mem : τ.2.1 * τ.2.2.2 ∈ Iuv := Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
        have hv_mem : τ.1 * τ.2.2.1 ∈ Iuv := Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
        split_ifs with hq hG
        · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          have hsub :
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  Mv ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0) ⊆
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l) :=
            fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
          exact_mod_cast (Finset.card_le_card hsub).trans
            (card_units_bilValid_le hc hp.2.2.2.2.2.2.2.2 hscale (hετ τ hτm) r r' k l)
        · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  Mv ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            have hd_v : ((τ.1 * τ.2.2.1 : ℕ) : ℤ) ∣ Mv :=
              dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ (bilValid_dvd_rr' (hετ τ hτm) (Finset.mem_filter.mp hw).2.1)
            exact hG (Finset.mem_filter.mpr ⟨hτm, hu_mem, Finset.mem_filter.mpr ⟨hv_mem, hd_v⟩⟩)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · exact Nat.cast_nonneg _
        · exact le_rfl
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter, show Tuples.filter (fun τ => τ ∈ Good) = Good by
        ext τ; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro h; exact (Finset.mem_filter.mp h).1,
        Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hGood_card) (Nat.cast_nonneg _)
    · have hzero : cntC2 r r' k l = 0 := by
        refine Finset.sum_eq_zero fun τ _ => ?_
        split_ifs with hq
        · let : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
          have hemp :
              (Finset.univ : Finset (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ).filter
                (fun w => bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                  Mv ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            have hwf := (Finset.mem_filter.mp hw).2
            exact hcond ⟨by linarith [hwf.2.2], hwf.2.1⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · rfl
      rw [hzero]
      split_ifs <;> positivity
  set BoxR : Finset (ℤ × ℤ) := Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max
  have hshift_card (k l : ℤ) :
      (BoxR.filter (fun p => (p.1 + (c : ℤ) * k) * (p.2 + (c : ℤ) * l) = -((scale : ℤ) ^ 2))).card ≤
        2 * τ_div := by
    let ψ (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + (c : ℤ) * k, p.2 + (c : ℤ) * l)
    have hinj : Function.Injective ψ := by
      intro a b hab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab
      dsimp only [ψ] at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    set F := BoxR.filter (fun p => (p.1 + (c : ℤ) * k) * (p.2 + (c : ℤ) * l) = -((scale : ℤ) ^ 2))
    have hsub : F.image ψ ⊆ (BoxR.image ψ).filter (fun q => q.1 * q.2 = -((scale : ℤ) ^ 2)) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩, (Finset.mem_filter.mp hp).2⟩
    calc
      F.card = (F.image ψ).card := (Finset.card_image_of_injOn (fun a _ b _ h => hinj h)).symm
      _ ≤ ((BoxR.image ψ).filter (fun q => q.1 * q.2 = -((scale : ℤ) ^ 2))).card := Finset.card_le_card hsub
      _ ≤ 2 * τ_div := card_int_mul_eq_le hM_ne hM_abs hτ (BoxR.image ψ)
  have hcnt_nn (r r' k l : ℤ) : 0 ≤ cntC2 r r' k l :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hper_kl (k l : ℤ) :
      (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        cntC2 r r' k l *
          (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
            radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r')) ≤
      8 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) *
        (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2) := by
    have hstep :
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          cntC2 r r' k l *
            (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
              radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r')) ≤
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          (if (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -((scale : ℤ) ^ 2) then
            4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ)
          else 0) * (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2) :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => by
        have hr12 : radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r' ≤ 1 :=
          (mul_le_mul (radWeightQ_le_one _ _ _ _ _) (radWeightQ_le_one _ _ _ _ _)
            (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
        have hdrop :
            cntC2 r r' k l *
              (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r') ≤
            cntC2 r r' k l * (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2) := by
          rw [mul_assoc (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hr12) (hcnt_nn r r' k l)
        exact hdrop.trans (mul_le_mul_of_nonneg_right (hcnt r hr r' hr' k l)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine hstep.trans ?_
    rw [← Finset.sum_product']
    have hrew :
        (∑ p ∈ BoxR,
          (if (p.1 + (c : ℤ) * k) * (p.2 + (c : ℤ) * l) = -((scale : ℤ) ^ 2) then
            4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ)
          else 0) * (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2)) =
        ((BoxR.filter (fun p => (p.1 + (c : ℤ) * k) * (p.2 + (c : ℤ) * l) = -((scale : ℤ) ^ 2))).card : ℝ) *
          (4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ) *
            (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2)) := by
      rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hrew]
    calc
      ((BoxR.filter (fun p => (p.1 + (c : ℤ) * k) * (p.2 + (c : ℤ) * l) = -((scale : ℤ) ^ 2))).card : ℝ) *
          (4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ) *
            (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2))
          ≤ (2 * (τ_div : ℝ)) *
              (4 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 3 * (scale : ℝ) *
                (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hshift_card k l) (by positivity)
      _ = 8 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) *
            (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2) := by ring
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hper_kl k l).trans ?_
  have hfact :
      (∑ k ∈ K_box, ∑ l ∈ K_box,
        8 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) *
          (gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2)) =
      8 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) *
        (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 := by
    have hkl :
        (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 =
          ∑ k ∈ K_box, ∑ l ∈ K_box, gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    rw [hkl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [hfact]
  have hg_sq : (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2 ≤ (49 * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sum_gapWeight_sq_le hT₀ hB1) 2
  calc
    8 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) * (∑ k ∈ K_box, gapWeight B T₀ k ^ 2) ^ 2
        ≤ 8 * (T₀ : ℝ) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) * (49 * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 := by gcongr
    _ = 8 * (49 * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) * (T₀ : ℝ) ^ 2 := by ring

end Bfi47Spec.Bilinear
end
