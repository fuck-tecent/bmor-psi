import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic

namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## Distance to Nearest Integer and Linear Geometric Sum Bounds -/

/-- Distance from `x` to the nearest integer. -/
def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x :=
  abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 :=
  abs_sub_round x

lemma distInt_le_abs_sub (x : ℝ) (m : ℤ) : distInt x ≤ |x - (m : ℝ)| := by
  by_cases hm : m = round x
  · rw [hm]; rfl
  · have hdiff1 : (1 : ℝ) ≤ |(m : ℝ) - (round x : ℝ)| := by
      have hne : m - round x ≠ 0 := sub_ne_zero.mpr hm
      have h1 : (1 : ℤ) ≤ |m - round x| := Int.one_le_abs hne
      have h1R : (1 : ℝ) ≤ ((|m - round x| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs, Int.cast_sub] using h1R
    have htri : |(m : ℝ) - (round x : ℝ)| ≤ |x - (m : ℝ)| + |x - (round x : ℝ)| := by
      calc |(m : ℝ) - (round x : ℝ)| = |-(x - (m : ℝ)) + (x - (round x : ℝ))| := by ring_nf
        _ ≤ |-(x - (m : ℝ))| + |x - (round x : ℝ)| := abs_add_le _ _
        _ = |x - (m : ℝ)| + |x - (round x : ℝ)| := by rw [abs_neg]
    have hhalf : distInt x ≤ 1 / 2 := distInt_le_half x
    unfold distInt at hhalf ⊢
    linarith

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub (x + (k : ℝ)) (round x + k)
    refine h.trans_eq ?_
    unfold distInt
    push_cast
    ring_nf
  · have h := distInt_le_abs_sub x (round (x + (k : ℝ)) - k)
    refine h.trans_eq ?_
    unfold distInt
    push_cast
    ring_nf

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub (-x) (-round x)
    refine h.trans_eq ?_
    unfold distInt
    push_cast
    rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]
  · have h := distInt_le_abs_sub x (-round (-x))
    refine h.trans_eq ?_
    unfold distInt
    push_cast
    rw [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg]

/-- Safe truncated reciprocal bound `min(Y, 1 / (2 * distInt x))` avoiding division by zero. -/
def distBound (Y x : ℝ) : ℝ :=
  if distInt x = 0 then Y else min Y (1 / (2 * distInt x))

lemma distBound_nonneg {Y : ℝ} (hY : 0 ≤ Y) (x : ℝ) : 0 ≤ distBound Y x := by
  unfold distBound
  split_ifs with h
  · exact hY
  · exact le_min hY (by positivity [distInt_nonneg x])

lemma distBound_le_left {Y : ℝ} (x : ℝ) : distBound Y x ≤ Y := by
  unfold distBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma distBound_le_inv {Y x : ℝ} (hx : 0 < distInt x) :
    distBound Y x ≤ 1 / (2 * distInt x) := by
  unfold distBound
  rw [ite_eq_right hx.ne']
  exact min_le_right _ _

lemma distBound_neg (Y x : ℝ) : distBound Y (-x) = distBound Y x := by
  simp only [distBound, distInt_neg]

lemma distBound_mono_left {Y₁ Y₂ : ℝ} (hY : Y₁ ≤ Y₂) (x : ℝ) :
    distBound Y₁ x ≤ distBound Y₂ x := by
  unfold distBound
  split_ifs
  · exact hY
  · exact min_le_min_right _ hY

private lemma sum_ePhase_geom (A B : ℕ) (hAB : A ≤ B) (β : ℝ) :
    (ePhase β - 1) * ∑ k ∈ Icc A B, ePhase (β * (k : ℝ)) =
      ePhase (β * ((B + 1 : ℕ) : ℝ)) - ePhase (β * (A : ℝ)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp only [Icc_self, Finset.sum_singleton]
    rw [sub_mul, one_mul, ← ePhase_add]
    congr 2
    push_cast
    ring
  | succ m hm ih =>
    have hsplit : Icc A (m + 1) = insert (m + 1) (Icc A m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : m + 1 ∉ Icc A m := by simp [mem_Icc]
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    have hstep : (ePhase β - 1) * ePhase (β * ((m + 1 : ℕ) : ℝ)) =
        ePhase (β * ((m + 2 : ℕ) : ℝ)) - ePhase (β * ((m + 1 : ℕ) : ℝ)) := by
      rw [sub_mul, one_mul, ← ePhase_add]
      congr 2
      push_cast
      ring
    rw [hstep]
    ring

lemma norm_ePhase_sub_one_ge (β : ℝ) : 4 * distInt β ≤ ‖ePhase β - 1‖ := by
  let δ : ℝ := β - (round β : ℝ)
  have hδ_eq : distInt β = |δ| := rfl
  have hδ_half : |δ| ≤ 1 / 2 := distInt_le_half β
  have hph : ePhase β = ePhase δ := by
    have h : β = δ + (round β : ℝ) := by dsimp only [δ]; ring
    rw [h, ePhase_add_int]
  rw [hph]
  have hsin : ‖ePhase δ - 1‖ = 2 * |Real.sin (Real.pi * δ)| := by
    let t : ℝ := 2 * Real.pi * δ
    have he : ePhase δ - 1 = Complex.exp ((t : ℂ) * Complex.I) - 1 := by
      unfold ePhase
      congr 2
      dsimp only [t]
      push_cast
      ring
    rw [he]
    have hf : Complex.exp ((t : ℂ) * Complex.I) - 1 =
        Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · congr 1
        push_cast
        ring
      · have hz : (((t / 2 : ℝ) : ℂ) * Complex.I + ((-(t / 2) : ℝ) : ℂ) * Complex.I) = 0 := by
          push_cast
          ring
        rw [hz, Complex.exp_zero]
    rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hdiff : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I) =
        (2 : ℂ) * Complex.I * (Real.sin (t / 2) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      rw [← Complex.ofReal_sin]
      ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have ht2 : t / 2 = Real.pi * δ := by dsimp only [t]; ring
    rw [ht2]
  rw [hsin, hδ_eq]
  have habs_sin : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
    rcases le_total 0 δ with h | h
    · rw [abs_of_nonneg h]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_of_nonneg h]))
    · have hnn : 0 ≤ Real.sin (Real.pi * (-δ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_nonpos h])
      have hnp : Real.sin (Real.pi * δ) ≤ 0 := by
        rw [mul_neg, Real.sin_neg] at hnn
        linarith
      rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_of_nonpos hnp]
  rw [habs_sin]
  have hmul := Real.mul_le_sin (x := Real.pi * |δ|) (by positivity)
    (by nlinarith [Real.pi_pos])
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsimp : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by field_simp [hpi_ne]
  rw [hsimp] at hmul
  linarith

lemma norm_sum_ePhase_linear_le (A B : ℕ) (β Y : ℝ) (hY : ((Icc A B).card : ℝ) ≤ Y) :
    ‖∑ k ∈ Icc A B, ePhase (β * (k : ℝ))‖ ≤ distBound Y β := by
  have htriv : ‖∑ k ∈ Icc A B, ePhase (β * (k : ℝ))‖ ≤ Y := by
    calc ‖∑ k ∈ Icc A B, ePhase (β * (k : ℝ))‖
        ≤ ∑ k ∈ Icc A B, ‖ePhase (β * (k : ℝ))‖ := norm_sum_le _ _
      _ = ((Icc A B).card : ℝ) := by simp [norm_ePhase]
      _ ≤ Y := hY
  unfold distBound
  split_ifs with hz
  · exact htriv
  · refine le_min htriv ?_
    by_cases hAB : A ≤ B
    · have hpos : 0 < distInt β := lt_of_le_of_ne (distInt_nonneg β) (Ne.symm hz)
      have hgeom := sum_ePhase_geom A B hAB β
      have hnorm : ‖ePhase β - 1‖ * ‖∑ k ∈ Icc A B, ePhase (β * (k : ℝ))‖ ≤ 2 := by
        rw [← norm_mul, hgeom]
        calc ‖ePhase (β * ((B + 1 : ℕ) : ℝ)) - ePhase (β * (A : ℝ))‖
            ≤ ‖ePhase (β * ((B + 1 : ℕ) : ℝ))‖ + ‖ePhase (β * (A : ℝ))‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_ePhase, norm_ePhase]; norm_num
      have hge := norm_ePhase_sub_one_ge β
      have h4 : (4 * distInt β) * ‖∑ k ∈ Icc A B, ePhase (β * (k : ℝ))‖ ≤ 2 :=
        (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans hnorm
      rw [le_div_iff₀ (by positivity : 0 < 2 * distInt β)]
      linarith
    · have hempty : Icc A B = ∅ := Icc_eq_empty hAB
      rw [hempty, Finset.sum_empty, norm_zero]
      exact div_nonneg zero_le_one (by positivity [distInt_nonneg β])

/-! ## Dirichlet Approximation and Minor-Arc Diophantine Property -/

/-- Dirichlet's approximation theorem: for any `α` and `R >= 1`, there exist `1 <= q <= R`
    and `a : ℤ` with `Int.gcd a q = 1` and `|α - a / q| <= 1 / (q * R)`. -/
theorem dirichlet_approx (α : ℝ) (R : ℕ) (hR : 1 ≤ R) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ R ∧ Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (R : ℝ)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  let bucket : ℕ → ℕ := fun k => Nat.floor ((R : ℝ) * Int.fract ((k : ℝ) * α))
  have hmaps : ∀ k ∈ range (R + 1), bucket k ∈ range R := by
    intro k _
    refine mem_range.mpr ?_
    have hlt : (R : ℝ) * Int.fract ((k : ℝ) * α) < (R : ℝ) := by
      have h1 := Int.fract_lt_one ((k : ℝ) * α)
      nlinarith
    exact (Nat.floor_lt (mul_nonneg hRpos.le (Int.fract_nonneg _))).mpr hlt
  have hcard : (range R).card < (range (R + 1)).card := by
    simp only [card_range]
    omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hne, hbeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have horder : ∃ i j : ℕ, i < j ∧ j ≤ R ∧ bucket i = bucket j := by
    have hk1le : k₁ ≤ R := Nat.lt_succ_iff.mp (mem_range.mp hk₁)
    have hk2le : k₂ ≤ R := Nat.lt_succ_iff.mp (mem_range.mp hk₂)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨k₁, k₂, hlt, hk2le, hbeq⟩
    · exact ⟨k₂, k₁, hgt, hk1le, hbeq.symm⟩
  obtain ⟨i, j, hij, hjR, hbij⟩ := horder
  let q₀ : ℕ := j - i
  let a₀ : ℤ := ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋
  have hq₀1 : 1 ≤ q₀ := by omega
  have hq₀R : q₀ ≤ R := by omega
  have hfract_diff : |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| ≤ 1 / (R : ℝ) := by
    have hi_nn : 0 ≤ (R : ℝ) * Int.fract ((i : ℝ) * α) :=
      mul_nonneg hRpos.le (Int.fract_nonneg _)
    have hj_nn : 0 ≤ (R : ℝ) * Int.fract ((j : ℝ) * α) :=
      mul_nonneg hRpos.le (Int.fract_nonneg _)
    have hi1 : (bucket i : ℝ) ≤ (R : ℝ) * Int.fract ((i : ℝ) * α) := Nat.floor_le hi_nn
    have hi2 : (R : ℝ) * Int.fract ((i : ℝ) * α) < (bucket i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj1 : (bucket j : ℝ) ≤ (R : ℝ) * Int.fract ((j : ℝ) * α) := Nat.floor_le hj_nn
    have hj2 : (R : ℝ) * Int.fract ((j : ℝ) * α) < (bucket j : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← hbij] at hj1 hj2
    have habs : |(R : ℝ) * (Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α))| ≤ 1 := by
      rw [mul_sub, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hRpos] at habs
    rw [le_div_iff₀ hRpos]
    linarith
  have hlin : (q₀ : ℝ) * α - (a₀ : ℝ) = Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
    dsimp only [q₀, a₀]
    rw [Nat.cast_sub hij.le, Int.cast_sub]
    have hi := Int.floor_add_fract ((i : ℝ) * α)
    have hj := Int.floor_add_fract ((j : ℝ) * α)
    linarith
  let g : ℕ := Int.gcd a₀ q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  let q : ℕ := q₀ / g
  let a : ℤ := a₀ / (g : ℤ)
  have hg_dvd_q : g ∣ q₀ := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a₀ (q₀ : ℤ))
  have hg_dvd_a : (g : ℤ) ∣ a₀ := Int.gcd_dvd_left a₀ (q₀ : ℤ)
  have hq_mul : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q
  have ha_mul : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_a
  have hq1 : 1 ≤ q := by
    by_contra hlt
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos (fun hp => hlt hp)
    rw [hq0, zero_mul] at hq_mul
    omega
  have hqR : q ≤ R := (Nat.div_le_self q₀ g).trans hq₀R
  have hcop : Int.gcd a q = 1 := by
    have hmul_gcd : Int.gcd a₀ q₀ = Int.gcd a q * g := by
      rw [← ha_mul, ← hq_mul]
      unfold Int.gcd
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast,
        Nat.gcd_mul_right]
    have h1 : 1 * g = Int.gcd a q * g := by simpa [g] using hmul_gcd
    exact (Nat.eq_of_mul_eq_mul_right hg_pos h1).symm
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq₀pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
  have hfrac_eq : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hqR' : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
    have haR' : (a₀ : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast ha_mul.symm
    rw [haR', hqR', mul_div_mul_right _ _ hgR]
  refine ⟨q, a, hq1, hqR, hcop, ?_⟩
  rw [hfrac_eq]
  have h1 : |α - (a₀ : ℝ) / (q₀ : ℝ)| = |(q₀ : ℝ) * α - (a₀ : ℝ)| / (q₀ : ℝ) := by
    have heq : α - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * α - (a₀ : ℝ)) / (q₀ : ℝ) := by
      field_simp [hq₀pos.ne']
    rw [heq, abs_div, abs_of_pos hq₀pos]
  rw [h1, hlin]
  have hq_le_q₀ : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self q₀ g
  calc |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| / (q₀ : ℝ)
      ≤ (1 / (R : ℝ)) / (q₀ : ℝ) := div_le_div_of_nonneg_right hfract_diff hq₀pos.le
    _ = 1 / ((q₀ : ℝ) * (R : ℝ)) := by field_simp [hq₀pos.ne', hRpos.ne']
    _ ≤ 1 / ((q : ℝ) * (R : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hq_le_q₀ hRpos.le)

/-- Every point in `minorSet Q N` has a reduced rational approximation with `Q < q <= N / Q + 1`
    and `|α - a / q| <= 1 / q^2`. -/
theorem minorSet_diophantine (Q N : ℕ) (hQ : 1 ≤ Q) (hQN : 2 * Q ^ 2 < N)
    {α : ℝ} (hα : α ∈ minorSet Q N) :
    ∃ (q : ℕ) (a : ℤ), Q < q ∧ q ≤ N / Q + 1 ∧ Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
  let R : ℕ := N / Q + 1
  have hR1 : 1 ≤ R := Nat.succ_pos _
  obtain ⟨q, a, hq1, hqR, hcop, happrox⟩ := dirichlet_approx α R hR1
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by nlinarith
    exact_mod_cast this
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hN_lt_QR : (N : ℝ) < (Q : ℝ) * (R : ℝ) := by
    have hnat : N < Q * R := by
      dsimp only [R]
      exact Nat.lt_mul_div_succ N (show 0 < Q by omega)
    exact_mod_cast hnat
  have hinv_lt : 1 / ((q : ℝ) * (R : ℝ)) < (Q : ℝ) / ((q : ℝ) * (N : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hinv_le_QN : 1 / ((q : ℝ) * (R : ℝ)) < (Q : ℝ) / (N : ℝ) := by
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hle : (Q : ℝ) / ((q : ℝ) * (N : ℝ)) ≤ (Q : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNpos]
      have hQNp : 0 < (Q : ℝ) * (N : ℝ) := by positivity
      nlinarith
    exact hinv_lt.trans_le hle
  have hQ_lt_q : Q < q := by
    by_contra hle
    have hqQ : q ≤ Q := not_lt.mp hle
    have hqQR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have hQN_real : 2 * (Q : ℝ) ^ 2 < (N : ℝ) := by exact_mod_cast hQN
    have hIcc := hα.1
    have hnotM := hα.2
    have ha_nn : 0 ≤ a := by
      by_contra hneg
      have ha1 : a ≤ -1 := by omega
      have haR : (a : ℝ) ≤ -1 := by exact_mod_cast ha1
      have hfrac : (a : ℝ) / (q : ℝ) ≤ -(1 / (Q : ℝ)) := by
        rw [div_le_iff₀ hqpos]
        have h1 : (q : ℝ) / (Q : ℝ) ≤ 1 := (div_le_one hQpos).mpr hqQR
        have h2 : -(1 / (Q : ℝ)) * (q : ℝ) = -((q : ℝ) / (Q : ℝ)) := by ring
        linarith
      have hgap : 2 * (Q : ℝ) / (N : ℝ) < 1 / (Q : ℝ) := by
        rw [div_lt_div_iff₀ hNpos hQpos]
        nlinarith
      have hup : α ≤ (a : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (R : ℝ)) := by
        linarith [(abs_le.mp happrox).2]
      have hlo : -(Q : ℝ) / (N : ℝ) ≤ α := hIcc.1
      have hneg_rew : -(Q : ℝ) / (N : ℝ) = -((Q : ℝ) / (N : ℝ)) := by ring
      have hgap2 : 2 * ((Q : ℝ) / (N : ℝ)) < 1 / (Q : ℝ) := by
        simpa [mul_div_assoc] using hgap
      linarith
    have ha_lt_q : a < (q : ℤ) := by
      by_contra hge
      have hge' : (q : ℤ) ≤ a := not_lt.mp hge
      have haR : (q : ℝ) ≤ (a : ℝ) := by exact_mod_cast hge'
      have hfrac : 1 ≤ (a : ℝ) / (q : ℝ) := (one_le_div hqpos).mpr haR
      have hlo : (a : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (R : ℝ)) ≤ α := by
        linarith [(abs_le.mp happrox).1]
      have hup : α ≤ 1 - (Q : ℝ) / (N : ℝ) := hIcc.2
      linarith
    let aN : ℕ := a.toNat
    have haN_cast : (aN : ℤ) = a := Int.toNat_of_nonneg ha_nn
    have haN_R : (aN : ℝ) = (a : ℝ) := by exact_mod_cast haN_cast
    have haN_lt : aN < q := by omega
    have haN_cop : Nat.Coprime aN q := by
      have : a.natAbs = aN := by omega
      unfold Int.gcd at hcop
      rwa [this] at hcop
    have hmem_idx : (q, aN) ∈ majorIndex Q := by
      unfold majorIndex
      refine mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq1, hqQ⟩, ?_⟩
      exact mem_image.mpr ⟨aN, mem_filter.mpr ⟨mem_range.mpr haN_lt, haN_cop⟩, rfl⟩
    have hmem_arc : α ∈ majorArc Q N q aN := by
      unfold majorArc
      rw [Set.mem_Icc, haN_R]
      have hab := abs_le.mp happrox
      constructor <;> linarith
    exact hnotM (Set.mem_iUnion₂.mpr ⟨(q, aN), hmem_idx, hmem_arc⟩)
  refine ⟨q, a, hQ_lt_q, hqR, hcop, ?_⟩
  have hq_le_R : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqR
  calc |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (R : ℝ)) := happrox
    _ ≤ 1 / (q : ℝ) ^ 2 := by
        rw [sq]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hq_le_R hqpos.le)

/-! ## Reciprocal-Distance Sum over Multiples of an Irrational Approximated by a/q -/

lemma sum_distBound_le (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hcop : Int.gcd a q = 1)
    (α : ℝ) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (X : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ r ∈ Icc 1 X, distBound Y (α * (r : ℝ))) ≤
      5 * ((X : ℝ) / (q : ℝ) + 1) * (Y + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  -- Step 1: Embed r in Icc 1 X into blocks (k, j) in range (X / q + 1) x range q
  let embed : ℕ → ℕ × ℕ := fun r => (r / q, r % q)
  have hinj : Set.InjOn embed (Icc 1 X : Set ℕ) := by
    intro r₁ _ r₂ _ h
    have h1 : r₁ / q = r₂ / q := congrArg Prod.fst h
    have h2 : r₁ % q = r₂ % q := congrArg Prod.snd h
    have e1 := Nat.div_add_mod r₁ q
    have e2 := Nat.div_add_mod r₂ q
    rw [← e1, ← e2, h1, h2]
  have hsub : (Icc 1 X).image embed ⊆ range (X / q + 1) ×ˢ range q := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr (Nat.mod_lt r hq_pos)⟩
    have hrX : r ≤ X := (mem_Icc.mp hr).2
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hrX)
  have hstep1 : (∑ r ∈ Icc 1 X, distBound Y (α * (r : ℝ))) ≤
      ∑ k ∈ range (X / q + 1), ∑ j ∈ range q, distBound Y (α * ((k * q + j : ℕ) : ℝ)) := by
    calc (∑ r ∈ Icc 1 X, distBound Y (α * (r : ℝ)))
        = ∑ r ∈ Icc 1 X, distBound Y (α * (((embed r).1 * q + (embed r).2 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          dsimp only [embed]
          rw [mul_comm (r / q) q, Nat.div_add_mod]
      _ = ∑ p ∈ (Icc 1 X).image embed, distBound Y (α * ((p.1 * q + p.2 : ℕ) : ℝ)) :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => distBound Y (α * ((p.1 * q + p.2 : ℕ) : ℝ)))
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ p ∈ range (X / q + 1) ×ˢ range q, distBound Y (α * ((p.1 * q + p.2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => distBound_nonneg hY _)
      _ = ∑ k ∈ range (X / q + 1), ∑ j ∈ range q, distBound Y (α * ((k * q + j : ℕ) : ℝ)) :=
          Finset.sum_product _ _ _
  -- Step 2: Bound a single block of length q
  have hblock : ∀ k : ℕ,
      (∑ j ∈ range q, distBound Y (α * ((k * q + j : ℕ) : ℝ))) ≤
        5 * (Y + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    intro k
    let θ : ℝ := α * ((k * q : ℕ) : ℝ)
    let mk : ℤ := round ((q : ℝ) * θ)
    let perm : ℕ → ℕ := fun j => ((a * (j : ℤ) + mk) % (q : ℤ)).toNat
    have hperm_maps : ∀ j ∈ range q, perm j ∈ range q := by
      intro j _
      refine mem_range.mpr ?_
      dsimp only [perm]
      have hmod_nn : 0 ≤ (a * (j : ℤ) + mk) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne')
      have hmod_lt : (a * (j : ℤ) + mk) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq_pos)
      omega
    have hperm_inj : Set.InjOn perm (range q : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ hpeq
      have h1 : j₁ < q := mem_range.mp hj₁
      have h2 : j₂ < q := mem_range.mp hj₂
      have hm1 : 0 ≤ (a * (j₁ : ℤ) + mk) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne')
      have hm2 : 0 ≤ (a * (j₂ : ℤ) + mk) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne')
      have hmod_eq : (a * (j₁ : ℤ) + mk) % (q : ℤ) = (a * (j₂ : ℤ) + mk) % (q : ℤ) := by
        dsimp only [perm] at hpeq
        omega
      have hdvd : (q : ℤ) ∣ a * ((j₁ : ℤ) - (j₂ : ℤ)) := by
        have hsub0 : ((a * (j₁ : ℤ) + mk) - (a * (j₂ : ℤ) + mk)) % (q : ℤ) = 0 := by
          rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
        have hrew : (a * (j₁ : ℤ) + mk) - (a * (j₂ : ℤ) + mk) = a * ((j₁ : ℤ) - (j₂ : ℤ)) := by ring
        rw [hrew] at hsub0
        exact Int.dvd_of_emod_eq_zero hsub0
      have hdvd_j : (q : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := by
        have hcop_int : IsCoprime (q : ℤ) a := by
          have hg : Int.gcd (q : ℤ) a = 1 := by rw [Int.gcd_comm]; exact hcop
          have hbez := Int.gcd_eq_gcd_ab (q : ℤ) a
          rw [hg] at hbez
          exact ⟨Int.gcdA (q : ℤ) a, Int.gcdB (q : ℤ) a, by linear_combination hbez.symm⟩
        exact hcop_int.dvd_of_dvd_mul_left hdvd
      obtain ⟨t, ht⟩ := hdvd_j
      have ht0 : t = 0 := by
        by_contra htn
        have habs : (q : ℤ) ≤ |(q : ℤ) * t| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hq_pos : (0 : ℤ) < (q : ℤ))]
          have : 1 ≤ |t| := Int.one_le_abs htn
          nlinarith
        rw [← ht] at habs
        have : |(j₁ : ℤ) - (j₂ : ℤ)| < (q : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      rw [ht0, mul_zero] at ht
      omega
    have hperm_img : (range q).image perm = range q :=
      Finset.eq_of_subset_of_card_le
        (fun u hu => by obtain ⟨j, hj, rfl⟩ := mem_image.mp hu; exact hperm_maps j hj)
        (by rw [card_image_of_injOn hperm_inj])
    -- Pointwise bound in terms of perm j
    let f_u : ℕ → ℝ := fun u =>
      if u < 3 ∨ q < u + 3 then Y else (q : ℝ) / ((min u (q - u) : ℕ) : ℝ)
    have hterm_le : ∀ j ∈ range q, distBound Y (α * ((k * q + j : ℕ) : ℝ)) ≤ f_u (perm j) := by
      intro j hj
      dsimp only [f_u]
      split_ifs with hbad
      · exact distBound_le_left _
      · push Not at hbad
        obtain ⟨hu3, huq⟩ := hbad
        set u : ℕ := perm j
        have hu_lt : u < q := mem_range.mp (hperm_maps j hj)
        have hmin_ge3 : 3 ≤ min u (q - u) := le_min hu3 (by omega)
        have hmin_pos : (0 : ℝ) < ((min u (q - u) : ℕ) : ℝ) := by exact_mod_cast (show 0 < min u (q - u) by omega)
        set m : ℤ := round (α * ((k * q + j : ℕ) : ℝ))
        have hu_mod : (u : ℤ) = (a * (j : ℤ) + mk) % (q : ℤ) := by
          dsimp only [u, perm]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq_pos.ne'))
        let Z : ℤ := a * (j : ℤ) + mk - (q : ℤ) * m
        have hZ_ge : ((min u (q - u) : ℕ) : ℝ) ≤ |(Z : ℝ)| := by
          have hZ_mod : Z % (q : ℤ) = (u : ℤ) := by
            dsimp only [Z]
            rw [Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod, ← hu_mod]
          have hZ_rep : Z = (q : ℤ) * (Z / (q : ℤ)) + (u : ℤ) := by
            have h1 := Int.emod_add_mul_ediv Z (q : ℤ)
            omega
          have hZ_abs : ((min u (q - u) : ℕ) : ℤ) ≤ |Z| := by
            rcases le_or_gt 0 (Z / (q : ℤ)) with hnn | hneg
            · have hge_u : (u : ℤ) ≤ Z := by nlinarith
              have hmin_u : ((min u (q - u) : ℕ) : ℤ) ≤ (u : ℤ) := by exact_mod_cast min_le_left u (q - u)
              have : Z ≤ |Z| := le_abs_self Z
              omega
            · have hle_neg : Z ≤ (u : ℤ) - (q : ℤ) := by nlinarith
              have hmin_qu : ((min u (q - u) : ℕ) : ℤ) ≤ (q : ℤ) - (u : ℤ) := by
                have h1 : min u (q - u) ≤ q - u := min_le_right u (q - u)
                omega
              have : -Z ≤ |Z| := neg_le_abs Z
              omega
          have hR : ((min u (q - u) : ℕ) : ℝ) ≤ ((|Z| : ℤ) : ℝ) := by exact_mod_cast hZ_abs
          simpa [Int.cast_abs] using hR
        have hdecomp : (q : ℝ) * (α * ((k * q + j : ℕ) : ℝ) - (m : ℝ)) =
            (Z : ℝ) + ((q : ℝ) * θ - (mk : ℝ)) + (q : ℝ) * (α - (a : ℝ) / (q : ℝ)) * (j : ℝ) := by
          dsimp only [Z, θ]
          push_cast
          field_simp [hqR_pos.ne']
          ring
        have herr1 : |(q : ℝ) * θ - (mk : ℝ)| ≤ 1 / 2 := abs_sub_round ((q : ℝ) * θ)
        have herr2 : |(q : ℝ) * (α - (a : ℝ) / (q : ℝ)) * (j : ℝ)| ≤ 1 := by
          have hj_le : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_range.mp hj).le
          rw [abs_mul, abs_mul, abs_of_pos hqR_pos, abs_of_nonneg (show 0 ≤ (j : ℝ) from Nat.cast_nonneg j)]
          calc (q : ℝ) * |α - (a : ℝ) / (q : ℝ)| * (j : ℝ)
              ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) * (q : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left happrox hqR_pos.le) hj_le
                  (Nat.cast_nonneg j) (by positivity)
            _ = 1 := by field_simp [hqR_pos.ne']
        have hqdist : (1 / 2 : ℝ) * ((min u (q - u) : ℕ) : ℝ) ≤
            (q : ℝ) * distInt (α * ((k * q + j : ℕ) : ℝ)) := by
          have hlhs : (q : ℝ) * distInt (α * ((k * q + j : ℕ) : ℝ)) =
              |(q : ℝ) * (α * ((k * q + j : ℕ) : ℝ) - (m : ℝ))| := by
            unfold distInt
            rw [abs_mul, abs_of_pos hqR_pos]
          rw [hlhs, hdecomp]
          have htri : |(Z : ℝ)| ≤ |(Z : ℝ) + ((q : ℝ) * θ - (mk : ℝ)) +
              (q : ℝ) * (α - (a : ℝ) / (q : ℝ)) * (j : ℝ)| +
              |(q : ℝ) * θ - (mk : ℝ)| + |(q : ℝ) * (α - (a : ℝ) / (q : ℝ)) * (j : ℝ)| := by
            have h1 : (Z : ℝ) = ((Z : ℝ) + ((q : ℝ) * θ - (mk : ℝ)) +
                (q : ℝ) * (α - (a : ℝ) / (q : ℝ)) * (j : ℝ)) -
                (((q : ℝ) * θ - (mk : ℝ)) + (q : ℝ) * (α - (a : ℝ) / (q : ℝ)) * (j : ℝ)) := by ring
            have h2 := abs_sub ((Z : ℝ) + ((q : ℝ) * θ - (mk : ℝ)) +
                (q : ℝ) * (α - (a : ℝ) / (q : ℝ)) * (j : ℝ))
                (((q : ℝ) * θ - (mk : ℝ)) + (q : ℝ) * (α - (a : ℝ) / (q : ℝ)) * (j : ℝ))
            have h3 := abs_add_le ((q : ℝ) * θ - (mk : ℝ)) ((q : ℝ) * (α - (a : ℝ) / (q : ℝ)) * (j : ℝ))
            rw [← h1] at h2
            linarith
          have hmin3R : (3 : ℝ) ≤ ((min u (q - u) : ℕ) : ℝ) := by exact_mod_cast hmin_ge3
          linarith
        have hdist_pos : 0 < distInt (α * ((k * q + j : ℕ) : ℝ)) := by
          nlinarith
        calc distBound Y (α * ((k * q + j : ℕ) : ℝ))
            ≤ 1 / (2 * distInt (α * ((k * q + j : ℕ) : ℝ))) := distBound_le_inv hdist_pos
          _ ≤ (q : ℝ) / ((min u (q - u) : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hmin_pos]
              linarith
    have hsum_u : (∑ j ∈ range q, distBound Y (α * ((k * q + j : ℕ) : ℝ))) ≤
        ∑ u ∈ range q, f_u u := by
      calc (∑ j ∈ range q, distBound Y (α * ((k * q + j : ℕ) : ℝ)))
          ≤ ∑ j ∈ range q, f_u (perm j) := Finset.sum_le_sum hterm_le
        _ = ∑ u ∈ (range q).image perm, f_u u :=
            (Finset.sum_image (fun x hx y hy h => hperm_inj hx hy h)).symm
        _ = ∑ u ∈ range q, f_u u := by rw [hperm_img]
    refine hsum_u.trans ?_
    let Bad := (range q).filter (fun u => u < 3 ∨ q < u + 3)
    let Good := (range q).filter (fun u => ¬ (u < 3 ∨ q < u + 3))
    rw [← Finset.sum_filter_add_sum_filter_not (range q) (fun u => u < 3 ∨ q < u + 3) f_u]
    have hBad_card : Bad.card ≤ 5 := by
      have hsubB : Bad ⊆ {0, 1, 2, q - 2, q - 1} := by
        intro u hu
        obtain ⟨hr, hor⟩ := mem_filter.mp hu
        have hlt : u < q := mem_range.mp hr
        simp only [mem_insert, mem_singleton]
        omega
      calc Bad.card ≤ ({0, 1, 2, q - 2, q - 1} : Finset ℕ).card := card_le_card hsubB
        _ ≤ 5 := by
            refine (card_insert_le ..).trans ?_
            refine Nat.add_le_add_right ((card_insert_le ..).trans ?_) 1
            refine Nat.add_le_add_right ((card_insert_le ..).trans ?_) 1
            refine Nat.add_le_add_right ((card_insert_le ..).trans ?_) 1
            simp
    have hBad_sum : (∑ u ∈ Bad, f_u u) ≤ 5 * Y := by
      have hcongr : ∀ u ∈ Bad, f_u u = Y := fun u hu => by
        dsimp only [f_u]; rw [ite_eq_left (mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBad_card) hY
    have hGood_sum : (∑ u ∈ Good, f_u u) ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      have h1 : (∑ u ∈ Good, f_u u) ≤
          (q : ℝ) * ((∑ u ∈ Good, (1 : ℝ) / (u : ℝ)) +
            (∑ u ∈ Good, (1 : ℝ) / ((q - u : ℕ) : ℝ))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum (fun u hu => ?_)
        have hnot := (mem_filter.mp hu).2
        have hlt : u < q := mem_range.mp (mem_filter.mp hu).1
        dsimp only [f_u]
        rw [ite_eq_right hnot]
        have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
        have hqu0 : (0 : ℝ) < ((q - u : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - u by omega)
        rcases le_total u (q - u) with h | h
        · rw [min_eq_left h]
          have : (q : ℝ) / (u : ℝ) = (q : ℝ) * (1 / (u : ℝ)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hqR_pos.le
        · rw [min_eq_right h]
          have : (q : ℝ) / ((q - u : ℕ) : ℝ) = (q : ℝ) * (1 / ((q - u : ℕ) : ℝ)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hqR_pos.le
      have hGood_sub1 : Good ⊆ Icc 1 q := by
        intro u hu
        have hlt : u < q := mem_range.mp (mem_filter.mp hu).1
        have hnot := (mem_filter.mp hu).2
        exact mem_Icc.mpr ⟨by omega, hlt.le⟩
      have hs1 : (∑ u ∈ Good, (1 : ℝ) / (u : ℝ)) ≤ 1 + Real.log (q : ℝ) := by
        calc (∑ u ∈ Good, (1 : ℝ) / (u : ℝ))
            ≤ ∑ u ∈ Icc 1 q, (1 : ℝ) / (u : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hGood_sub1 (fun _ _ _ => by positivity)
          _ ≤ 1 + Real.log (max 1 (q : ℝ)) := harmonic_Icc_le q
          _ = 1 + Real.log (q : ℝ) := by rw [max_eq_right (by exact_mod_cast hq)]
      have hs2 : (∑ u ∈ Good, (1 : ℝ) / ((q - u : ℕ) : ℝ)) ≤ 1 + Real.log (q : ℝ) := by
        have hinj2 : Set.InjOn (fun u => q - u) (Good : Set ℕ) := by
          intro u₁ hu₁ u₂ hu₂ h
          have h1 : u₁ < q := mem_range.mp (mem_filter.mp hu₁).1
          have h2 : u₂ < q := mem_range.mp (mem_filter.mp hu₂).1
          dsimp only at h
          omega
        have hsub2 : Good.image (fun u => q - u) ⊆ Icc 1 q := by
          intro d hd
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
          have hlt : u < q := mem_range.mp (mem_filter.mp hu).1
          exact mem_Icc.mpr ⟨by omega, Nat.sub_le q u⟩
        calc (∑ u ∈ Good, (1 : ℝ) / ((q - u : ℕ) : ℝ))
            = ∑ d ∈ Good.image (fun u => q - u), (1 : ℝ) / (d : ℝ) :=
              (Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ))
                (fun x hx y hy h => hinj2 hx hy h)).symm
          _ ≤ ∑ d ∈ Icc 1 q, (1 : ℝ) / (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
          _ ≤ 1 + Real.log (max 1 (q : ℝ)) := harmonic_Icc_le q
          _ = 1 + Real.log (q : ℝ) := by rw [max_eq_right (by exact_mod_cast hq)]
      calc (∑ u ∈ Good, f_u u)
          ≤ (q : ℝ) * ((∑ u ∈ Good, (1 : ℝ) / (u : ℝ)) +
              (∑ u ∈ Good, (1 : ℝ) / ((q - u : ℕ) : ℝ))) := h1
        _ ≤ (q : ℝ) * ((1 + Real.log (q : ℝ)) + (1 + Real.log (q : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hqR_pos.le
        _ = 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    nlinarith
  calc (∑ r ∈ Icc 1 X, distBound Y (α * (r : ℝ)))
      ≤ ∑ k ∈ range (X / q + 1), ∑ j ∈ range q, distBound Y (α * ((k * q + j : ℕ) : ℝ)) := hstep1
    _ ≤ ∑ _k ∈ range (X / q + 1), (5 * (Y + (q : ℝ) * (1 + Real.log (q : ℝ)))) :=
        Finset.sum_le_sum (fun k _ => hblock k)
    _ = ((X / q + 1 : ℕ) : ℝ) * (5 * (Y + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ ((X : ℝ) / (q : ℝ) + 1) * (5 * (Y + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by
          have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
          positivity)
        have hdiv : ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / (q : ℝ) := by
          rw [le_div_iff₀ hqR_pos]
          exact_mod_cast Nat.div_mul_le_self X q
        push_cast
        linarith
    _ = 5 * ((X : ℝ) / (q : ℝ) + 1) * (Y + (q : ℝ) * (1 + Real.log (q : ℝ))) := by ring

/-! ## Weyl Differencing for Quadratic Exponential Sums -/

lemma weyl_quad_sum_sq_le (A B : ℕ) (β : ℝ) :
    ‖∑ k ∈ Icc A B, ePhase (β * (k : ℝ) ^ 2)‖ ^ 2 ≤
      ((Icc A B).card : ℝ) +
        2 * ∑ h ∈ Icc 1 (B - A), distBound ((Icc A B).card : ℝ) (2 * β * (h : ℝ)) := by
  let S : ℂ := ∑ k ∈ Icc A B, ePhase (β * (k : ℝ) ^ 2)
  have hS_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ ∈ Icc A B, ∑ k₂ ∈ Icc A B,
        ePhase (β * ((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2)) := by
    have h1 : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * conj S := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    rw [h1]
    have hconj : conj S = ∑ k ∈ Icc A B, ePhase (-(β * (k : ℝ) ^ 2)) := by
      dsimp only [S]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun k _ => star_ePhase _)
    rw [hconj]
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    rw [← ePhase_add]
    congr 1
    ring
  have hS_re : ‖S‖ ^ 2 = (∑ p ∈ Icc A B ×ˢ Icc A B,
      ePhase (β * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2))).re := by
    have hprod : (∑ p ∈ Icc A B ×ˢ Icc A B, ePhase (β * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2))) =
        ∑ k₁ ∈ Icc A B, ∑ k₂ ∈ Icc A B, ePhase (β * ((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2)) :=
      Finset.sum_product _ _ _
    have h := congrArg Complex.re (hS_sq.trans hprod.symm)
    rw [Complex.ofReal_re] at h
    exact h
  let D := (Icc A B ×ˢ Icc A B).filter (fun p => p.1 = p.2)
  let G := (Icc A B ×ˢ Icc A B).filter (fun p => p.2 < p.1)
  let L := (Icc A B ×ˢ Icc A B).filter (fun p => p.1 < p.2)
  let f : ℕ × ℕ → ℂ := fun p => ePhase (β * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2))
  have hpart : (∑ p ∈ Icc A B ×ˢ Icc A B, f p) =
      (∑ p ∈ D, f p) + (∑ p ∈ G, f p) + (∑ p ∈ L, f p) := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Icc A B ×ˢ Icc A B) (fun p => p.1 = p.2) f
    have hrest : (Icc A B ×ˢ Icc A B).filter (fun p => ¬ p.1 = p.2) = G ∪ L := by
      ext p
      simp only [mem_filter, mem_union, G, L]
      constructor
      · rintro ⟨hp, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hp, hlt⟩
        · exact Or.inl ⟨hp, hgt⟩
      · rintro (⟨hp, hgt⟩ | ⟨hp, hlt⟩)
        · exact ⟨hp, by omega⟩
        · exact ⟨hp, by omega⟩
    have hdisj : Disjoint G L := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_filter.mp hp1).2
      have h2 := (mem_filter.mp hp2).2
      omega
    rw [← h1, hrest, Finset.sum_union hdisj, add_assoc]
  have hD_val : (∑ p ∈ D, f p).re = ((Icc A B).card : ℝ) := by
    have h1 : ∀ p ∈ D, f p = 1 := fun p hp => by
      have heq : p.1 = p.2 := (mem_filter.mp hp).2
      dsimp only [f]
      rw [heq, sub_self, mul_zero, ePhase_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re]
    have hcard : D.card = (Icc A B).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro p hp q hq heq
        have hp' := (mem_filter.mp hp).2
        have hq' := (mem_filter.mp hq).2
        exact Prod.ext heq (hp'.symm.trans (heq.trans hq'))
      · intro k hk
        exact ⟨(k, k), mem_filter.mpr ⟨mem_product.mpr ⟨hk, hk⟩, rfl⟩, rfl⟩
    rw [hcard]
  have hL_eq_conj : (∑ p ∈ L, f p) = conj (∑ p ∈ G, f p) := by
    rw [map_sum]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpr
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hpr, hgt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpr
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hgt⟩, rfl⟩
    · intro p _
      dsimp only [f]
      rw [star_ePhase]
      congr 1
      ring
  have hG_bound : ‖∑ p ∈ G, f p‖ ≤
      ∑ h ∈ Icc 1 (B - A), distBound ((Icc A B).card : ℝ) (2 * β * (h : ℝ)) := by
    have hfib : (∑ p ∈ G, f p) =
        ∑ h ∈ Icc 1 (B - A), ∑ k ∈ Icc A (B - h),
          ePhase (β * (h : ℝ) ^ 2) * ePhase ((2 * β * (h : ℝ)) * (k : ℝ)) := by
      have hsig : (∑ h ∈ Icc 1 (B - A), ∑ k ∈ Icc A (B - h),
            ePhase (β * (h : ℝ) ^ 2) * ePhase ((2 * β * (h : ℝ)) * (k : ℝ))) =
          ∑ x ∈ (Icc 1 (B - A)).sigma (fun h => Icc A (B - h)),
            ePhase (β * (x.1 : ℝ) ^ 2) * ePhase ((2 * β * (x.1 : ℝ)) * (x.2 : ℝ)) :=
        (Finset.sum_sigma (Icc 1 (B - A)) (fun h => Icc A (B - h))
          (fun x => ePhase (β * (x.1 : ℝ) ^ 2) * ePhase ((2 * β * (x.1 : ℝ)) * (x.2 : ℝ)))).symm
      rw [hsig]
      refine Finset.sum_bij (fun p _ => (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpr, hlt⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hpr
        obtain ⟨hA1, h1B⟩ := mem_Icc.mp h1
        obtain ⟨hA2, h2B⟩ := mem_Icc.mp h2
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
          mem_Icc.mpr ⟨hA2, by dsimp only; omega⟩⟩
      · intro p hp q hq heq
        have hp' := (mem_filter.mp hp).2
        have hq' := (mem_filter.mp hq).2
        have h2 : p.2 = q.2 := congrArg Sigma.snd heq
        have h1 : p.1 - p.2 = q.1 - q.2 := congrArg Sigma.fst heq
        exact Prod.ext (by omega) h2
      · intro x hx
        obtain ⟨hh, hk⟩ := mem_sigma.mp hx
        obtain ⟨h1, hBA⟩ := mem_Icc.mp hh
        obtain ⟨hAk, hkB⟩ := mem_Icc.mp hk
        refine ⟨(x.2 + x.1, x.2), ?_, ?_⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
            mem_Icc.mpr ⟨hAk, by omega⟩⟩, by omega⟩
        · ext
          · change x.2 + x.1 - x.2 = x.1; omega
          · rfl
      · intro p hp
        have hlt : p.2 < p.1 := (mem_filter.mp hp).2
        dsimp only [f]
        rw [← ePhase_add]
        congr 1
        have hsub : ((p.1 - p.2 : ℕ) : ℝ) = (p.1 : ℝ) - (p.2 : ℝ) := Nat.cast_sub hlt.le
        rw [hsub]
        ring
    rw [hfib]
    calc ‖∑ h ∈ Icc 1 (B - A), ∑ k ∈ Icc A (B - h),
            ePhase (β * (h : ℝ) ^ 2) * ePhase ((2 * β * (h : ℝ)) * (k : ℝ))‖
        ≤ ∑ h ∈ Icc 1 (B - A), ‖∑ k ∈ Icc A (B - h),
            ePhase (β * (h : ℝ) ^ 2) * ePhase ((2 * β * (h : ℝ)) * (k : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ Icc 1 (B - A), distBound ((Icc A B).card : ℝ) (2 * β * (h : ℝ)) := by
          refine Finset.sum_le_sum (fun h _ => ?_)
          rw [← Finset.mul_sum, norm_mul, norm_ePhase, one_mul]
          refine norm_sum_ePhase_linear_le A (B - h) (2 * β * (h : ℝ)) ((Icc A B).card : ℝ) ?_
          exact_mod_cast card_le_card (Icc_subset_Icc le_rfl (Nat.sub_le B h))
  rw [hS_re, hpart, Complex.add_re, Complex.add_re, hD_val, hL_eq_conj, Complex.conj_re]
  have hre_le : (∑ p ∈ G, f p).re ≤ ‖∑ p ∈ G, f p‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  linarith

/-! ## Vaughan's Identity for Quadratic von Mangoldt Sums -/

/-- Type-I coefficient `a_m = sum_{d | m, d <= U, m/d <= V} mu(d) * Lambda(m / d)`. -/
def vaughanCoeffA (U V m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (m / d)

/-- Type-II coefficient `b_m = sum_{d | m, d <= U} mu(d)`. -/
def vaughanCoeffB (U m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors.filter (fun d => d ≤ U), ((ArithmeticFunction.moebius d : ℤ) : ℝ)

private lemma abs_moebius_le_one (d : ℕ) : |ArithmeticFunction.moebius d| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
  · simp [ArithmeticFunction.moebius, hsq]

lemma abs_vaughanCoeffA_le (U V m : ℕ) : |vaughanCoeffA U V m| ≤ Real.log (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp [vaughanCoeffA]
  unfold vaughanCoeffA
  calc |∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (m / d)|
      ≤ ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V),
          |((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (m / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V),
          ArithmeticFunction.vonMangoldt (m / d) := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hmu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast abs_moebius_le_one d
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hmu
    _ ≤ ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt (m / d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ r ∈ m.divisors, ArithmeticFunction.vonMangoldt r := by
        refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
        · intro d hd
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
          have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
          have hpos : 0 < m / d₁ :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_divisors hd₁))
              (Nat.pos_of_mem_divisors hd₁)
          exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans (heq ▸ h2).symm)
        · intro r hr
          refine ⟨m / r, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr), hm⟩, ?_⟩
          exact Nat.div_div_self (Nat.dvd_of_mem_divisors hr) hm
        · intro _ _; rfl
    _ = Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_sum

lemma abs_vaughanCoeffB_le (U m : ℕ) : |vaughanCoeffB U m| ≤ (m.divisors.card : ℝ) := by
  unfold vaughanCoeffB
  calc |∑ d ∈ m.divisors.filter (fun d => d ≤ U), ((ArithmeticFunction.moebius d : ℤ) : ℝ)|
      ≤ ∑ d ∈ m.divisors.filter (fun d => d ≤ U), |((ArithmeticFunction.moebius d : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors.filter (fun d => d ≤ U), (1 : ℝ) := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        exact_mod_cast abs_moebius_le_one d
    _ = ((m.divisors.filter (fun d => d ≤ U)).card : ℝ) := by simp
    _ ≤ (m.divisors.card : ℝ) := by exact_mod_cast card_filter_le _ _

private lemma vaughanCoeffB_one (U : ℕ) (hU : 1 ≤ U) : vaughanCoeffB U 1 = 1 := by
  unfold vaughanCoeffB
  have h : (1 : ℕ).divisors.filter (fun d => d ≤ U) = {1} := by
    ext d
    simp only [Nat.divisors_one, mem_filter, mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hd; subst hd; exact ⟨rfl, hU⟩
  rw [h, Finset.sum_singleton]
  simp

private lemma vaughanCoeffB_eq_zero_of_le (U m : ℕ) (hm2 : 2 ≤ m) (hmU : m ≤ U) :
    vaughanCoeffB U m = 0 := by
  unfold vaughanCoeffB
  have hfilt : m.divisors.filter (fun d => d ≤ U) = m.divisors := by
    ext d
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hd
    exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hmU
  rw [hfilt]
  have hZ : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne (by omega : m ≠ 1)] at h
    have hrew : (∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
        ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        exact Nat.mem_divisors.mpr ⟨⟨x.2, hx'.1.symm⟩, hx'.2⟩
      · intro x hx y hy hxy
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hy' := Nat.mem_divisorsAntidiagonal.mp hy
        have hx1 : 0 < x.1 := Nat.pos_of_ne_zero (fun h0 => hx'.2 (by rw [← hx'.1, h0, zero_mul]))
        exact Prod.ext hxy (Nat.eq_of_mul_eq_mul_left hx1 (hx'.1.trans (hxy ▸ hy'.1.symm)))
      · intro d hd
        have hd' := Nat.mem_divisors.mp hd
        exact ⟨(d, m / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd'.1, hd'.2⟩, rfl⟩
      · intro x hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hx2 : x.2 ≠ 0 := fun h0 => hx'.2 (by rw [← hx'.1, h0, mul_zero])
        simp [ArithmeticFunction.zeta_apply, hx2]
    rwa [hrew] at h
  have hR : (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by push_cast; rfl
  rw [hR, hZ, Int.cast_zero]

private lemma vaughan_pointwise (U V n : ℕ) (hU : 1 ≤ U) (_hV : 1 ≤ V) (hn : 1 ≤ n) :
    ArithmeticFunction.vonMangoldt n =
      (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) +
      (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), vaughanCoeffA U V m) -
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) := by
  have hn0 : n ≠ 0 := by omega
  -- Step 1: Expand log(n/d) = sum_{r | (n/d)} Lambda(r)
  let Pairs := (n.divisors.filter (fun d => d ≤ U)).sigma (fun d => (n / d).divisors)
  have hlog_expand : (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) =
      ∑ p ∈ Pairs, ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) *
        ArithmeticFunction.vonMangoldt p.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
  -- Split Pairs into r <= V and r > V
  have hsplit := Finset.sum_filter_add_sum_filter_not Pairs (fun p => p.2 ≤ V)
    (fun p => ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2)
  -- Part A (p.2 <= V) equals sum_{m | n, m <= U*V} vaughanCoeffA U V m
  have hpartA : (∑ p ∈ Pairs.filter (fun p => p.2 ≤ V),
      ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2) =
      ∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), vaughanCoeffA U V m := by
    have hrhsA : (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), vaughanCoeffA U V m) =
        ∑ x ∈ (n.divisors.filter (fun m => m ≤ U * V)).sigma
            (fun m => m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V)),
          ((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (x.1 / x.2) := by
      unfold vaughanCoeffA
      symm
      exact Finset.sum_sigma _ _ _
    rw [hrhsA]
    refine Finset.sum_bij (fun p _ => (⟨p.1 * p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hrV⟩ := mem_filter.mp hp
      obtain ⟨hd, hr⟩ := mem_sigma.mp hP
      obtain ⟨hdn, hdU⟩ := mem_filter.mp hd
      have hd_dvd : p.1 ∣ n := Nat.dvd_of_mem_divisors hdn
      have hr_dvd : p.2 ∣ n / p.1 := Nat.dvd_of_mem_divisors hr
      have hm_dvd : p.1 * p.2 ∣ n := by
        obtain ⟨t, ht⟩ := hr_dvd
        refine ⟨t, ?_⟩
        calc n = p.1 * (n / p.1) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = p.1 * (p.2 * t) := by rw [ht]
          _ = p.1 * p.2 * t := by ring
      have hd_pos : 0 < p.1 := Nat.pos_of_mem_divisors hdn
      have hr_pos : 0 < p.2 := Nat.pos_of_mem_divisors hr
      have hm0 : p.1 * p.2 ≠ 0 := (Nat.mul_pos hd_pos hr_pos).ne'
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm_dvd, hn0⟩,
        Nat.mul_le_mul hdU hrV⟩, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, hm0⟩,
        hdU, by rw [Nat.mul_div_cancel_left p.2 hd_pos]; exact hrV⟩⟩
    · intro p hp q hq heq
      have h1 : p.1 = q.1 := congrArg Sigma.snd heq
      have hprod : p.1 * p.2 = q.1 * q.2 := congrArg Sigma.fst heq
      have hp1 : 0 < p.1 := Nat.pos_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1
      have h2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1 (hprod.trans (by rw [h1]))
      cases p; cases q
      simp only at h1 h2
      subst h1; subst h2; rfl
    · intro x hx
      obtain ⟨hm, hd⟩ := mem_sigma.mp hx
      obtain ⟨hmn, hmUV⟩ := mem_filter.mp hm
      obtain ⟨hdm, hdU, hmdV⟩ := mem_filter.mp hd
      have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hdm
      have hm_dvd : x.1 ∣ n := Nat.dvd_of_mem_divisors hmn
      have hd_dvd_m : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hdm
      have hd_dvd_n : x.2 ∣ n := hd_dvd_m.trans hm_dvd
      have hr_dvd : x.1 / x.2 ∣ n / x.2 := Nat.div_dvd_div hd_dvd_m hm_dvd
      have hnd0 : n / x.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd_dvd_n) hd_pos).ne'
      refine ⟨⟨x.2, x.1 / x.2⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd_dvd_n, hn0⟩, hdU⟩,
        Nat.mem_divisors.mpr ⟨hr_dvd, hnd0⟩⟩, hmdV⟩, ?_⟩
      ext
      · change x.2 * (x.1 / x.2) = x.1
        exact Nat.mul_div_cancel' hd_dvd_m
      · rfl
    · intro p hp
      have hp1 : 0 < p.1 := Nat.pos_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1
      change ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2 =
        ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (p.1 * p.2 / p.1)
      rw [Nat.mul_div_cancel_left p.2 hp1]
  -- Part B (p.2 > V) equals sum_{m | n, n/m > V} vaughanCoeffB U m * Lambda(n / m)
  have hpartB : (∑ p ∈ Pairs.filter (fun p => ¬ p.2 ≤ V),
      ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2) =
      ∑ m ∈ n.divisors.filter (fun m => V < n / m),
        vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m) := by
    have hrhs : (∑ m ∈ n.divisors.filter (fun m => V < n / m),
        vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) =
        ∑ x ∈ (n.divisors.filter (fun m => V < n / m)).sigma (fun m => m.divisors.filter (fun d => d ≤ U)),
          ((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (n / x.1) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      unfold vaughanCoeffB
      rw [Finset.sum_mul]
    rw [hrhs]
    refine Finset.sum_bij (fun p _ => (⟨n / p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hrgt⟩ := mem_filter.mp hp
      obtain ⟨hd, hr⟩ := mem_sigma.mp hP
      obtain ⟨hdn, hdU⟩ := mem_filter.mp hd
      have hd_dvd : p.1 ∣ n := Nat.dvd_of_mem_divisors hdn
      have hr_dvd_nd : p.2 ∣ n / p.1 := Nat.dvd_of_mem_divisors hr
      have hr_dvd_n : p.2 ∣ n := hr_dvd_nd.trans (Nat.div_dvd_of_dvd hd_dvd)
      have hm_dvd : n / p.2 ∣ n := Nat.div_dvd_of_dvd hr_dvd_n
      have hr_pos : 0 < p.2 := Nat.pos_of_mem_divisors hr
      have hdiv_back : n / (n / p.2) = p.2 := Nat.div_div_self hr_dvd_n hn0
      have hd_dvd_m : p.1 ∣ n / p.2 := by
        obtain ⟨t, ht⟩ := hr_dvd_nd
        refine ⟨t, ?_⟩
        have h1 : n = p.2 * (p.1 * t) := by
          calc n = p.1 * (n / p.1) := (Nat.mul_div_cancel' hd_dvd).symm
            _ = p.1 * (p.2 * t) := by rw [ht]
            _ = p.2 * (p.1 * t) := by ring
        rw [h1, Nat.mul_div_cancel_left _ hr_pos]
      have hm0 : n / p.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hr_dvd_n) hr_pos).ne'
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm_dvd, hn0⟩,
        by rw [hdiv_back]; omega⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_m, hm0⟩, hdU⟩⟩
    · intro p hp q hq heq
      have h1 : p.1 = q.1 := congrArg Sigma.snd heq
      have hm : n / p.2 = n / q.2 := congrArg Sigma.fst heq
      have hp_dvd : p.2 ∣ n :=
        (Nat.dvd_of_mem_divisors (mem_sigma.mp (mem_filter.mp hp).1).2).trans
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1))
      have hq_dvd : q.2 ∣ n :=
        (Nat.dvd_of_mem_divisors (mem_sigma.mp (mem_filter.mp hq).1).2).trans
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hq).1).1).1))
      have h2 : p.2 = q.2 := by
        have e1 := Nat.div_div_self hp_dvd hn0
        have e2 := Nat.div_div_self hq_dvd hn0
        rw [← e1, hm, e2]
      cases p; cases q
      simp only at h1 h2
      subst h1; subst h2; rfl
    · intro x hx
      obtain ⟨hm, hd⟩ := mem_sigma.mp hx
      obtain ⟨hmn, hnmV⟩ := mem_filter.mp hm
      obtain ⟨hdm, hdU⟩ := mem_filter.mp hd
      have hm_dvd : x.1 ∣ n := Nat.dvd_of_mem_divisors hmn
      have hd_dvd_m : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hdm
      have hd_dvd_n : x.2 ∣ n := hd_dvd_m.trans hm_dvd
      have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hdm
      have hr_dvd_nd : n / x.1 ∣ n / x.2 := by
        obtain ⟨t, ht⟩ := hd_dvd_m
        refine ⟨t, ?_⟩
        have h1 : n = x.2 * (n / x.1 * t) := by
          calc n = x.1 * (n / x.1) := (Nat.mul_div_cancel' hm_dvd).symm
            _ = (x.2 * t) * (n / x.1) := by rw [ht]
            _ = x.2 * (n / x.1 * t) := by ring
        conv_lhs => rw [h1]
        rw [Nat.mul_div_cancel_left _ hd_pos]
      have hnd0 : n / x.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd_dvd_n) hd_pos).ne'
      refine ⟨⟨x.2, n / x.1⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd_dvd_n, hn0⟩, hdU⟩,
        Nat.mem_divisors.mpr ⟨hr_dvd_nd, hnd0⟩⟩, by change ¬ (n / x.1 ≤ V); omega⟩, ?_⟩
      ext
      · change n / (n / x.1) = x.1
        exact Nat.div_div_self hm_dvd hn0
      · rfl
    · intro p hp
      have hp_dvd : p.2 ∣ n :=
        (Nat.dvd_of_mem_divisors (mem_sigma.mp (mem_filter.mp hp).1).2).trans
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1))
      change ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2 =
        ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (n / (n / p.2))
      rw [Nat.div_div_self hp_dvd hn0]
  -- Split Part B into m <= U (only m = 1 survives!) and U < m
  have hpartB_split :
      (∑ m ∈ n.divisors.filter (fun m => V < n / m),
          vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) =
      (if V < n then ArithmeticFunction.vonMangoldt n else 0) +
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (n.divisors.filter (fun m => V < n / m)) (fun m => m ≤ U)]
    congr 1
    · by_cases hVn : V < n
      · rw [ite_eq_left hVn]
        have h1mem : 1 ∈ (n.divisors.filter (fun m => V < n / m)).filter (fun m => m ≤ U) := by
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩, by simpa using hVn⟩, hU⟩
        rw [← Finset.add_sum_erase _ _ h1mem, vaughanCoeffB_one U hU, one_mul, Nat.div_one]
        have hrest0 : ∑ m ∈ ((n.divisors.filter (fun m => V < n / m)).filter (fun m => m ≤ U)).erase 1,
            vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m) = 0 := by
          refine Finset.sum_eq_zero (fun m hm => ?_)
          obtain ⟨hm1, hmf⟩ := mem_erase.mp hm
          obtain ⟨hmd, hmU⟩ := mem_filter.mp hmf
          have hmpos : 0 < m := Nat.pos_of_mem_divisors (mem_filter.mp hmd).1
          rw [vaughanCoeffB_eq_zero_of_le U m (by omega) hmU, zero_mul]
        rw [hrest0, add_zero]
      · rw [ite_eq_right hVn]
        refine Finset.sum_eq_zero (fun m hm => ?_)
        obtain ⟨hmd, hmU⟩ := mem_filter.mp hm
        obtain ⟨hdn, hnmV⟩ := mem_filter.mp hmd
        have hle : n / m ≤ n := Nat.div_le_self n m
        omega
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hd, hnm⟩, hnot⟩; exact ⟨hd, by omega, hnm⟩
      · rintro ⟨hd, hgt, hnm⟩; exact ⟨⟨hd, hnm⟩, by omega⟩
  have hL_split : ArithmeticFunction.vonMangoldt n =
      (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) +
      (if V < n then ArithmeticFunction.vonMangoldt n else 0) := by
    by_cases h : n ≤ V
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h, ite_eq_left (by omega), zero_add]
  linarith

/-- Vaughan's identity for the quadratic von Mangoldt exponential sum `T_sum P α`. -/
theorem vaughan_identity_T_sum (P U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) (hUVP : U * V ≤ P) (α : ℝ) :
    T_sum P α =
      (∑ n ∈ Icc 1 V, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)) +
      (∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)) -
      (∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) *
          ∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)) -
      (∑ m ∈ Icc (U + 1) (P / V), (vaughanCoeffB U m : ℂ) *
          ∑ k ∈ Icc (V + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
            ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)) := by
  have hVP : V ≤ P := (Nat.le_mul_of_pos_left V (by omega)).trans hUVP
  have hUP : U ≤ P := (Nat.le_mul_of_pos_right U (by omega)).trans hUVP
  have hre_point : ∀ n ∈ Icc 1 P,
      (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) =
      (if n ≤ V then (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) else 0) +
      (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) *
            ePhase (α * (n : ℝ) ^ 2)) -
      (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V),
          (vaughanCoeffA U V m : ℂ) * ePhase (α * (n : ℝ) ^ 2)) -
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ) *
            ePhase (α * (n : ℝ) ^ 2)) := by
    intro n hn
    have hp := vaughan_pointwise U V n hU hV (mem_Icc.mp hn).1
    have hpC : (ArithmeticFunction.vonMangoldt n : ℂ) =
        ((if n ≤ V then ArithmeticFunction.vonMangoldt n else 0 : ℝ) : ℂ) +
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) -
        (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), (vaughanCoeffA U V m : ℂ)) -
        (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
            (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ)) := by
      have h1 := congrArg (fun r : ℝ => (r : ℂ)) hp
      simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_intCast] using h1
    conv_lhs => rw [hpC]
    rw [sub_mul, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    by_cases h : n ≤ V
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero, zero_mul]
  unfold T_sum
  rw [Finset.sum_congr rfl hre_point, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  -- Match each of the four sums
  have hS0 : (∑ n ∈ Icc 1 P,
      if n ≤ V then (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) else 0) =
      ∑ n ∈ Icc 1 V, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [mem_filter, mem_Icc]
    omega
  have hS1 : (∑ n ∈ Icc 1 P, ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) *
        ePhase (α * (n : ℝ) ^ 2)) =
      ∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2) := by
    have hrhs : (∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2)) =
        ∑ p ∈ (Icc 1 U).sigma (fun d => Icc 1 (P / d)),
          ((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * (Real.log (p.2 : ℝ) : ℂ) *
            ePhase (α * ((p.1 * p.2 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    have hlhs : (∑ n ∈ Icc 1 P, ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) *
          ePhase (α * (n : ℝ) ^ 2)) =
        ∑ x ∈ (Icc 1 P).sigma (fun n => n.divisors.filter (fun d => d ≤ U)),
          ((ArithmeticFunction.moebius x.2 : ℤ) : ℂ) * (Real.log ((x.1 / x.2 : ℕ) : ℝ) : ℂ) *
            ePhase (α * (x.1 : ℝ) ^ 2) := by
      symm
      exact Finset.sum_sigma _ _ _
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun x _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hn, hd⟩ := mem_sigma.mp hx
      obtain ⟨hdn, hdU⟩ := mem_filter.mp hd
      have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hdn
      have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hdn
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd_pos, hdU⟩,
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 hd_dvd) hd_pos,
          Nat.div_le_div_right (mem_Icc.mp hn).2⟩⟩
    · intro x hx y hy heq
      have h2 : x.2 = y.2 := congrArg Sigma.fst heq
      have hq : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.snd heq
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      have hyd : y.2 ∣ y.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hy).2).1
      have h1 : x.1 = y.1 := by
        rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hq, h2]
      cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
    · intro p hp
      obtain ⟨hd, hk⟩ := mem_sigma.mp hp
      have hd1 : 1 ≤ p.1 := (mem_Icc.mp hd).1
      have hdU : p.1 ≤ U := (mem_Icc.mp hd).2
      have hk1 : 1 ≤ p.2 := (mem_Icc.mp hk).1
      have hkPd : p.2 ≤ P / p.1 := (mem_Icc.mp hk).2
      have hmul_le : p.1 * p.2 ≤ P := by
        calc p.1 * p.2 ≤ p.1 * (P / p.1) := Nat.mul_le_mul_left p.1 hkPd
          _ ≤ P := Nat.mul_div_le P p.1
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hd1 hk1
      refine ⟨⟨p.1 * p.2, p.1⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, by dsimp only; omega⟩, hdU⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hd1))
    · intro x hx
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      change ((ArithmeticFunction.moebius x.2 : ℤ) : ℂ) * (Real.log ((x.1 / x.2 : ℕ) : ℝ) : ℂ) *
          ePhase (α * (x.1 : ℝ) ^ 2) =
        ((ArithmeticFunction.moebius x.2 : ℤ) : ℂ) * (Real.log ((x.1 / x.2 : ℕ) : ℝ) : ℂ) *
          ePhase (α * ((x.2 * (x.1 / x.2) : ℕ) : ℝ) ^ 2)
      rw [Nat.mul_div_cancel' hxd]
  have hS2 : (∑ n ∈ Icc 1 P, ∑ m ∈ n.divisors.filter (fun m => m ≤ U * V),
      (vaughanCoeffA U V m : ℂ) * ePhase (α * (n : ℝ) ^ 2)) =
      ∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) *
        ∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2) := by
    have hrhs : (∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) *
        ∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)) =
        ∑ p ∈ (Icc 1 (U * V)).sigma (fun m => Icc 1 (P / m)),
          (vaughanCoeffA U V p.1 : ℂ) * ePhase (α * ((p.1 * p.2 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun m _ => Finset.mul_sum _ _ _)
    have hlhs : (∑ n ∈ Icc 1 P, ∑ m ∈ n.divisors.filter (fun m => m ≤ U * V),
        (vaughanCoeffA U V m : ℂ) * ePhase (α * (n : ℝ) ^ 2)) =
        ∑ x ∈ (Icc 1 P).sigma (fun n => n.divisors.filter (fun m => m ≤ U * V)),
          (vaughanCoeffA U V x.2 : ℂ) * ePhase (α * (x.1 : ℝ) ^ 2) := by
      symm
      exact Finset.sum_sigma _ _ _
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun x _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hn, hm⟩ := mem_sigma.mp hx
      obtain ⟨hmn, hmUV⟩ := mem_filter.mp hm
      have hm_pos : 0 < x.2 := Nat.pos_of_mem_divisors hmn
      have hm_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hmn
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm_pos, hmUV⟩,
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 hm_dvd) hm_pos,
          Nat.div_le_div_right (mem_Icc.mp hn).2⟩⟩
    · intro x hx y hy heq
      have h2 : x.2 = y.2 := congrArg Sigma.fst heq
      have hq : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.snd heq
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      have hyd : y.2 ∣ y.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hy).2).1
      have h1 : x.1 = y.1 := by
        rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hq, h2]
      cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
    · intro p hp
      obtain ⟨hm, hk⟩ := mem_sigma.mp hp
      have hm1 : 1 ≤ p.1 := (mem_Icc.mp hm).1
      have hmUV : p.1 ≤ U * V := (mem_Icc.mp hm).2
      have hk1 : 1 ≤ p.2 := (mem_Icc.mp hk).1
      have hkPm : p.2 ≤ P / p.1 := (mem_Icc.mp hk).2
      have hmul_le : p.1 * p.2 ≤ P :=
        (Nat.mul_le_mul_left p.1 hkPm).trans (Nat.mul_div_le P p.1)
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hm1 hk1
      refine ⟨⟨p.1 * p.2, p.1⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, by dsimp only; omega⟩, hmUV⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hm1))
    · intro x hx
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      change (vaughanCoeffA U V x.2 : ℂ) * ePhase (α * (x.1 : ℝ) ^ 2) =
        (vaughanCoeffA U V x.2 : ℂ) * ePhase (α * ((x.2 * (x.1 / x.2) : ℕ) : ℝ) ^ 2)
      rw [Nat.mul_div_cancel' hxd]
  have hS3 : (∑ n ∈ Icc 1 P, ∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
      (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ) *
        ePhase (α * (n : ℝ) ^ 2)) =
      ∑ m ∈ Icc (U + 1) (P / V), (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Icc (V + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
          ePhase (α * ((m * k : ℕ) : ℝ) ^ 2) := by
    have hrhs : (∑ m ∈ Icc (U + 1) (P / V), (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Icc (V + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
          ePhase (α * ((m * k : ℕ) : ℝ) ^ 2)) =
        ∑ p ∈ (Icc (U + 1) (P / V)).sigma (fun m => Icc (V + 1) (P / m)),
          (vaughanCoeffB U p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) *
            ePhase (α * ((p.1 * p.2 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    have hlhs : (∑ n ∈ Icc 1 P, ∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
        (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ) *
          ePhase (α * (n : ℝ) ^ 2)) =
        ∑ x ∈ (Icc 1 P).sigma (fun n => n.divisors.filter (fun m => U < m ∧ V < n / m)),
          (vaughanCoeffB U x.2 : ℂ) * (ArithmeticFunction.vonMangoldt (x.1 / x.2) : ℂ) *
            ePhase (α * (x.1 : ℝ) ^ 2) := by
      symm
      exact Finset.sum_sigma _ _ _
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun x _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hn, hm⟩ := mem_sigma.mp hx
      obtain ⟨hmn, hmU, hnmV⟩ := mem_filter.mp hm
      have hm_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hmn
      have hm_le_PV : x.2 ≤ P / V := by
        refine (Nat.le_div_iff_mul_le hV).mpr ?_
        calc x.2 * V ≤ x.2 * (x.1 / x.2) := Nat.mul_le_mul_left x.2 (by omega)
          _ = x.1 := Nat.mul_div_cancel' hm_dvd
          _ ≤ P := (mem_Icc.mp hn).2
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, hm_le_PV⟩,
        mem_Icc.mpr ⟨by dsimp only; omega, Nat.div_le_div_right (mem_Icc.mp hn).2⟩⟩
    · intro x hx y hy heq
      have h2 : x.2 = y.2 := congrArg Sigma.fst heq
      have hq : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.snd heq
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      have hyd : y.2 ∣ y.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hy).2).1
      have h1 : x.1 = y.1 := by
        rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hq, h2]
      cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
    · intro p hp
      obtain ⟨hm, hk⟩ := mem_sigma.mp hp
      have hmU : U + 1 ≤ p.1 := (mem_Icc.mp hm).1
      have hkV : V + 1 ≤ p.2 := (mem_Icc.mp hk).1
      have hkPm : p.2 ≤ P / p.1 := (mem_Icc.mp hk).2
      have hmul_le : p.1 * p.2 ≤ P :=
        (Nat.mul_le_mul_left p.1 hkPm).trans (Nat.mul_div_le P p.1)
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
      refine ⟨⟨p.1 * p.2, p.1⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, by dsimp only; omega⟩,
          by dsimp only; omega, by dsimp only; rw [Nat.mul_div_cancel_left p.2 (by omega)]; omega⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 (by omega)))
    · intro x hx
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      change (vaughanCoeffB U x.2 : ℂ) * (ArithmeticFunction.vonMangoldt (x.1 / x.2) : ℂ) *
          ePhase (α * (x.1 : ℝ) ^ 2) =
        (vaughanCoeffB U x.2 : ℂ) * (ArithmeticFunction.vonMangoldt (x.1 / x.2) : ℂ) *
          ePhase (α * ((x.2 * (x.1 / x.2) : ℕ) : ℝ) ^ 2)
      rw [Nat.mul_div_cancel' hxd]
  rw [hS0, hS1, hS2, hS3]

end

end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
