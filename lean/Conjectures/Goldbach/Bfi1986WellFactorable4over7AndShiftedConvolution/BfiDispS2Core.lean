import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispS3

/-!
Layer 2C (Part 4A — `BfiDispS2Core`):
Elementary Weil-bound tools for 2-fold BFI `4/7 - ε` cross-term `S_2 - M_3`:
1. 3-line telescoping bound `sum_one_div_one_add_mul_sq_le` (`∑_{m ≥ 1} (1 + m A)^{-2} ≤ 1 / A`),
2. Smooth incomplete Kloosterman bound `smooth_incomplete_kloosterman_bound` via
   `poisson_kloosterman_shifted` + `norm_kloostermanSum_le_weil` (saving `τ(L)² √L` uniformly in `N`!),
3. Ramanujan sum bound `norm_kloostermanSum_zero_le_sum_divisors`,
4. Exact `(r₁, r₁', h, h')` double-sum bound `s2_j0_double_sum_bound` for the `j = 0` Ramanujan mode
   (giving `K₁ * (H² / D₁ + R₂ * H)` with zero `O(1)` loss from `h ≠ 0`!),
5. Safe modular-inverse phase `s2InvPhaseBfi` and exact `ZMod L` product identity.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

/-! ### 1. Exact 3-line telescoping sum `∑_{m ≥ 1} (1 + m A)^{-2} ≤ 1 / A` -/

/-- For every `A > 0`, `∑' m : ℕ, (if 0 < m then ((1 + (m : ℝ) * A) ^ 2)⁻¹ else 0) ≤ 1 / A`. -/
theorem sum_one_div_one_add_mul_sq_le {A : ℝ} (hA : 0 < A) :
    Summable (fun m : ℕ => if 0 < m then ((1 + (m : ℝ) * A) ^ 2)⁻¹ else 0) ∧
    (∑' m : ℕ, if 0 < m then ((1 + (m : ℝ) * A) ^ 2)⁻¹ else 0) ≤ 1 / A := by
  have hsumm : Summable (fun m : ℕ => if 0 < m then ((1 + (m : ℝ) * A) ^ 2)⁻¹ else 0) := by
    have hbase : Summable (fun m : ℕ => ((m : ℝ) ^ (2 : ℕ))⁻¹) := by
      have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have hrew : (fun m : ℕ => ((m : ℝ) ^ (2 : ℕ))⁻¹) = (fun m : ℕ => ((m : ℝ) ^ (2 : ℝ))⁻¹) := by
        funext m; rw [← Real.rpow_natCast]; norm_num
      exact hrew ▸ h
    refine (hbase.mul_left (A ^ 2)⁻¹).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun m => ?_
    by_cases hm : 0 < m
    · rw [ite_eq_left hm]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hden : ((m : ℝ) * A) ^ 2 ≤ (1 + (m : ℝ) * A) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc ((1 + (m : ℝ) * A) ^ 2)⁻¹ ≤ (((m : ℝ) * A) ^ 2)⁻¹ := inv_anti₀ (by positivity) hden
        _ = (A ^ 2)⁻¹ * ((m : ℝ) ^ 2)⁻¹ := by rw [mul_pow, mul_inv, mul_comm]
    · rw [ite_eq_right hm]; positivity
  refine ⟨hsumm, Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity) fun K => ?_⟩
  have htele : ∀ n : ℕ, ∑ m ∈ Finset.Icc 1 n,
      (1 / (1 + ((m - 1 : ℕ) : ℝ) * A) - 1 / (1 + (m : ℝ) * A)) =
      1 - 1 / (1 + (n : ℝ) * A) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have heq : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [heq, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]; ring
  rcases K with _ | K'
  · simp; positivity
  · have hfilt : ∑ m ∈ Finset.range (K' + 1), (if 0 < m then ((1 + (m : ℝ) * A) ^ 2)⁻¹ else 0) =
        ∑ m ∈ Finset.Icc 1 K', ((1 + (m : ℝ) * A) ^ 2)⁻¹ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
    have hpt : ∀ m ∈ Finset.Icc 1 K',
        ((1 + (m : ℝ) * A) ^ 2)⁻¹ ≤
          (1 / A) * (1 / (1 + ((m - 1 : ℕ) : ℝ) * A) - 1 / (1 + (m : ℝ) * A)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
      have hp1 : 0 < 1 + ((m - 1 : ℕ) : ℝ) * A := by positivity
      have hp2 : 0 < 1 + (m : ℝ) * A := by positivity
      have hle : 1 + ((m - 1 : ℕ) : ℝ) * A ≤ 1 + (m : ℝ) * A := by
        rw [hcast]; nlinarith only [hA]
      have hdiff : (1 / A) * (1 / (1 + ((m - 1 : ℕ) : ℝ) * A) - 1 / (1 + (m : ℝ) * A)) =
          ((1 + ((m - 1 : ℕ) : ℝ) * A) * (1 + (m : ℝ) * A))⁻¹ := by
        rw [div_sub_div _ _ hp1.ne' hp2.ne']
        have hnum : 1 * (1 + (m : ℝ) * A) - (1 + ((m - 1 : ℕ) : ℝ) * A) * 1 = A := by
          rw [hcast]; ring
        rw [hnum]; field_simp [hA.ne', hp1.ne', hp2.ne']
      rw [hdiff]
      exact inv_anti₀ (mul_pos hp1 hp2) (by nlinarith only [hle, hp2])
    calc ∑ m ∈ Finset.Icc 1 K', ((1 + (m : ℝ) * A) ^ 2)⁻¹
        ≤ ∑ m ∈ Finset.Icc 1 K', (1 / A) * (1 / (1 + ((m - 1 : ℕ) : ℝ) * A) - 1 / (1 + (m : ℝ) * A)) :=
          Finset.sum_le_sum hpt
      _ = (1 / A) * ∑ m ∈ Finset.Icc 1 K', (1 / (1 + ((m - 1 : ℕ) : ℝ) * A) - 1 / (1 + (m : ℝ) * A)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 / A) * (1 - 1 / (1 + (K' : ℝ) * A)) := by rw [htele K']
      _ ≤ (1 / A) * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) (by positivity)
      _ = 1 / A := mul_one _

/-- Signed integer version: for every `A > 0`,
`∑' m : ℤ, (if m ≠ 0 then ((1 + |(m : ℝ)| * A) ^ 2)⁻¹ else 0) ≤ 2 / A`. -/
theorem sum_int_one_div_one_add_mul_sq_le {A : ℝ} (hA : 0 < A) :
    Summable (fun m : ℤ => if m ≠ 0 then ((1 + |(m : ℝ)| * A) ^ 2)⁻¹ else 0) ∧
    (∑' m : ℤ, if m ≠ 0 then ((1 + |(m : ℝ)| * A) ^ 2)⁻¹ else 0) ≤ 2 / A := by
  obtain ⟨hsnat, hnat_le⟩ := sum_one_div_one_add_mul_sq_le hA
  have hsint : Summable (fun m : ℤ => if m ≠ 0 then ((1 + |(m : ℝ)| * A) ^ 2)⁻¹ else 0) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hpos : (fun n : ℕ => if (n : ℤ) ≠ 0 then ((1 + |((n : ℤ) : ℝ)| * A) ^ 2)⁻¹ else 0) =
        fun n : ℕ => if 0 < n then ((1 + (n : ℝ) * A) ^ 2)⁻¹ else 0 := by
      funext n
      simp only [Int.natCast_ne_zero_iff_pos, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have hneg : (fun n : ℕ => if (-(n : ℤ)) ≠ 0 then ((1 + |((-(n : ℤ)) : ℝ)| * A) ^ 2)⁻¹ else 0) =
        fun n : ℕ => if 0 < n then ((1 + (n : ℝ) * A) ^ 2)⁻¹ else 0 := by
      funext n
      simp only [neg_ne_zero, Int.natCast_ne_zero_iff_pos, Int.cast_natCast,
        abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact ⟨hpos ▸ hsnat, hneg ▸ hsnat⟩
  refine ⟨hsint, ?_⟩
  rw [tsum_int_eq_zero_add_tsum_pnat hsint]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  have hpnat : (∑' n : ℕ+, ((1 + (((n : ℕ) : ℝ)) * A) ^ 2)⁻¹) =
      ∑' n : ℕ, if 0 < n then ((1 + (n : ℝ) * A) ^ 2)⁻¹ else 0 := by
    have heq : (∑' n : ℕ+, ((1 + (((n : ℕ) : ℝ)) * A) ^ 2)⁻¹) =
        ∑' n : ℕ, if 0 < n + 1 then ((1 + (((n + 1 : ℕ) : ℝ)) * A) ^ 2)⁻¹ else 0 :=
      (Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ => ((1 + (((n : ℕ) : ℝ)) * A) ^ 2)⁻¹)).symm.trans
        (tsum_congr fun n => by simp)
    rw [heq, hsnat.tsum_eq_zero_add]; simp
  have hpos_ne : ∀ n : ℕ+, ((n : ℕ) : ℤ) ≠ 0 := fun n => by exact_mod_cast PNat.ne_zero n
  have hneg_ne : ∀ n : ℕ+, -((n : ℕ) : ℤ) ≠ 0 := fun n => neg_ne_zero.mpr (hpos_ne n)
  have hsum1 : (∑' n : ℕ+, if ((n : ℕ) : ℤ) ≠ 0 then ((1 + |(((n : ℕ) : ℤ) : ℝ)| * A) ^ 2)⁻¹ else 0) =
      ∑' n : ℕ+, ((1 + (((n : ℕ) : ℝ)) * A) ^ 2)⁻¹ :=
    tsum_congr fun n => by
      rw [ite_eq_left (hpos_ne n), Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have hsum2' : (∑' n : ℕ+, if -((n : ℕ) : ℤ) ≠ 0 then ((1 + |((-((n : ℕ) : ℤ)) : ℝ)| * A) ^ 2)⁻¹ else 0) =
      ∑' n : ℕ+, ((1 + (((n : ℕ) : ℝ)) * A) ^ 2)⁻¹ :=
    tsum_congr fun n => by
      rw [ite_eq_left (hneg_ne n)]; push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  change (∑' n : ℕ+, if ((n : ℕ) : ℤ) ≠ 0 then ((1 + |(((n : ℕ) : ℤ) : ℝ)| * A) ^ 2)⁻¹ else 0) +
      (∑' n : ℕ+, if -((n : ℕ) : ℤ) ≠ 0 then ((1 + |((-((n : ℕ) : ℤ)) : ℝ)| * A) ^ 2)⁻¹ else 0) ≤ 2 / A
  rw [hsum1, hsum2', hpnat]
  linarith only [hnat_le, show 2 / A = 1 / A + 1 / A by ring]

/-! ### 2. Safe modular-inverse phase and smooth incomplete Kloosterman Weil bound -/

/-- Complex conjugate of `crossCuspExp x` equals `crossCuspExp (-x)`. -/
theorem crossCuspExp_conj (x : ℝ) : starRingEnd ℂ (crossCuspExp x) = crossCuspExp (-x) := by
  unfold crossCuspExp
  rw [← Complex.exp_conj]
  congr 1; simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]

/-- Safe wrapper for the modular inverse phase `ZMod.stdAddChar (b * m⁻¹)` in `ZMod q`. -/
def s2InvPhaseBfi (q m : ℕ) (b : ℤ) : ℂ :=
  if h : m.Coprime q ∧ q ≠ 0 then
    letI : NeZero q := ⟨h.2⟩
    ZMod.stdAddChar ((b : ZMod q) * (↑(ZMod.unitOfCoprime m h.1)⁻¹ : ZMod q))
  else 0

theorem s2InvPhaseBfi_eq_of_coprime {q m : ℕ} [NeZero q] (b : ℤ) (hm : m.Coprime q) :
    s2InvPhaseBfi q m b = ZMod.stdAddChar ((b : ZMod q) * (↑(ZMod.unitOfCoprime m hm)⁻¹ : ZMod q)) := by
  unfold s2InvPhaseBfi; rw [dite_eq_left ⟨hm, NeZero.ne q⟩]

theorem s2InvPhaseBfi_eq_zero_of_not_coprime {q m : ℕ} (b : ℤ) (hm : ¬ m.Coprime q) :
    s2InvPhaseBfi q m b = 0 := by
  unfold s2InvPhaseBfi; rw [dite_eq_right (fun h => hm h.1)]

theorem norm_s2InvPhaseBfi_le_one (q m : ℕ) (b : ℤ) : ‖s2InvPhaseBfi q m b‖ ≤ 1 := by
  unfold s2InvPhaseBfi
  by_cases h : m.Coprime q ∧ q ≠ 0
  · rw [dite_eq_left h]
    have : NeZero q := ⟨h.2⟩
    have hx : ∀ x : ZMod q, ‖ZMod.stdAddChar x‖ = 1 := fun x => by
      have : x = ((x.val : ℤ) : ZMod q) := by simp
      rw [this, stdAddChar_intCast_eq_e, crossCuspExp_norm]
    exact (hx _).le
  · rw [dite_eq_right h, norm_zero]; exact zero_le_one

/-- Exact combination of two `s2InvPhaseBfi` factors modulo `d * r₁` and `d * r₁'` into a single
phase modulo `L = d * g * u₁ * u₂` (where `g = gcd r₁ r₁'`, `u₁ = r₁ / g`, `u₂ = r₁' / g`). -/
theorem s2InvPhaseBfi_mul_conj_eq_mod_L {d r₁ r₁' e k₁ : ℕ} {a h h' : ℤ}
    (hd : 1 ≤ d) (hr₁ : 1 ≤ r₁) (hr₁' : 1 ≤ r₁')
    (he₁ : e.Coprime (d * r₁)) (he₂ : e.Coprime (d * r₁')) :
    let g := Nat.gcd r₁ r₁'
    let u₁ := r₁ / g
    let u₂ := r₁' / g
    let L := d * g * u₁ * u₂
    have hL_nz : NeZero L := ⟨by
      have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left r₁' hr₁
      have hu₁ : 1 ≤ u₁ := Nat.div_pos (Nat.le_of_dvd hr₁ (Nat.gcd_dvd_left r₁ r₁')) hg
      have hu₂ : 1 ≤ u₂ := Nat.div_pos (Nat.le_of_dvd hr₁' (Nat.gcd_dvd_right r₁ r₁')) hg
      dsimp only [L]; positivity⟩
    have heL : e.Coprime L := by
      have h1 : e.Coprime u₂ := (he₂.coprime_dvd_right (dvd_mul_left r₁' d)).coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r₁ r₁'))
      have h2 : d * g * u₁ = d * r₁ := by rw [mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')]
      dsimp only [L]; rw [h2]; exact he₁.mul_right h1
    letI : NeZero L := hL_nz
    let u_e : ℕ := (↑(ZMod.unitOfCoprime e heL)⁻¹ : ZMod L).val
    let N : ℤ := a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))
    s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')) =
      s2InvPhaseBfi L k₁ N := by
  intro g u₁ u₂ L hL_nz heL u_e N
  have : NeZero L := hL_nz
  have : NeZero (d * r₁) := ⟨by positivity⟩
  have : NeZero (d * r₁') := ⟨by positivity⟩
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left r₁' hr₁
  have hu₁_mul : g * u₁ = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')
  have hu₂_mul : g * u₂ = r₁' := Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₁')
  have hL_eq1 : L = (d * r₁) * u₂ := by dsimp only [L]; rw [mul_assoc d g u₁, hu₁_mul]
  have hL_eq2 : L = (d * r₁') * u₁ := by
    dsimp only [L]; calc d * g * u₁ * u₂ = d * (g * u₂) * u₁ := by ring
      _ = (d * r₁') * u₁ := by rw [hu₂_mul]
  have hcop_iff : ((e * k₁).Coprime (d * r₁) ∧ (e * k₁).Coprime (d * r₁')) ↔ k₁.Coprime L := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    constructor
    · rintro ⟨⟨_, hk₁⟩, ⟨_, hk₂⟩⟩
      have hku₂ : k₁.Coprime u₂ := (hk₂.coprime_dvd_right (dvd_mul_left r₁' d)).coprime_dvd_right
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r₁ r₁'))
      rw [hL_eq1]; exact hk₁.mul_right hku₂
    · intro hkL
      refine ⟨⟨he₁, hkL.coprime_dvd_right (hL_eq1 ▸ dvd_mul_right (d * r₁) u₂)⟩,
        ⟨he₂, hkL.coprime_dvd_right (hL_eq2 ▸ dvd_mul_right (d * r₁') u₁)⟩⟩
  by_cases hkL : k₁.Coprime L
  · obtain ⟨hc₁, hc₂⟩ := hcop_iff.mpr hkL
    rw [s2InvPhaseBfi_eq_of_coprime _ hc₁, s2InvPhaseBfi_eq_of_coprime _ hc₂, s2InvPhaseBfi_eq_of_coprime _ hkL]
    let v₁ : ℕ := (↑(ZMod.unitOfCoprime (e * k₁) hc₁)⁻¹ : ZMod (d * r₁)).val
    let v₂ : ℕ := (↑(ZMod.unitOfCoprime (e * k₁) hc₂)⁻¹ : ZMod (d * r₁')).val
    let vL : ℕ := (↑(ZMod.unitOfCoprime k₁ hkL)⁻¹ : ZMod L).val
    have hv1 : ((e * k₁ : ℕ) : ZMod (d * r₁)) * (v₁ : ZMod (d * r₁)) = 1 := by
      dsimp only [v₁]; rw [ZMod.natCast_zmod_val]
      change (ZMod.unitOfCoprime (e * k₁) hc₁ : ZMod (d * r₁)) *
        (↑(ZMod.unitOfCoprime (e * k₁) hc₁)⁻¹ : ZMod (d * r₁)) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hv2 : ((e * k₁ : ℕ) : ZMod (d * r₁')) * (v₂ : ZMod (d * r₁')) = 1 := by
      dsimp only [v₂]; rw [ZMod.natCast_zmod_val]
      change (ZMod.unitOfCoprime (e * k₁) hc₂ : ZMod (d * r₁')) *
        (↑(ZMod.unitOfCoprime (e * k₁) hc₂)⁻¹ : ZMod (d * r₁')) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hvL : (k₁ : ZMod L) * (vL : ZMod L) = 1 := by
      dsimp only [vL]; rw [ZMod.natCast_zmod_val]
      change (ZMod.unitOfCoprime k₁ hkL : ZMod L) * (↑(ZMod.unitOfCoprime k₁ hkL)⁻¹ : ZMod L) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hueL : (e : ZMod L) * (u_e : ZMod L) = 1 := by
      dsimp only [u_e]; rw [ZMod.natCast_zmod_val]
      change (ZMod.unitOfCoprime e heL : ZMod L) * (↑(ZMod.unitOfCoprime e heL)⁻¹ : ZMod L) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 : ZMod.stdAddChar (((a * h : ℤ) : ZMod (d * r₁)) * (↑(ZMod.unitOfCoprime (e * k₁) hc₁)⁻¹ : ZMod (d * r₁))) =
        crossCuspExp (((a * h * (v₁ : ℤ) : ℤ) : ℝ) / ((d * r₁ : ℕ) : ℝ)) := by
      rw [← stdAddChar_intCast_eq_e (d * r₁) (a * h * (v₁ : ℤ))]
      congr 1; push_cast; dsimp only [v₁]; rw [ZMod.natCast_zmod_val]
    have h2 : starRingEnd ℂ (ZMod.stdAddChar (((a * h' : ℤ) : ZMod (d * r₁')) * (↑(ZMod.unitOfCoprime (e * k₁) hc₂)⁻¹ : ZMod (d * r₁')))) =
        crossCuspExp (((-(a * h' * (v₂ : ℤ)) : ℤ) : ℝ) / ((d * r₁' : ℕ) : ℝ)) := by
      have h2a : ZMod.stdAddChar (((a * h' : ℤ) : ZMod (d * r₁')) * (↑(ZMod.unitOfCoprime (e * k₁) hc₂)⁻¹ : ZMod (d * r₁'))) =
          crossCuspExp (((a * h' * (v₂ : ℤ) : ℤ) : ℝ) / ((d * r₁' : ℕ) : ℝ)) := by
        rw [← stdAddChar_intCast_eq_e (d * r₁') (a * h' * (v₂ : ℤ))]
        congr 1; push_cast; dsimp only [v₂]; rw [ZMod.natCast_zmod_val]
      rw [h2a, crossCuspExp_conj]; congr 1; push_cast; ring
    have h3 : ZMod.stdAddChar ((N : ZMod L) * (↑(ZMod.unitOfCoprime k₁ hkL)⁻¹ : ZMod L)) =
        crossCuspExp (((N * (vL : ℤ) : ℤ) : ℝ) / (L : ℝ)) := by
      rw [← stdAddChar_intCast_eq_e L (N * (vL : ℤ))]
      congr 1; push_cast; dsimp only [vL]; rw [ZMod.natCast_zmod_val]
    rw [h1, h2, h3, ← crossCuspExp_add_eq]
    -- Show `(L : ℤ) ∣ (a * h * v₁ * u₂ - a * h' * v₂ * u₁ - N * vL)` via `v₁ ≡ u_e * vL (mod d r₁)` and `v₂ ≡ u_e * vL (mod d r₁')`!
    have hdiff1 : ((d * r₁ : ℕ) : ℤ) ∣ (v₁ : ℤ) - (u_e : ℤ) * (vL : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hu : IsUnit ((e * k₁ : ℕ) : ZMod (d * r₁)) := (ZMod.isUnit_iff_coprime _ _).mpr hc₁
      apply hu.mul_right_eq_zero.mp
      have hL_mod1 : ((e * k₁ * (u_e * vL) : ℕ) : ZMod (d * r₁)) = 1 := by
        have hZ : ((L : ℕ) : ℤ) ∣ ((e * k₁ * (u_e * vL) : ℕ) : ℤ) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          calc (e : ZMod L) * (k₁ : ZMod L) * ((u_e : ZMod L) * (vL : ZMod L)) - 1
              = ((e : ZMod L) * (u_e : ZMod L)) * ((k₁ : ZMod L) * (vL : ZMod L)) - 1 := by ring
            _ = 1 * 1 - 1 := by rw [hueL, hvL]
            _ = 0 := by ring
        have hdvd1 : ((d * r₁ : ℕ) : ℤ) ∣ ((e * k₁ * (u_e * vL) : ℕ) : ℤ) - 1 :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (hL_eq1 ▸ dvd_mul_right (d * r₁) u₂)) hZ
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (d * r₁)).mpr hdvd1
        simpa [sub_eq_zero] using h0
      push_cast
      calc ((e : ZMod (d * r₁)) * (k₁ : ZMod (d * r₁))) * ((v₁ : ZMod (d * r₁)) - (u_e : ZMod (d * r₁)) * (vL : ZMod (d * r₁)))
          = ((e * k₁ : ℕ) : ZMod (d * r₁)) * (v₁ : ZMod (d * r₁)) -
            ((e * k₁ * (u_e * vL) : ℕ) : ZMod (d * r₁)) := by push_cast; ring
        _ = 1 - 1 := by rw [hv1, hL_mod1]
        _ = 0 := sub_self 1
    have hdiff2 : ((d * r₁' : ℕ) : ℤ) ∣ (v₂ : ℤ) - (u_e : ℤ) * (vL : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hu : IsUnit ((e * k₁ : ℕ) : ZMod (d * r₁')) := (ZMod.isUnit_iff_coprime _ _).mpr hc₂
      apply hu.mul_right_eq_zero.mp
      have hL_mod2 : ((e * k₁ * (u_e * vL) : ℕ) : ZMod (d * r₁')) = 1 := by
        have hZ : ((L : ℕ) : ℤ) ∣ ((e * k₁ * (u_e * vL) : ℕ) : ℤ) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          calc (e : ZMod L) * (k₁ : ZMod L) * ((u_e : ZMod L) * (vL : ZMod L)) - 1
              = ((e : ZMod L) * (u_e : ZMod L)) * ((k₁ : ZMod L) * (vL : ZMod L)) - 1 := by ring
            _ = 1 * 1 - 1 := by rw [hueL, hvL]
            _ = 0 := by ring
        have hdvd2 : ((d * r₁' : ℕ) : ℤ) ∣ ((e * k₁ * (u_e * vL) : ℕ) : ℤ) - 1 :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (hL_eq2 ▸ dvd_mul_right (d * r₁') u₁)) hZ
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (d * r₁')).mpr hdvd2
        simpa [sub_eq_zero] using h0
      push_cast
      calc ((e : ZMod (d * r₁')) * (k₁ : ZMod (d * r₁'))) * ((v₂ : ZMod (d * r₁')) - (u_e : ZMod (d * r₁')) * (vL : ZMod (d * r₁')))
          = ((e * k₁ : ℕ) : ZMod (d * r₁')) * (v₂ : ZMod (d * r₁')) -
            ((e * k₁ * (u_e * vL) : ℕ) : ZMod (d * r₁')) := by push_cast; ring
        _ = 1 - 1 := by rw [hv2, hL_mod2]
        _ = 0 := sub_self 1
    obtain ⟨q₁, hq₁⟩ := hdiff1
    obtain ⟨q₂, hq₂⟩ := hdiff2
    let K_int : ℤ := a * h * q₁ - a * h' * q₂
    have hreal : (((a * h * (v₁ : ℤ) : ℤ) : ℝ) / ((d * r₁ : ℕ) : ℝ) +
        ((-(a * h' * (v₂ : ℤ)) : ℤ) : ℝ) / ((d * r₁' : ℕ) : ℝ)) =
        (((N * (vL : ℤ) : ℤ) : ℝ) / (L : ℝ)) + (K_int : ℝ) := by
      have hL1R : (L : ℝ) = ((d * r₁ : ℕ) : ℝ) * (u₂ : ℝ) := by exact_mod_cast hL_eq1
      have hL2R : (L : ℝ) = ((d * r₁' : ℕ) : ℝ) * (u₁ : ℝ) := by exact_mod_cast hL_eq2
      have hq1R : (v₁ : ℝ) = (u_e : ℝ) * (vL : ℝ) + ((d * r₁ : ℕ) : ℝ) * (q₁ : ℝ) := by
        have : (v₁ : ℤ) = (u_e : ℤ) * (vL : ℤ) + ((d * r₁ : ℕ) : ℤ) * q₁ := by linarith only [hq₁]
        exact_mod_cast this
      have hq2R : (v₂ : ℝ) = (u_e : ℝ) * (vL : ℝ) + ((d * r₁' : ℕ) : ℝ) * (q₂ : ℝ) := by
        have : (v₂ : ℤ) = (u_e : ℤ) * (vL : ℤ) + ((d * r₁' : ℕ) : ℤ) * q₂ := by linarith only [hq₂]
        exact_mod_cast this
      have hLpos : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
      have hdr1_pos : ((d * r₁ : ℕ) : ℝ) ≠ 0 := by positivity
      have hdr2_pos : ((d * r₁' : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [N, K_int]
      have ht1 : (((a * h * (v₁ : ℤ) : ℤ) : ℝ) / ((d * r₁ : ℕ) : ℝ)) =
          ((a : ℝ) * (h : ℝ) * (u_e : ℝ) * (vL : ℝ) * (u₂ : ℝ)) / (L : ℝ) + (a : ℝ) * (h : ℝ) * (q₁ : ℝ) := by
        rw [hL1R]; push_cast; rw [hq1R]; push_cast
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have hr10 : (r₁ : ℝ) ≠ 0 := by positivity
        have hu20 : (u₂ : ℝ) ≠ 0 := by exact_mod_cast (show u₂ ≠ 0 by
          have : 0 < g := Nat.gcd_pos_of_pos_left r₁' hr₁
          have : 1 ≤ u₂ := Nat.div_pos (Nat.le_of_dvd hr₁' (Nat.gcd_dvd_right r₁ r₁')) this; omega)
        field_simp [hd0, hr10, hu20]
      have ht2 : (((-(a * h' * (v₂ : ℤ)) : ℤ) : ℝ) / ((d * r₁' : ℕ) : ℝ)) =
          -((a : ℝ) * (h' : ℝ) * (u_e : ℝ) * (vL : ℝ) * (u₁ : ℝ)) / (L : ℝ) - (a : ℝ) * (h' : ℝ) * (q₂ : ℝ) := by
        rw [hL2R]; push_cast; rw [hq2R]; push_cast
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have hr20 : (r₁' : ℝ) ≠ 0 := by positivity
        have hu10 : (u₁ : ℝ) ≠ 0 := by exact_mod_cast (show u₁ ≠ 0 by
          have : 0 < g := Nat.gcd_pos_of_pos_left r₁' hr₁
          have : 1 ≤ u₁ := Nat.div_pos (Nat.le_of_dvd hr₁ (Nat.gcd_dvd_left r₁ r₁')) this; omega)
        field_simp [hd0, hr20, hu10]; ring
      rw [ht1, ht2]; push_cast; ring
    rw [hreal, crossCuspExp_add_int]
  · rw [s2InvPhaseBfi_eq_zero_of_not_coprime _ hkL]
    have hnot : ¬ ((e * k₁).Coprime (d * r₁) ∧ (e * k₁).Coprime (d * r₁')) := fun h => hkL (hcop_iff.mp h)
    by_cases h1 : (e * k₁).Coprime (d * r₁)
    · have h2 : ¬ (e * k₁).Coprime (d * r₁') := fun h => hnot ⟨h1, h⟩
      rw [s2InvPhaseBfi_eq_zero_of_not_coprime _ h2, RingHom.map_zero, mul_zero]
    · rw [s2InvPhaseBfi_eq_zero_of_not_coprime _ h1, zero_mul]

set_option maxHeartbeats 800000 in
/-- Smooth incomplete Kloosterman Weil bound via `poisson_kloosterman_shifted` +
`norm_kloostermanSum_le_weil` + 3-line telescoping (`sum_int_one_div_one_add_mul_sq_le`),
completely UNIFORM in `N : ℤ`! -/
theorem smooth_incomplete_kloosterman_bound {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₂ : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C₂ / (1 + |ξ|) ^ 2)
    {K₁ L : ℕ} [NeZero L] (hK₁ : 1 ≤ K₁) (hL : 1 ≤ L) (N : ℤ) :
    ‖∑ k ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k : ℝ) / (K₁ : ℝ)) * s2InvPhaseBfi L k N‖ ≤
      ((K₁ : ℝ) / (L : ℝ)) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ‖kloostermanSum L 0 (N : ZMod L)‖ +
      2 * C₂ * (L.divisors.card : ℝ) ^ 2 * Real.sqrt (L : ℝ) := by
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hR : ⌈3 * (K₁ : ℝ)⌉₊ ≤ 3 * K₁ := by
    have hcast : 3 * (K₁ : ℝ) = ((3 * K₁ : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Nat.ceil_natCast]
  -- Rewrite LHS in the exact form of `poisson_kloosterman_shifted` with `u₀ = 1`!
  have hLHS_eq : (∑ k ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k : ℝ) / (K₁ : ℝ)) * s2InvPhaseBfi L k N) =
      ∑ x : (ZMod L)ˣ, ZMod.stdAddChar ((N : ZMod L) * (↑x⁻¹ : ZMod L)) *
        (∑ k ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k : ℕ => (k : ZMod L) = (1 : ZMod L) * (x : ZMod L)),
          dispPhiS ((k : ℝ) / (K₁ : ℝ))) := by
    have hfilt_cop : (∑ k ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k : ℝ) / (K₁ : ℝ)) * s2InvPhaseBfi L k N) =
        ∑ k ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k => k.Coprime L),
          dispPhiS ((k : ℝ) / (K₁ : ℝ)) * s2InvPhaseBfi L k N := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.Coprime L
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk, s2InvPhaseBfi_eq_zero_of_not_coprime _ hk, mul_zero]
    rw [hfilt_cop]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod L)ˣ))
      (g := fun k => if h : k.Coprime L then ZMod.unitOfCoprime k h else 1) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    have hset : ((Finset.Icc 1 (3 * K₁)).filter (fun k => k.Coprime L)).filter
          (fun k => (if h : k.Coprime L then ZMod.unitOfCoprime k h else 1) = x) =
        (Finset.Icc 1 (3 * K₁)).filter (fun k : ℕ => (k : ZMod L) = (1 : ZMod L) * (x : ZMod L)) := by
      ext k; simp only [Finset.mem_filter, one_mul]
      constructor
      · rintro ⟨⟨hkI, hkcop⟩, hux⟩
        rw [dite_eq_left hkcop] at hux
        exact ⟨hkI, by rw [← hux]; rfl⟩
      · rintro ⟨hkI, hkz⟩
        have hunit : IsUnit (k : ZMod L) := hkz ▸ x.isUnit
        have hkcop : k.Coprime L := (ZMod.isUnit_iff_coprime k L).mp hunit
        refine ⟨⟨hkI, hkcop⟩, ?_⟩
        rw [dite_eq_left hkcop]; ext; exact hkz
    rw [hset]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkz : (k : ZMod L) = (x : ZMod L) := by simpa using (Finset.mem_filter.mp hk).2
    have hkcop : k.Coprime L := (ZMod.isUnit_iff_coprime k L).mp (hkz ▸ x.isUnit)
    have hux : ZMod.unitOfCoprime k hkcop = x := Units.ext hkz
    rw [s2InvPhaseBfi_eq_of_coprime _ hkcop, hux, mul_comm]
  have hpk := poisson_kloosterman_shifted dispPhiS (fun x hx => dispPhiS_eq_zero_of_not_mem hx) hK₁_pos hL hR 1 (N : ZMod L)
  simp only [Nat.cast_one] at hpk
  rw [hLHS_eq, hpk]
  simp only [one_mul]
  -- Split `m = 0` vs `m ≠ 0` in the `tsum`.
  have hsumm_all : Summable (fun m : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ)) *
      kloostermanSum L (m : ZMod L) (N : ZMod L)) := by
    have h1 := (summable_schwartz_fourier_scaled dispPhiS (div_pos hL_pos hK₁_pos)).norm.mul_left (((L : ℝ) / (K₁ : ℝ)) * (L : ℝ))
    refine Summable.of_norm_bounded h1 fun m => ?_
    have hkl : ‖kloostermanSum L (m : ZMod L) (N : ZMod L)‖ ≤ (L : ℝ) := by
      unfold kloostermanSum
      calc _ ≤ ∑ _x : (ZMod L)ˣ, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
              have hz : ∀ z : ZMod L, ‖ZMod.stdAddChar z‖ = 1 := fun z => by
                have : z = ((z.val : ℤ) : ZMod L) := by simp
                rw [this, stdAddChar_intCast_eq_e, crossCuspExp_norm]
              exact (hz _).le)
        _ = (Fintype.card (ZMod L)ˣ : ℝ) := by simp
        _ ≤ (L : ℝ) := by rw [ZMod.card_units_eq_totient]; exact_mod_cast Nat.totient_le L
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (div_pos hL_pos hK₁_pos)),
      div_div_eq_mul_div]
    calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ))‖ * ‖kloostermanSum L (m : ZMod L) (N : ZMod L)‖
        ≤ ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ))‖ * (L : ℝ) :=
          mul_le_mul_of_nonneg_left hkl (norm_nonneg _)
      _ = ((L : ℝ) / (K₁ : ℝ)) * (L : ℝ) * (((L : ℝ) / (K₁ : ℝ))⁻¹ * ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ))‖) := by
          field_simp [hK₁_pos.ne', hL_pos.ne']
  have hsplit : (∑' m : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ)) *
      kloostermanSum L (m : ZMod L) (N : ZMod L)) =
      𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum L 0 (N : ZMod L) +
      ∑' m : ℤ, if m ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ)) *
        kloostermanSum L (m : ZMod L) (N : ZMod L) else 0 := by
    have hs0 : Summable (fun m : ℤ => if m = 0 then 𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum L 0 (N : ZMod L) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm]
    have hsnz : Summable (fun m : ℤ => if m ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ)) *
        kloostermanSum L (m : ZMod L) (N : ZMod L) else 0) :=
      Summable.of_norm_bounded hsumm_all.norm fun m => by
        by_cases hm : m ≠ 0
        · rw [ite_eq_left hm]
        · rw [ite_eq_right hm, norm_zero]; exact norm_nonneg _
    calc _ = ∑' m : ℤ, ((if m = 0 then 𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum L 0 (N : ZMod L) else 0) +
          (if m ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ)) *
            kloostermanSum L (m : ZMod L) (N : ZMod L) else 0)) := tsum_congr fun m => by
          by_cases hm : m = 0
          · subst hm; simp
          · simp [hm]
      _ = _ := by rw [hs0.tsum_add hsnz, tsum_ite_eq]
  rw [hsplit, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hK₁_pos hL_pos), mul_assoc]
  · -- Bound the `m ≠ 0` sum via `norm_kloostermanSum_le_weil` + `sum_int_one_div_one_add_mul_sq_le`!
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hK₁_pos hL_pos)]
    have hsnz_norm : Summable (fun m : ℤ => ‖if m ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ)) *
        kloostermanSum L (m : ZMod L) (N : ZMod L) else 0‖) :=
      hsumm_all.norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
        by_cases hm : m ≠ 0
        · rw [ite_eq_left hm]
        · rw [ite_eq_right hm, norm_zero]; exact norm_nonneg _
    -- Majorize each `m ≠ 0` term by `C₂ * τ(L) * √L * ∑_{δ | L} (if δ | m then √δ / (1 + |m| K₁ / L)² else 0)`!
    let major : ℕ → ℤ → ℝ := fun δ m =>
      if m ≠ 0 ∧ ((δ : ℤ) ∣ m) then
        Real.sqrt (δ : ℝ) * ((1 + |(m : ℝ)| * ((K₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹
      else 0
    have hmajor_summ : ∀ δ ∈ L.divisors, Summable (major δ) ∧
        (∑' m : ℤ, major δ m) ≤ 2 * (L : ℝ) / (K₁ : ℝ) := by
      intro δ hδ
      have hδ1 : 1 ≤ δ := Nat.pos_of_mem_divisors hδ
      have hδ_pos : (0 : ℝ) < (δ : ℝ) := by positivity
      have hA_pos : 0 < (δ : ℝ) * ((K₁ : ℝ) / (L : ℝ)) := by positivity
      obtain ⟨hs_int, hle_int⟩ := sum_int_one_div_one_add_mul_sq_le hA_pos
      let f_emb : ℤ → ℤ := fun t => (δ : ℤ) * t
      have hf_inj : Function.Injective f_emb := fun t₁ t₂ h => mul_left_cancel₀ (by positivity : (δ : ℤ) ≠ 0) h
      have hcomp : ∀ t : ℤ, major δ (f_emb t) =
          Real.sqrt (δ : ℝ) * (if t ≠ 0 then ((1 + |(t : ℝ)| * ((δ : ℝ) * ((K₁ : ℝ) / (L : ℝ)))) ^ 2)⁻¹ else 0) := by
        intro t
        dsimp only [major, f_emb]
        by_cases ht : t = 0
        · subst ht; simp
        · have hne : (δ : ℤ) * t ≠ 0 := mul_ne_zero (by positivity) ht
          rw [ite_eq_left ⟨hne, dvd_mul_right (δ : ℤ) t⟩, ite_eq_left ht]
          congr 2; push_cast; rw [abs_mul, abs_of_pos hδ_pos]; ring
      have hzero_outside : ∀ m ∉ Set.range f_emb, major δ m = 0 := by
        intro m hm
        dsimp only [major]
        refine ite_eq_right fun ⟨_, hdvd⟩ => hm ?_
        obtain ⟨t, rfl⟩ := hdvd; exact ⟨t, rfl⟩
      have hs_comp : Summable (fun t : ℤ => major δ (f_emb t)) := by
        simp_rw [hcomp]; exact hs_int.mul_left _
      have hs_δ : Summable (major δ) := by
        rw [← Function.Injective.summable_iff hf_inj hzero_outside]
        exact hs_comp
      refine ⟨hs_δ, ?_⟩
      have htsum_eq : ∑' m : ℤ, major δ m = ∑' t : ℤ, major δ (f_emb t) :=
        (hf_inj.tsum_eq (fun m hm => by by_contra hnot; exact hm (hzero_outside m hnot))).symm
      rw [htsum_eq]
      simp_rw [hcomp]
      rw [tsum_mul_left]
      have h1δ : (1 : ℝ) ≤ Real.sqrt (δ : ℝ) := by
        rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg δ)]; exact_mod_cast hδ1
      calc Real.sqrt (δ : ℝ) * ∑' t : ℤ, (if t ≠ 0 then ((1 + |(t : ℝ)| * ((δ : ℝ) * ((K₁ : ℝ) / (L : ℝ)))) ^ 2)⁻¹ else 0)
          ≤ Real.sqrt (δ : ℝ) * (2 / ((δ : ℝ) * ((K₁ : ℝ) / (L : ℝ)))) :=
            mul_le_mul_of_nonneg_left hle_int (Real.sqrt_nonneg _)
        _ = (2 * (L : ℝ) / (K₁ : ℝ)) / Real.sqrt (δ : ℝ) := by
            have hsq : Real.sqrt (δ : ℝ) * Real.sqrt (δ : ℝ) = (δ : ℝ) := Real.mul_self_sqrt hδ_pos.le
            have hsr : Real.sqrt (δ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
            field_simp [hδ_pos.ne', hK₁_pos.ne', hL_pos.ne', hsr]
            nlinarith only [hsq]
        _ ≤ 2 * (L : ℝ) / (K₁ : ℝ) := div_le_self (by positivity) h1δ
    have hpt_major : ∀ m : ℤ,
        ‖if m ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ)) *
            kloostermanSum L (m : ZMod L) (N : ZMod L) else 0‖ ≤
        (C₂ * (L.divisors.card : ℝ) * Real.sqrt (L : ℝ)) * ∑ δ ∈ L.divisors, major δ m := by
      intro m
      by_cases hm : m = 0
      · subst hm; simp [major]
      · rw [ite_eq_left hm, norm_mul]
        have hF : ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ))‖ ≤
            C₂ * ((1 + |(m : ℝ)| * ((K₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹ := by
          have habs : |(m : ℝ) * (K₁ : ℝ) / (L : ℝ)| = |(m : ℝ)| * ((K₁ : ℝ) / (L : ℝ)) := by
            rw [abs_div, abs_mul, abs_of_pos hK₁_pos, abs_of_pos hL_pos, mul_div_assoc]
          calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ))‖
              ≤ C₂ / (1 + |(m : ℝ) * (K₁ : ℝ) / (L : ℝ)|) ^ 2 := hC₂ _
            _ = C₂ * ((1 + |(m : ℝ)| * ((K₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹ := by
                rw [habs, div_eq_mul_inv C₂]
        have hW := norm_kloostermanSum_le_weil L (m : ZMod L) N
        have hgcd_dvd : L.gcd ((m : ZMod L).val.gcd N.natAbs) ∣ L.gcd m.natAbs := by
          refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
          have h1 : L.gcd ((m : ZMod L).val.gcd N.natAbs) ∣ (m : ZMod L).val :=
            (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
          have h2 : L.gcd ((m : ZMod L).val.gcd N.natAbs) ∣ L := Nat.gcd_dvd_left _ _
          have hmodZ : ((m : ZMod L).val : ℤ) ≡ m [ZMOD L] := by
            rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmodZ
          have hdZ : ((L.gcd ((m : ZMod L).val.gcd N.natAbs) : ℕ) : ℤ) ∣ m := by
            have h1Z : ((L.gcd ((m : ZMod L).val.gcd N.natAbs) : ℕ) : ℤ) ∣ ((m : ZMod L).val : ℤ) :=
              Int.natCast_dvd_natCast.mpr h1
            have h2Z : ((L.gcd ((m : ZMod L).val.gcd N.natAbs) : ℕ) : ℤ) ∣ (L : ℤ) :=
              Int.natCast_dvd_natCast.mpr h2
            have hm_eq : m = ((m : ZMod L).val : ℤ) + (L : ℤ) * q := by linarith only [hq]
            have hsum_dvd := dvd_add h1Z (dvd_mul_of_dvd_left h2Z q)
            rwa [← hm_eq] at hsum_dvd
          exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdZ)
        set δ₀ := L.gcd m.natAbs
        have hδ₀_mem : δ₀ ∈ L.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left L m.natAbs, by omega⟩
        have hδ₀_dvd : (δ₀ : ℤ) ∣ m := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right L m.natAbs))
        have hsqrt_le : Real.sqrt (L.gcd ((m : ZMod L).val.gcd N.natAbs) : ℝ) ≤ Real.sqrt (δ₀ : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left m.natAbs (by omega)) hgcd_dvd)
        have hsum_ge : Real.sqrt (δ₀ : ℝ) * ((1 + |(m : ℝ)| * ((K₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹ ≤
            ∑ δ ∈ L.divisors, major δ m := by
          have hsingle : major δ₀ m = Real.sqrt (δ₀ : ℝ) * ((1 + |(m : ℝ)| * ((K₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹ := by
            dsimp only [major]; rw [ite_eq_left ⟨hm, hδ₀_dvd⟩]
          rw [← hsingle]
          exact Finset.single_le_sum (f := fun δ => major δ m)
            (fun δ _ => by dsimp only [major]; split_ifs <;> positivity) hδ₀_mem
        calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ))‖ * ‖kloostermanSum L (m : ZMod L) (N : ZMod L)‖
            ≤ (C₂ * ((1 + |(m : ℝ)| * ((K₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹) *
                ((L.divisors.card : ℝ) * Real.sqrt (δ₀ : ℝ) * Real.sqrt (L : ℝ)) :=
              mul_le_mul hF (hW.trans (by gcongr)) (norm_nonneg _) (by positivity)
          _ = (C₂ * (L.divisors.card : ℝ) * Real.sqrt (L : ℝ)) *
                (Real.sqrt (δ₀ : ℝ) * ((1 + |(m : ℝ)| * ((K₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹) := by ring
          _ ≤ (C₂ * (L.divisors.card : ℝ) * Real.sqrt (L : ℝ)) * ∑ δ ∈ L.divisors, major δ m :=
              mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hsum_major_all : Summable (fun m : ℤ => (C₂ * (L.divisors.card : ℝ) * Real.sqrt (L : ℝ)) *
        ∑ δ ∈ L.divisors, major δ m) :=
      (summable_sum fun δ hδ => (hmajor_summ δ hδ).1).mul_left _
    have htsum_bd : ‖∑' m : ℤ, if m ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ)) *
          kloostermanSum L (m : ZMod L) (N : ZMod L) else 0‖ ≤
        (C₂ * (L.divisors.card : ℝ) * Real.sqrt (L : ℝ)) * ((L.divisors.card : ℝ) * (2 * (L : ℝ) / (K₁ : ℝ))) := by
      calc _ ≤ ∑' m : ℤ, ‖if m ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((m : ℝ) * (K₁ : ℝ) / (L : ℝ)) *
                kloostermanSum L (m : ZMod L) (N : ZMod L) else 0‖ := norm_tsum_le_tsum_norm hsnz_norm
        _ ≤ ∑' m : ℤ, (C₂ * (L.divisors.card : ℝ) * Real.sqrt (L : ℝ)) * ∑ δ ∈ L.divisors, major δ m :=
            Summable.tsum_le_tsum hpt_major hsnz_norm hsum_major_all
        _ = (C₂ * (L.divisors.card : ℝ) * Real.sqrt (L : ℝ)) * ∑ δ ∈ L.divisors, ∑' m : ℤ, major δ m := by
            rw [tsum_mul_left, Summable.tsum_finsetSum (fun δ hδ => (hmajor_summ δ hδ).1)]
        _ ≤ (C₂ * (L.divisors.card : ℝ) * Real.sqrt (L : ℝ)) * ∑ _δ ∈ L.divisors, (2 * (L : ℝ) / (K₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ hδ => (hmajor_summ δ hδ).2) (by positivity)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ((K₁ : ℝ) / (L : ℝ)) * _
        ≤ ((K₁ : ℝ) / (L : ℝ)) * ((C₂ * (L.divisors.card : ℝ) * Real.sqrt (L : ℝ)) *
            ((L.divisors.card : ℝ) * (2 * (L : ℝ) / (K₁ : ℝ)))) :=
          mul_le_mul_of_nonneg_left htsum_bd (by positivity)
      _ = 2 * C₂ * (L.divisors.card : ℝ) ^ 2 * Real.sqrt (L : ℝ) := by
          field_simp [hK₁_pos.ne', hL_pos.ne']

/-! ### 3. Ramanujan `j = 0` bound and exact `(r₁, r₁', h, h')` double-sum bound -/

/-- Elementary Ramanujan sum bound: `‖kloostermanSum L 0 N‖ ≤ ∑_{t | L, t | N} t`. -/
theorem norm_kloostermanSum_zero_le_sum_divisors (L : ℕ) [NeZero L] (N : ℤ) :
    ‖kloostermanSum L 0 (N : ZMod L)‖ ≤
      ∑ t ∈ L.divisors, if ((t : ℤ) ∣ N) then (t : ℝ) else 0 := by
  have hsymm : kloostermanSum L 0 (N : ZMod L) = kloostermanSum L (N : ZMod L) 0 := by
    simp only [kloostermanSum, zero_mul, zero_add, add_zero]
    exact Equiv.sum_comp (Equiv.inv (ZMod L)ˣ) (fun u : (ZMod L)ˣ => ZMod.stdAddChar ((N : ZMod L) * (u : ZMod L)))
  rw [hsymm, Goldbach.Dyadic2k.HighModulus.WideZero.kloostermanSum_zero_eq_moebius L N]
  simp_rw [Nat.cast_ite, Nat.cast_zero]
  have htri : ‖∑ d ∈ L.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if ((L / d : ℕ) : ℤ) ∣ N then ((L / d : ℕ) : ℂ) else 0)‖ ≤
      ∑ d ∈ L.divisors, if ((L / d : ℕ) : ℤ) ∣ N then ((L / d : ℕ) : ℝ) else 0 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [norm_mul]
    have hμ : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
    split_ifs <;> simp
  refine htri.trans_eq ?_
  refine Finset.sum_bij (fun d _ => L / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hLne : L ≠ 0 := NeZero.ne L
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hLne⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (Nat.mem_divisors.mp hd₁).1
    have h2 := (Nat.mem_divisors.mp hd₂).1
    have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hq1 : 0 < L / d₁ := Nat.div_pos (Nat.le_of_dvd hLpos h1) (Nat.pos_of_mem_divisors hd₁)
    have hm1 : d₁ * (L / d₁) = L := Nat.mul_div_cancel' h1
    have hm2 : d₂ * (L / d₂) = L := Nat.mul_div_cancel' h2
    exact Nat.eq_of_mul_eq_mul_right hq1 (by
      calc d₁ * (L / d₁) = L := hm1
        _ = d₂ * (L / d₂) := hm2.symm
        _ = d₂ * (L / d₁) := by rw [heq])
  · intro t ht
    have hLne : L ≠ 0 := NeZero.ne L
    have ht1 : 0 < t := Nat.pos_of_mem_divisors ht
    have htd : t ∣ L := (Nat.mem_divisors.mp ht).1
    refine ⟨L / t, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd htd, hLne⟩, ?_⟩
    exact Nat.div_div_self htd hLne
  · intro d _; rfl

/-- Count of nonzero `h ∈ Icc (-H) H` divisible by `t₁ ≥ 1`: at most `2 * H / t₁` (NO `+1`!). -/
theorem card_Icc_nonzero_dvd_le {H t₁ : ℕ} (ht₁ : 1 ≤ t₁) :
    (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0 ∧ ((t₁ : ℤ) ∣ h))).card : ℝ) ≤
      2 * (H : ℝ) / (t₁ : ℝ) := by
  set S := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0 ∧ ((t₁ : ℤ) ∣ h))
  have hsub : S ⊆ (Finset.Icc 1 (H / t₁)).image (fun m : ℕ => ((t₁ * m : ℕ) : ℤ)) ∪
      (Finset.Icc 1 (H / t₁)).image (fun m : ℕ => -((t₁ * m : ℕ) : ℤ)) := by
    intro h hh
    obtain ⟨hI, hne, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hh
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    have hk_ne : k ≠ 0 := fun h0 => hne (by simp [h0])
    have hk_abs_pos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
    have hk_abs_le : k.natAbs ≤ H / t₁ := by
      have hmul : t₁ * k.natAbs ≤ H := by
        have habs : ((t₁ : ℤ) * k).natAbs ≤ H := by omega
        rw [Int.natAbs_mul, Int.natAbs_natCast] at habs; exact habs
      exact (Nat.le_div_iff_mul_le (by omega : 0 < t₁)).mpr (by rw [mul_comm]; exact hmul)
    by_cases hk_pos : 0 < k
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Icc.mpr ⟨hk_abs_pos, hk_abs_le⟩, ?_⟩)
      push_cast; rw [abs_of_pos hk_pos]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Icc.mpr ⟨hk_abs_pos, hk_abs_le⟩, ?_⟩)
      push_cast; rw [abs_of_nonpos (by omega : k ≤ 0)]; ring
  have hc : S.card ≤ 2 * (H / t₁) := by
    calc S.card ≤ ((Finset.Icc 1 (H / t₁)).image (fun m : ℕ => ((t₁ * m : ℕ) : ℤ)) ∪
          (Finset.Icc 1 (H / t₁)).image (fun m : ℕ => -((t₁ * m : ℕ) : ℤ))).card := Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 (H / t₁)).image _).card + ((Finset.Icc 1 (H / t₁)).image _).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 (H / t₁)).card + (Finset.Icc 1 (H / t₁)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (H / t₁) := by rw [Nat.card_Icc, Nat.add_sub_cancel]; omega
  calc (S.card : ℝ) ≤ 2 * ((H / t₁ : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ 2 * ((H : ℝ) / (t₁ : ℝ)) := mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
    _ = 2 * (H : ℝ) / (t₁ : ℝ) := by ring

/-- Count of `y ∈ Icc (-M) M` satisfying `y ≡ c [ZMOD t₀]` (`t₀ ≥ 1`): at most `2 * M / t₀ + 1`. -/
theorem card_Icc_int_modEq_le {M t₀ : ℕ} (ht₀ : 1 ≤ t₀) (c : ℤ) :
    (((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun y : ℤ => y ≡ c [ZMOD t₀])).card : ℝ) ≤
      2 * (M : ℝ) / (t₀ : ℝ) + 1 := by
  set S := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun y : ℤ => y ≡ c [ZMOD t₀])
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := S.exists_min_image id hne
    have hsub : S ⊆ (Finset.range (2 * M / t₀ + 1)).image (fun j : ℕ => y₀ + (j : ℤ) * (t₀ : ℤ)) := by
      intro y hy
      have hle0 : y₀ ≤ y := hmin y hy
      have hmod : y ≡ y₀ [ZMOD t₀] := (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hy₀).2.symm
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
      have hk0 : 0 ≤ k := by nlinarith only [hk, hle0, ht₀]
      let j : ℕ := k.toNat
      have hj_eq : (j : ℤ) = k := Int.toNat_of_nonneg hk0
      have hy_eq : y = y₀ + (j : ℤ) * (t₀ : ℤ) := by rw [hj_eq]; linarith only [hk]
      have hy0_lo : -(M : ℤ) ≤ y₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₀).1).1
      have hy_hi : y ≤ (M : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
      have hj_le : j ≤ 2 * M / t₀ := by
        have hmul : j * t₀ ≤ 2 * M := by
          have : (j : ℤ) * (t₀ : ℤ) ≤ (2 * M : ℕ) := by push_cast; linarith only [hy_eq, hy0_lo, hy_hi]
          exact_mod_cast this
        exact (Nat.le_div_iff_mul_le (by omega : 0 < t₀)).mpr hmul
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), hy_eq.symm⟩
    have hc : S.card ≤ 2 * M / t₀ + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    calc (S.card : ℝ) ≤ ((2 * M / t₀ : ℕ) : ℝ) + 1 := by exact_mod_cast hc
      _ ≤ ((2 * M : ℕ) : ℝ) / (t₀ : ℝ) + 1 := by linarith only [Nat.cast_div_le (α := ℝ) (m := 2 * M) (n := t₀)]
      _ = 2 * (M : ℝ) / (t₀ : ℝ) + 1 := by push_cast; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

/-- Exact `(h, h')` congruence count for fixed coprime `(u₁, u₂)` and `t ∣ d * g * u₁ * u₂`:
`∑_{h, h' ∈ [-H, H] \ {0}} (if t ∣ a * u_e * (h u₂ - h' u₁) then t / L else 0) ≤ a.natAbs * (4 H² / L + 2 H / u₁)`! -/
theorem s2_j0_per_t_bound {d g u₁ u₂ H t : ℕ} {a : ℤ} {u_e : ℕ}
    (ha : a ≠ 0) (hd : 1 ≤ d) (hg : 1 ≤ g) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂)
    (hu_cop : u₁.Coprime u₂) (ht_dvd : t ∣ d * g * u₁ * u₂) (hu_e_cop : u_e.Coprime (d * g * u₁ * u₂)) :
    let L := d * g * u₁ * u₂
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    (∑ h ∈ Hset, ∑ h' ∈ Hset,
      if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then ((t : ℝ) / (L : ℝ)) else 0) ≤
      (a.natAbs : ℝ) * (4 * (H : ℝ) ^ 2 / (L : ℝ) + 2 * (H : ℝ) / (u₁ : ℝ)) := by
  intro L Hset
  have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hg) hu₁) hu₂
  have ht1 : 1 ≤ t := Nat.pos_of_dvd_of_pos ht_dvd hL_pos
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  let g_a := Nat.gcd t a.natAbs
  let t' := t / g_a
  have hga_pos : 1 ≤ g_a := Nat.gcd_pos_of_pos_left _ ht1
  have ht'_mul : g_a * t' = t := Nat.mul_div_cancel' (Nat.gcd_dvd_left t a.natAbs)
  have ht'_pos : 1 ≤ t' := Nat.div_pos (Nat.le_of_dvd ht1 (Nat.gcd_dvd_left t a.natAbs)) hga_pos
  have ht'_dvd_L : t' ∣ L := (ht'_mul ▸ dvd_mul_left t' g_a).trans ht_dvd
  have ht_le_at' : (t : ℝ) ≤ (a.natAbs : ℝ) * (t' : ℝ) := by
    have : t ≤ a.natAbs * t' := by
      rw [← ht'_mul]; exact Nat.mul_le_mul_right t' (Nat.le_of_dvd ha_pos (Nat.gcd_dvd_right t a.natAbs))
    exact_mod_cast this
  have ht'_imp : ∀ x : ℤ, ((t : ℤ) ∣ a * (u_e : ℤ) * x) → ((t' : ℤ) ∣ x) := by
    intro x hx
    have hcop_ue : t.Coprime u_e := (hu_e_cop.coprime_dvd_right ht_dvd).symm
    have h1 : (t : ℤ) ∣ a * x := by
      have hcomm : a * (u_e : ℤ) * x = (u_e : ℤ) * (a * x) := by ring
      rw [hcomm] at hx; exact hcop_ue.isCoprime.dvd_of_dvd_mul_left hx
    have h2 : (t' : ℤ) ∣ ((a.natAbs / g_a : ℕ) : ℤ) * x := by
      have hdiv : ((g_a : ℤ) * (t' : ℤ)) ∣ ((g_a : ℤ) * (((a.natAbs / g_a : ℕ) : ℤ) * x)) := by
        have hga_a : g_a * (a.natAbs / g_a) = a.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right t a.natAbs)
        have h3 : (t : ℤ) ∣ (a.natAbs : ℤ) * x := by
          rcases Int.natAbs_eq a with h | h
          · rw [h] at h1; exact h1
          · rw [h, neg_mul] at h1; exact dvd_neg.mp h1
        rw [← ht'_mul, Nat.cast_mul] at h3
        have hga_eq : (g_a : ℤ) * (((a.natAbs / g_a : ℕ) : ℤ) * x) = (a.natAbs : ℤ) * x := by
          rw [← mul_assoc, ← Nat.cast_mul, hga_a]
        rw [hga_eq]; exact h3
      exact (mul_dvd_mul_iff_left (by positivity : (g_a : ℤ) ≠ 0)).mp hdiv
    have hcop_at' : t'.Coprime (a.natAbs / g_a) := Nat.coprime_div_gcd_div_gcd hga_pos
    exact hcop_at'.isCoprime.dvd_of_dvd_mul_left h2
  let t₁ := Nat.gcd t' u₁
  let t₂ := Nat.gcd t' u₂
  have ht₁_pos : 1 ≤ t₁ := Nat.gcd_pos_of_pos_left u₁ ht'_pos
  have ht₂_pos : 1 ≤ t₂ := Nat.gcd_pos_of_pos_left u₂ ht'_pos
  have ht₁₂_cop : t₁.Coprime t₂ := (hu_cop.coprime_dvd_left (Nat.gcd_dvd_right t' u₁)).coprime_dvd_right (Nat.gcd_dvd_right t' u₂)
  have ht₁₂_dvd : t₁ * t₂ ∣ t' := ht₁₂_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left t' u₁) (Nat.gcd_dvd_left t' u₂)
  let t₀ := t' / (t₁ * t₂)
  have ht₀_mul : t₁ * t₂ * t₀ = t' := Nat.mul_div_cancel' ht₁₂_dvd
  have ht₀_pos : 1 ≤ t₀ := Nat.div_pos (Nat.le_of_dvd ht'_pos ht₁₂_dvd) (Nat.mul_pos ht₁_pos ht₂_pos)
  let u₁' := u₁ / t₁
  let u₂' := u₂ / t₂
  have hu₁'_mul : t₁ * u₁' = u₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right t' u₁)
  have hu₂'_mul : t₂ * u₂' = u₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right t' u₂)
  have hu₁'_cop_t₀ : u₁'.Coprime t₀ := by
    have h1 : (t' / t₁).Coprime u₁' := Nat.coprime_div_gcd_div_gcd ht₁_pos
    have h2 : t₀ ∣ t' / t₁ := ⟨t₂, by
      have : t₁ * (t₂ * t₀) = t₁ * (t' / t₁) := by rw [← mul_assoc, ht₀_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left t' u₁)]
      exact (Nat.eq_of_mul_eq_mul_left ht₁_pos this).symm.trans (mul_comm t₂ t₀)⟩
    exact (h1.coprime_dvd_left h2).symm
  -- Crucial divisibility `(t' / t₁) ∣ (d * g * u₂)` ⇒ `(t' / (t₁ * L)) ≤ 1 / u₁`!
  have ht'_t₁_le : (t' : ℝ) / ((t₁ : ℝ) * (L : ℝ)) ≤ 1 / (u₁ : ℝ) := by
    have hdvd_rem : (t' / t₁) ∣ d * g * u₂ := by
      have h1 : t₁ * (t' / t₁) ∣ (d * g * u₂) * (t₁ * u₁') := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left t' u₁), hu₁'_mul]
        exact ht'_dvd_L.trans (by dsimp only [L]; exact dvd_of_eq (by ring))
      have h2 : (t' / t₁) ∣ (d * g * u₂) * u₁' := by
        rw [show (d * g * u₂) * (t₁ * u₁') = t₁ * ((d * g * u₂) * u₁') by ring] at h1
        exact (Nat.mul_dvd_mul_iff_left ht₁_pos).mp h1
      have hcop : (t' / t₁).Coprime u₁' := Nat.coprime_div_gcd_div_gcd ht₁_pos
      exact hcop.dvd_of_dvd_mul_right h2
    have hle : t' / t₁ ≤ d * g * u₂ := Nat.le_of_dvd (by positivity) hdvd_rem
    have hmul : t' ≤ t₁ * (d * g * u₂) := by
      calc t' = t₁ * (t' / t₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left t' u₁)).symm
        _ ≤ t₁ * (d * g * u₂) := Nat.mul_le_mul_left t₁ hle
    have hmulR : (t' : ℝ) * (u₁ : ℝ) ≤ (t₁ : ℝ) * (L : ℝ) := by
      have : t' * u₁ ≤ t₁ * L := by
        calc t' * u₁ ≤ (t₁ * (d * g * u₂)) * u₁ := Nat.mul_le_mul_right u₁ hmul
          _ = t₁ * L := by dsimp only [L]; ring
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hmulR
  -- Count solutions `(h, h') ∈ Hset × Hset` with `t' ∣ (h u₂ - h' u₁)`.
  have hcount : ((Hset ×ˢ Hset).filter (fun p => ((t' : ℤ) ∣ p.1 * (u₂ : ℤ) - p.2 * (u₁ : ℤ)))).card ≤
      ((Hset.filter (fun h => ((t₁ : ℤ) ∣ h))).card : ℝ) * (2 * (H : ℝ) / ((t₂ : ℝ) * (t₀ : ℝ)) + 1) := by
    have hfiber : ∀ h ∈ Hset.filter (fun h => ((t₁ : ℤ) ∣ h)),
        ((Hset.filter (fun h' => ((t' : ℤ) ∣ h * (u₂ : ℤ) - h' * (u₁ : ℤ)))).card : ℝ) ≤
          2 * (H : ℝ) / ((t₂ : ℝ) * (t₀ : ℝ)) + 1 := by
      intro h hh
      obtain ⟨_, ⟨x, rfl⟩⟩ := Finset.mem_filter.mp hh
      have : NeZero t₀ := ⟨by omega⟩
      let u1inv : ℤ := ((↑(ZMod.unitOfCoprime u₁' hu₁'_cop_t₀)⁻¹ : ZMod t₀).val : ℤ)
      let c_h : ℤ := x * (u₂' : ℤ) * u1inv
      have hsub_y : (Hset.filter (fun h' => ((t' : ℤ) ∣ ((t₁ : ℤ) * x) * (u₂ : ℤ) - h' * (u₁ : ℤ)))) ⊆
          ((Finset.Icc (-((H / t₂ : ℕ) : ℤ)) ((H / t₂ : ℕ) : ℤ)).filter (fun y : ℤ => y ≡ c_h [ZMOD t₀])).image
            (fun y => (t₂ : ℤ) * y) := by
        intro h' hh'
        obtain ⟨hh'H, hdvd'⟩ := Finset.mem_filter.mp hh'
        obtain ⟨hh'I, hh'ne⟩ := Finset.mem_filter.mp hh'H
        have ht₂_h' : (t₂ : ℤ) ∣ h' := by
          have h1 : (t₂ : ℤ) ∣ ((t₁ : ℤ) * x) * (u₂ : ℤ) - h' * (u₁ : ℤ) :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left t' u₂)) hdvd'
          have h2 : (t₂ : ℤ) ∣ ((t₁ : ℤ) * x) * (u₂ : ℤ) :=
            dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right t' u₂)) _
          have h3 : (t₂ : ℤ) ∣ h' * (u₁ : ℤ) := by
            have heq : h' * (u₁ : ℤ) = ((t₁ : ℤ) * x) * (u₂ : ℤ) - (((t₁ : ℤ) * x) * (u₂ : ℤ) - h' * (u₁ : ℤ)) := by ring
            rw [heq]; exact dvd_sub h2 h1
          have hcop : t₂.Coprime u₁ := (hu_cop.coprime_dvd_right (Nat.gcd_dvd_right t' u₂)).symm
          exact hcop.isCoprime.dvd_of_dvd_mul_right h3
        obtain ⟨y, rfl⟩ := ht₂_h'
        have hy_icc : y ∈ Finset.Icc (-((H / t₂ : ℕ) : ℤ)) ((H / t₂ : ℕ) : ℤ) := by
          obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh'I
          have habs : ((t₂ : ℤ) * y).natAbs ≤ H := by omega
          rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
          have hy_le : y.natAbs ≤ H / t₂ := (Nat.le_div_iff_mul_le (by omega : 0 < t₂)).mpr (by rw [mul_comm]; exact habs)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hy_mod : y ≡ c_h [ZMOD t₀] := by
          have hmul_eq : ((t₁ : ℤ) * x) * (u₂ : ℤ) - ((t₂ : ℤ) * y) * (u₁ : ℤ) =
              ((t₁ * t₂ : ℕ) : ℤ) * (x * (u₂' : ℤ) - y * (u₁' : ℤ)) := by
            rw [← hu₁'_mul, ← hu₂'_mul]; push_cast; ring
          rw [hmul_eq, ← ht₀_mul] at hdvd'
          push_cast at hdvd'
          have ht₀_dvd : (t₀ : ℤ) ∣ x * (u₂' : ℤ) - y * (u₁' : ℤ) :=
            (mul_dvd_mul_iff_left (by positivity : (t₁ : ℤ) * (t₂ : ℤ) ≠ 0)).mp hdvd'
          rw [← ZMod.intCast_eq_intCast_iff]
          have h0 : ((x * (u₂' : ℤ) - y * (u₁' : ℤ) : ℤ) : ZMod t₀) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ t₀).mpr ht₀_dvd
          have hyu : (y : ZMod t₀) * (u₁' : ZMod t₀) = (x : ZMod t₀) * (u₂' : ZMod t₀) := by
            push_cast at h0; exact (sub_eq_zero.mp h0).symm
          have hu1_inv : (u₁' : ZMod t₀) * (u1inv : ZMod t₀) = 1 := by
            dsimp only [u1inv]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
            change (ZMod.unitOfCoprime u₁' hu₁'_cop_t₀ : ZMod t₀) *
              (↑(ZMod.unitOfCoprime u₁' hu₁'_cop_t₀)⁻¹ : ZMod t₀) = 1
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          calc (y : ZMod t₀) = (y : ZMod t₀) * ((u₁' : ZMod t₀) * (u1inv : ZMod t₀)) := by rw [hu1_inv, mul_one]
            _ = ((y : ZMod t₀) * (u₁' : ZMod t₀)) * (u1inv : ZMod t₀) := by ring
            _ = ((x : ZMod t₀) * (u₂' : ZMod t₀)) * (u1inv : ZMod t₀) := by rw [hyu]
            _ = (c_h : ZMod t₀) := by dsimp only [c_h]; push_cast; ring
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy_icc, hy_mod⟩, rfl⟩
      have hc1 : (Hset.filter (fun h' => ((t' : ℤ) ∣ ((t₁ : ℤ) * x) * (u₂ : ℤ) - h' * (u₁ : ℤ)))).card ≤
          ((Finset.Icc (-((H / t₂ : ℕ) : ℤ)) ((H / t₂ : ℕ) : ℤ)).filter (fun y : ℤ => y ≡ c_h [ZMOD t₀])).card :=
        (Finset.card_le_card hsub_y).trans Finset.card_image_le
      calc ((Hset.filter (fun h' => ((t' : ℤ) ∣ ((t₁ : ℤ) * x) * (u₂ : ℤ) - h' * (u₁ : ℤ)))).card : ℝ)
          ≤ (((Finset.Icc (-((H / t₂ : ℕ) : ℤ)) ((H / t₂ : ℕ) : ℤ)).filter (fun y : ℤ => y ≡ c_h [ZMOD t₀])).card : ℝ) := by
            exact_mod_cast hc1
        _ ≤ 2 * ((H / t₂ : ℕ) : ℝ) / (t₀ : ℝ) + 1 := card_Icc_int_modEq_le ht₀_pos c_h
        _ ≤ 2 * ((H : ℝ) / (t₂ : ℝ)) / (t₀ : ℝ) + 1 := by gcongr; exact Nat.cast_div_le
        _ = 2 * (H : ℝ) / ((t₂ : ℝ) * (t₀ : ℝ)) + 1 := by ring
    have hsplit_p : ((Hset ×ˢ Hset).filter (fun p => ((t' : ℤ) ∣ p.1 * (u₂ : ℤ) - p.2 * (u₁ : ℤ)))).card ≤
        ∑ h ∈ Hset.filter (fun h => ((t₁ : ℤ) ∣ h)),
          (Hset.filter (fun h' => ((t' : ℤ) ∣ h * (u₂ : ℤ) - h' * (u₁ : ℤ)))).card := by
      have hsub : (Hset ×ˢ Hset).filter (fun p => ((t' : ℤ) ∣ p.1 * (u₂ : ℤ) - p.2 * (u₁ : ℤ))) ⊆
          (Hset.filter (fun h => ((t₁ : ℤ) ∣ h))).biUnion
            (fun h => (Hset.filter (fun h' => ((t' : ℤ) ∣ h * (u₂ : ℤ) - h' * (u₁ : ℤ)))).image (fun h' => (h, h'))) := by
        intro p hp
        obtain ⟨hpP, hdvd'⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
        have ht₁_p1 : (t₁ : ℤ) ∣ p.1 := by
          have ha1 : (t₁ : ℤ) ∣ p.1 * (u₂ : ℤ) - p.2 * (u₁ : ℤ) :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left t' u₁)) hdvd'
          have ha2 : (t₁ : ℤ) ∣ p.2 * (u₁ : ℤ) :=
            dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right t' u₁)) _
          have ha3 : (t₁ : ℤ) ∣ p.1 * (u₂ : ℤ) := by
            have heq : p.1 * (u₂ : ℤ) = (p.1 * (u₂ : ℤ) - p.2 * (u₁ : ℤ)) + p.2 * (u₁ : ℤ) := by ring
            rw [heq]; exact dvd_add ha1 ha2
          have hcop : t₁.Coprime u₂ := hu_cop.coprime_dvd_left (Nat.gcd_dvd_right t' u₁)
          exact hcop.isCoprime.dvd_of_dvd_mul_right ha3
        exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr ⟨h1, ht₁_p1⟩,
          Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨h2, hdvd'⟩, rfl⟩⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
    calc (((Hset ×ˢ Hset).filter (fun p => ((t' : ℤ) ∣ p.1 * (u₂ : ℤ) - p.2 * (u₁ : ℤ)))).card : ℝ)
        ≤ ∑ h ∈ Hset.filter (fun h => ((t₁ : ℤ) ∣ h)),
            ((Hset.filter (fun h' => ((t' : ℤ) ∣ h * (u₂ : ℤ) - h' * (u₁ : ℤ)))).card : ℝ) := by
          exact_mod_cast hsplit_p
      _ ≤ ∑ _h ∈ Hset.filter (fun h => ((t₁ : ℤ) ∣ h)), (2 * (H : ℝ) / ((t₂ : ℝ) * (t₀ : ℝ)) + 1) :=
          Finset.sum_le_sum hfiber
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_h : ((Hset.filter (fun h => ((t₁ : ℤ) ∣ h))).card : ℝ) ≤ 2 * (H : ℝ) / (t₁ : ℝ) := by
    have heq : Hset.filter (fun h => ((t₁ : ℤ) ∣ h)) =
        (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0 ∧ ((t₁ : ℤ) ∣ h)) := by
      dsimp only [Hset]; rw [Finset.filter_filter]
    rw [heq]; exact card_Icc_nonzero_dvd_le ht₁_pos
  have hLposR : (0 : ℝ) < (L : ℝ) := by positivity
  have ht₁posR : (0 : ℝ) < (t₁ : ℝ) := by positivity
  have ht₂posR : (0 : ℝ) < (t₂ : ℝ) := by positivity
  have ht₀posR : (0 : ℝ) < (t₀ : ℝ) := by positivity
  have ht'_eqR : (t' : ℝ) = (t₁ : ℝ) * (t₂ : ℝ) * (t₀ : ℝ) := by exact_mod_cast ht₀_mul.symm
  calc (∑ h ∈ Hset, ∑ h' ∈ Hset,
        if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then ((t : ℝ) / (L : ℝ)) else 0)
      ≤ ∑ h ∈ Hset, ∑ h' ∈ Hset,
          if ((t' : ℤ) ∣ h * (u₂ : ℤ) - h' * (u₁ : ℤ)) then ((t : ℝ) / (L : ℝ)) else 0 := by
        refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun h' _ => ?_
        by_cases h1 : ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ)))
        · rw [ite_eq_left h1, ite_eq_left (ht'_imp _ h1)]
        · rw [ite_eq_right h1]; split_ifs <;> positivity
    _ = (((Hset ×ˢ Hset).filter (fun p => ((t' : ℤ) ∣ p.1 * (u₂ : ℤ) - p.2 * (u₁ : ℤ)))).card : ℝ) *
          ((t : ℝ) / (L : ℝ)) := by
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * (H : ℝ) / (t₁ : ℝ)) * (2 * (H : ℝ) / ((t₂ : ℝ) * (t₀ : ℝ)) + 1)) *
          ((a.natAbs : ℝ) * (t' : ℝ) / (L : ℝ)) := by
        refine mul_le_mul (hcount.trans (mul_le_mul_of_nonneg_right hcard_h (by positivity)))
          (div_le_div_of_nonneg_right ht_le_at' hLposR.le) (by positivity) (by positivity)
    _ = (a.natAbs : ℝ) * (4 * (H : ℝ) ^ 2 / (L : ℝ) + 2 * (H : ℝ) * ((t' : ℝ) / ((t₁ : ℝ) * (L : ℝ)))) := by
        rw [ht'_eqR]; field_simp [hLposR.ne', ht₁posR.ne', ht₂posR.ne', ht₀posR.ne']; ring
    _ ≤ (a.natAbs : ℝ) * (4 * (H : ℝ) ^ 2 / (L : ℝ) + 2 * (H : ℝ) * (1 / (u₁ : ℝ))) := by gcongr
    _ = (a.natAbs : ℝ) * (4 * (H : ℝ) ^ 2 / (L : ℝ) + 2 * (H : ℝ) / (u₁ : ℝ)) := by ring

end
end Bfi47
