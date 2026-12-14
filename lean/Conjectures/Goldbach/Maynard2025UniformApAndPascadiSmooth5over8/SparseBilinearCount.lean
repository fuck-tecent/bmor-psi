import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SparseBilinearCore

/-!
Layer 4 (Part 2a): Combinatorial & hyperbola-counting bounds for Pascadi (2024)
sparse-Fourier bilinear-difference exceptional Maass large sieve (`Contract 2`).

Exports:
- `radWeightQ`: `τ`-independent radial weight `(max 1 (N₀ |r| / (32 scale c Q_lev)))⁻²`
- `sum_gapWeight_sq_le`: `∑_{|k| ≤ 4 T₀²} gapWeight B T₀ k ^ 2 ≤ 49 * max 1 (T₀² / B)`
- `sum_dyadic_weight_le`: `∑_j 2^j (max 1 (2^j / R_*))⁻² ≤ 4 * R_*`
- `card_units_congruence_le`: unit fiber `#{w ∈ (ZMod (c u v))ˣ : ...} ≤ scale`
- `card_int_divisors_le`, `card_int_mul_eq_le`, `card_tuples_uv_le`
- `sum_radWeightQ_hyperbola_le`: full 5-subcase hyperbola sum over `(r, r')` with `c ∣ (r r' + scale²)`.
-/

noncomputable section

namespace PascadiTwf.Bilinear

open Finset Filter MeasureTheory Set Real
open scoped UpperHalfPlane ComplexConjugate BigOperators

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open PascadiTwf.Exc
open PascadiTwf.Sparse
open PascadiTwf.Weighted
open PascadiTwf.Watt

/-! ### 1. Radial weight and elementary 1D sums -/

/-- `τ`-independent radial weight on `r ∈ ℤ` at level scale `c * Q_lev`. -/
def radWeightQ (N₀ : ℝ) (scale c : ℕ) (Q_lev : ℝ) (r : ℤ) : ℝ :=
  if |(r : ℝ)| ≤ 2 * heightK * (scale : ℝ) then 1
  else (max 1 (N₀ * |(r : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_lev)))⁻¹ ^ 2

theorem radWeightQ_pos (N₀ : ℝ) (scale c : ℕ) (Q_lev : ℝ) (r : ℤ) :
    0 < radWeightQ N₀ scale c Q_lev r := by
  unfold radWeightQ
  split_ifs
  · exact zero_lt_one
  · exact pow_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) 2

theorem radWeightQ_le_one (N₀ : ℝ) (scale c : ℕ) (Q_lev : ℝ) (r : ℤ) :
    radWeightQ N₀ scale c Q_lev r ≤ 1 := by
  unfold radWeightQ
  split_ifs
  · exact le_rfl
  · exact (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ (le_max_left _ _)) 2).trans_eq (one_pow 2)

theorem radWeightQ_le_of_dyadic {N₀ Q_lev : ℝ} {scale c j : ℕ} {r : ℤ}
    (hN : 0 < N₀) (hQ : 0 < Q_lev) (hscale : 1 ≤ scale) (hc : 1 ≤ c)
    (hgt : 2 * heightK * (scale : ℝ) < |(r : ℝ)|) (hge : (2 : ℝ) ^ j ≤ |(r : ℝ)|) :
    let R_star : ℝ := 32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀
    radWeightQ N₀ scale c Q_lev r ≤ (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 := by
  intro R_star
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  have hRpos : 0 < R_star := by unfold R_star; positivity
  unfold radWeightQ
  rw [ite_eq_right (not_le.mpr hgt)]
  have hrew : N₀ * |(r : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_lev) = |(r : ℝ)| / R_star := by
    unfold R_star; field_simp [hN.ne', hQ.ne', hscpos.ne', hcpos.ne']
  rw [hrew]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl ?_)
  exact div_le_div_of_nonneg_right hge hRpos.le

/-- Elementary tail bound `∑_{m ∈ Icc (M + 1) L} 1 / m² ≤ 2 / (M + 1)`. -/
theorem sum_inv_sq_Icc_le (M L : ℕ) :
    (∑ m ∈ Finset.Icc (M + 1) L, ((m : ℝ) ^ 2)⁻¹) ≤ 2 / ((M : ℝ) + 1) := by
  have htel (a b : ℕ) (ha : 2 ≤ a) :
      (∑ m ∈ Finset.Icc a b, ((m : ℝ) ^ 2)⁻¹) ≤ ((a - 1 : ℕ) : ℝ)⁻¹ := by
    induction b with
    | zero =>
      have : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]; positivity
    | succ b ih =>
      by_cases hlt : b + 1 < a
      · have : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this, Finset.sum_empty]; positivity
      · have hle : a ≤ b + 1 := not_lt.mp hlt
        have hstep (k : ℕ) :
            (∑ m ∈ Finset.Icc a (a + k), ((m : ℝ) ^ 2)⁻¹) ≤
              ((a - 1 : ℕ) : ℝ)⁻¹ - ((a + k : ℕ) : ℝ)⁻¹ := by
          induction k with
          | zero =>
            simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
            have ha1 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - 1 by omega)
            have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
            have hsub : ((a - 1 : ℕ) : ℝ)⁻¹ - (a : ℝ)⁻¹ = ((a - 1 : ℕ) : ℝ)⁻¹ * (a : ℝ)⁻¹ := by
              have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [hcast]; field_simp [ha0.ne', (show (a : ℝ) - 1 ≠ 0 by linarith [ha1, hcast])]
              ring
            rw [hsub, ← mul_inv]
            refine inv_anti₀ (by positivity) ?_
            have : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a 1
            rw [sq]; exact mul_le_mul_of_nonneg_right this ha0.le
          | succ k ihk =>
            have hIcc : Finset.Icc a (a + (k + 1)) = insert (a + (k + 1)) (Finset.Icc a (a + k)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have h1 : (((a + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹ ≤
                ((a + k : ℕ) : ℝ)⁻¹ - ((a + (k + 1) : ℕ) : ℝ)⁻¹ := by
              have hp1 : (0 : ℝ) < ((a + k : ℕ) : ℝ) := by positivity
              have hp2 : (0 : ℝ) < ((a + (k + 1) : ℕ) : ℝ) := by positivity
              have hdiff : ((a + k : ℕ) : ℝ)⁻¹ - ((a + (k + 1) : ℕ) : ℝ)⁻¹ =
                  (((a + k : ℕ) : ℝ) * ((a + (k + 1) : ℕ) : ℝ))⁻¹ := by
                field_simp [hp1.ne', hp2.ne']
                push_cast; ring
              rw [hdiff]
              refine inv_anti₀ (by positivity) ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hp2.le
            linarith
        have hrepr : b + 1 = a + (b + 1 - a) := by omega
        rw [hrepr]
        exact (hstep (b + 1 - a)).trans (sub_le_self _ (by positivity))
  cases M with
  | zero =>
    simp only [Nat.cast_zero, zero_add, div_one]
    by_cases hL : L = 0
    · subst hL; simp
    · have hIcc : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have ht := htel 2 L le_rfl
      norm_num at ht ⊢
      linarith
  | succ M' =>
    have ht := htel (M' + 2) L (by omega)
    have h1 : ((M' + 2 - 1 : ℕ) : ℝ)⁻¹ ≤ 2 / (((M' + 1 : ℕ) : ℝ) + 1) := by
      have hcast : ((M' + 2 - 1 : ℕ) : ℝ) = (M' : ℝ) + 1 := by
        rw [show M' + 2 - 1 = M' + 1 by omega]; push_cast; ring
      rw [hcast, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith
    exact ht.trans h1

/-- Sum of `gapWeight B T₀ k ^ 2` over `|k| ≤ 4 T₀²` is at most `49 * max 1 (T₀² / B)`. -/
theorem sum_gapWeight_sq_le {T₀ : ℕ} {B : ℝ} (hT₀ : 1 ≤ T₀) (hB : 1 ≤ B) :
    (∑ k ∈ Finset.Icc (-(4 * (T₀ : ℤ) ^ 2)) (4 * (T₀ : ℤ) ^ 2), gapWeight B T₀ k ^ 2) ≤
      49 * max 1 ((T₀ : ℝ) ^ 2 / B) := by
  have hBpos : 0 < B := by linarith
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
  set L : ℕ := 4 * T₀ ^ 2
  set D : ℝ := 8 * (T₀ : ℝ) ^ 2 / B
  have hDpos : 0 < D := by unfold D; positivity
  -- Split `Icc (-L) L` into `{0}`, positive `m ∈ Icc 1 L`, and negative `-m`.
  have hsplit :
      (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), gapWeight B T₀ k ^ 2) =
        1 + 2 * ∑ m ∈ Finset.Icc 1 L, gapWeight B T₀ (m : ℤ) ^ 2 := by
    have heven (m : ℕ) : gapWeight B T₀ (-(m : ℤ)) ^ 2 = gapWeight B T₀ (m : ℤ) ^ 2 := by
      unfold gapWeight; simp [abs_neg]
    have hdisj1 : Disjoint (Finset.Icc (1 : ℤ) (L : ℤ)) (Finset.Icc (-(L : ℤ)) (-1 : ℤ)) := by
      rw [Finset.disjoint_left]; intro x hx hy
      have := (Finset.mem_Icc.mp hx).1; have := (Finset.mem_Icc.mp hy).2; omega
    have h0not : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (L : ℤ) ∪ Finset.Icc (-(L : ℤ)) (-1 : ℤ) := by
      simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hunion : Finset.Icc (-(L : ℤ)) (L : ℤ) =
        insert 0 (Finset.Icc (1 : ℤ) (L : ℤ) ∪ Finset.Icc (-(L : ℤ)) (-1 : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
    rw [hunion, Finset.sum_insert h0not, Finset.sum_union hdisj1]
    have h0val : gapWeight B T₀ 0 ^ 2 = 1 := by unfold gapWeight; simp
    have hpos_eq :
        (∑ k ∈ Finset.Icc (1 : ℤ) (L : ℤ), gapWeight B T₀ k ^ 2) =
          ∑ m ∈ Finset.Icc 1 L, gapWeight B T₀ (m : ℤ) ^ 2 := by
      refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
      · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        exact ⟨(m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro k hk; have := (Finset.mem_Icc.mp hk).1
        rw [Int.toNat_of_nonneg (by omega)]
    have hneg_eq :
        (∑ k ∈ Finset.Icc (-(L : ℤ)) (-1 : ℤ), gapWeight B T₀ k ^ 2) =
          ∑ m ∈ Finset.Icc 1 L, gapWeight B T₀ (m : ℤ) ^ 2 := by
      refine Finset.sum_bij (fun k _ => (-k).toNat) ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega
      · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        exact ⟨-(m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro k hk; have := (Finset.mem_Icc.mp hk).2
        have heq : ((-(k)).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        rw [heq]; unfold gapWeight; simp [abs_neg]
    rw [h0val, hpos_eq, hneg_eq]; ring
  have hcastL : (-(4 * (T₀ : ℤ) ^ 2)) = -(L : ℤ) ∧ (4 * (T₀ : ℤ) ^ 2) = (L : ℤ) := by
    unfold L; push_cast; exact ⟨rfl, rfl⟩
  rw [hcastL.1, hcastL.2, hsplit]
  -- Bound `∑ m ∈ Icc 1 L, gapWeight B T₀ m ^ 2 ≤ 24 * max 1 (T₀² / B)`.
  set M₀ : ℕ := ⌊D⌋₊
  have hpart :
      (∑ m ∈ Finset.Icc 1 L, gapWeight B T₀ (m : ℤ) ^ 2) ≤
        (∑ m ∈ (Finset.Icc 1 L).filter (fun m => m ≤ M₀), (1 : ℝ)) +
        ∑ m ∈ (Finset.Icc 1 L).filter (fun m => M₀ < m), D ^ 2 * ((m : ℝ) ^ 2)⁻¹ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 L) (fun m => m ≤ M₀)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun m _ => ?_
      exact (pow_le_pow_left₀ (gapWeight_pos _ _ _).le (gapWeight_le_one _ _ _) 2).trans_eq (one_pow 2)
    · have hfilt : (Finset.Icc 1 L).filter (fun m => ¬ m ≤ M₀) =
          (Finset.Icc 1 L).filter (fun m => M₀ < m) := by ext m; simp [not_le]
      rw [hfilt]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      unfold gapWeight
      have harg : B / (8 * (T₀ : ℝ) ^ 2) * |((m : ℤ) : ℝ)| = (m : ℝ) / D := by
        unfold D; rw [Int.cast_natCast, abs_of_pos hm_pos]
        field_simp [hBpos.ne', hT0pos.ne']
      rw [harg]
      have hle : (max 1 ((m : ℝ) / D))⁻¹ ≤ D / (m : ℝ) := by
        have h1 : (max 1 ((m : ℝ) / D))⁻¹ ≤ ((m : ℝ) / D)⁻¹ :=
          inv_anti₀ (by positivity) (le_max_right _ _)
        rwa [inv_div] at h1
      have hsq := pow_le_pow_left₀ (by positivity) hle 2
      exact hsq.trans_eq (by rw [div_pow, div_eq_mul_inv])
  have h1_le : (∑ _m ∈ (Finset.Icc 1 L).filter (fun m => m ≤ M₀), (1 : ℝ)) ≤ D := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.Icc 1 L).filter (fun m => m ≤ M₀) ⊆ Finset.Icc 1 M₀ := fun m hm =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩
    have hc : ((Finset.Icc 1 L).filter (fun m => m ≤ M₀)).card ≤ M₀ :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hDpos.le)
  have h2_le :
      (∑ m ∈ (Finset.Icc 1 L).filter (fun m => M₀ < m), D ^ 2 * ((m : ℝ) ^ 2)⁻¹) ≤
        2 * D * max 1 (D / 8) := by
    have hsub : (Finset.Icc 1 L).filter (fun m => M₀ < m) ⊆ Finset.Icc (M₀ + 1) L := fun m hm =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩
    rw [← Finset.mul_sum]
    have hs1 :
        (∑ m ∈ (Finset.Icc 1 L).filter (fun m => M₀ < m), ((m : ℝ) ^ 2)⁻¹) ≤ 2 / ((M₀ : ℝ) + 1) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_sq_Icc_le M₀ L)
    have hDM : D < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one D
    calc
      D ^ 2 * ∑ m ∈ (Finset.Icc 1 L).filter (fun m => M₀ < m), ((m : ℝ) ^ 2)⁻¹
          ≤ D ^ 2 * (2 / ((M₀ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hs1 (sq_nonneg D)
      _ ≤ D ^ 2 * (2 / D) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg D)
        exact div_le_div_of_nonneg_left (by norm_num) hDpos hDM.le
      _ = 2 * D * 1 := by field_simp [hDpos.ne']
      _ ≤ 2 * D * max 1 (D / 8) := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hD_le : D ≤ 8 * max 1 ((T₀ : ℝ) ^ 2 / B) := by
    unfold D
    have h1 := le_max_right (1 : ℝ) ((T₀ : ℝ) ^ 2 / B)
    have : 8 * (T₀ : ℝ) ^ 2 / B = 8 * ((T₀ : ℝ) ^ 2 / B) := by ring
    linarith
  have h2_le' : (∑ m ∈ (Finset.Icc 1 L).filter (fun m => M₀ < m), D ^ 2 * ((m : ℝ) ^ 2)⁻¹) ≤
      16 * max 1 ((T₀ : ℝ) ^ 2 / B) := by
    -- Actually `D^2 * (2 / (M₀ + 1)) ≤ 2 * D` directly!
    have hsub : (Finset.Icc 1 L).filter (fun m => M₀ < m) ⊆ Finset.Icc (M₀ + 1) L := fun m hm =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩
    rw [← Finset.mul_sum]
    have hs1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_sq_Icc_le M₀ L)
    have hDM : D < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one D
    calc
      D ^ 2 * ∑ m ∈ (Finset.Icc 1 L).filter (fun m => M₀ < m), ((m : ℝ) ^ 2)⁻¹
          ≤ D ^ 2 * (2 / ((M₀ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hs1 (sq_nonneg D)
      _ ≤ D ^ 2 * (2 / D) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hDpos hDM.le) (sq_nonneg D)
      _ = 2 * D := by field_simp [hDpos.ne']
      _ ≤ 16 * max 1 ((T₀ : ℝ) ^ 2 / B) := by linarith
  have h1max : (1 : ℝ) ≤ max 1 ((T₀ : ℝ) ^ 2 / B) := le_max_left _ _
  linarith

/-- Dyadic radial weight sum: for EVERY `R_* > 0` and `L : ℕ`,
`∑_{j < L} 2^j * (max 1 (2^j / R_*))⁻² ≤ 4 * R_*`. -/
theorem sum_dyadic_weight_le {R_star : ℝ} (hR : 0 < R_star) (L : ℕ) :
    (∑ j ∈ Finset.range L, (2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2) ≤
      4 * R_star := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun j => (2 : ℝ) ^ j ≤ R_star)]
  -- Part 1: `2^j ≤ R_*`.
  have h1 :
      (∑ j ∈ (Finset.range L).filter (fun j => (2 : ℝ) ^ j ≤ R_star),
          (2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2) ≤ 2 * R_star := by
    set S₁ := (Finset.range L).filter (fun j => (2 : ℝ) ^ j ≤ R_star)
    rcases S₁.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty]; positivity
    set J : ℕ := S₁.max' hne
    have hJmem : J ∈ S₁ := Finset.max'_mem S₁ hne
    have hJle : (2 : ℝ) ^ J ≤ R_star := (Finset.mem_filter.mp hJmem).2
    have hsub : S₁ ⊆ Finset.range (J + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S₁ j hj))
    have hterm :
        (∑ j ∈ S₁, (2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2) ≤
          ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := by
      refine (Finset.sum_le_sum fun j _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      exact mul_le_of_le_one_right (by positivity)
        ((pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ (le_max_left _ _)) 2).trans_eq (one_pow 2))
    have hgeom : (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j) = (2 : ℝ) ^ (J + 1) - 1 := by
      have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (J + 1)
      linarith
    refine hterm.trans ?_
    rw [hgeom, pow_succ]
    linarith
  -- Part 2: `R_* < 2^j`.
  have h2 :
      (∑ j ∈ (Finset.range L).filter (fun j => ¬ (2 : ℝ) ^ j ≤ R_star),
          (2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2) ≤ 2 * R_star := by
    set S₂ := (Finset.range L).filter (fun j => ¬ (2 : ℝ) ^ j ≤ R_star)
    rcases S₂.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty]; positivity
    set J₀ : ℕ := S₂.min' hne
    have hJ0mem : J₀ ∈ S₂ := Finset.min'_mem S₂ hne
    have hJ0gt : R_star < (2 : ℝ) ^ J₀ := not_le.mp (Finset.mem_filter.mp hJ0mem).2
    have hterm (j : ℕ) (hj : j ∈ S₂) :
        (2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 = R_star ^ 2 * ((2 : ℝ) ^ j)⁻¹ := by
      have hgt : R_star < (2 : ℝ) ^ j := not_le.mp (Finset.mem_filter.mp hj).2
      have h1le : 1 ≤ (2 : ℝ) ^ j / R_star := (one_le_div hR).mpr hgt.le
      rw [max_eq_right h1le, inv_div, div_pow]
      field_simp [hR.ne', (show (2 : ℝ) ^ j ≠ 0 by positivity)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsub : S₂ ⊆ Finset.Ico J₀ (J₀ + L) := by
      intro j hj
      have hjL : j < L := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le S₂ j hj, by omega⟩
    have hsum_inv :
        (∑ j ∈ S₂, ((2 : ℝ) ^ j)⁻¹) ≤ 2 / (2 : ℝ) ^ J₀ := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      have hrew :
          (∑ j ∈ Finset.Ico J₀ (J₀ + L), ((2 : ℝ) ^ j)⁻¹) =
            ((2 : ℝ) ^ J₀)⁻¹ * ∑ k ∈ Finset.range L, ((1 / 2 : ℝ) ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j - J₀) ?_ ?_ ?_ ?_
        · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega
        · intro k hk; refine ⟨J₀ + k, Finset.mem_Ico.mpr ⟨by omega, by
            have := Finset.mem_range.mp hk; omega⟩, by omega⟩
        · intro j hj
          have hj1 := (Finset.mem_Ico.mp hj).1
          have heq : j = J₀ + (j - J₀) := by omega
          conv_lhs => rw [heq, pow_add, mul_inv]
          rw [one_div, inv_pow]
      rw [hrew]
      have hgeom : (∑ k ∈ Finset.range L, (1 / 2 : ℝ) ^ k) ≤ 2 := by
        have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) L
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L := by positivity
        have hval : ((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L := by ring
        linarith
      calc
        ((2 : ℝ) ^ J₀)⁻¹ * ∑ k ∈ Finset.range L, (1 / 2 : ℝ) ^ k
            ≤ ((2 : ℝ) ^ J₀)⁻¹ * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 2 / (2 : ℝ) ^ J₀ := by ring
    calc
      R_star ^ 2 * ∑ j ∈ S₂, ((2 : ℝ) ^ j)⁻¹ ≤ R_star ^ 2 * (2 / (2 : ℝ) ^ J₀) :=
        mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg R_star)
      _ ≤ R_star ^ 2 * (2 / R_star) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hR hJ0gt.le) (sq_nonneg R_star)
      _ = 2 * R_star := by field_simp [hR.ne']
  linarith

/-! ### 2. Unit, divisor, and tuple fiber cardinality bounds -/

/-- For coprime `u, v`, fixed `c ≥ 1`, `|ε| = 1`, `scale ≥ 1`, and fixed residues `(r, s)`,
at most `scale` units `w ∈ (ZMod (c * u * v))ˣ` satisfy
`r ≡ ε * scale * unitRep w [ZMOD c * v]` and `s ≡ ε * scale * unitRep w [ZMOD c * u]`. -/
theorem card_units_congruence_le {c u v scale : ℕ} {ε : ℤ} {r s : ℤ}
    (hc : 1 ≤ c) (hcop : u.Coprime v)
    (hscale : 1 ≤ scale) (hε : |ε| = 1) [NeZero (c * u * v)] :
    ((Finset.univ : Finset (ZMod (c * u * v))ˣ).filter fun w =>
      r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
      s ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)]).card ≤ scale := by
  set q : ℕ := c * u * v
  have hqpos : 0 < q := NeZero.pos q
  have hscpos : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  let F := (Finset.univ : Finset (ZMod q)ˣ).filter fun w =>
    r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
    s ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)]
  change F.card ≤ scale
  rcases F.eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  set g : ℕ := Nat.gcd scale q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hscpos
  have hg_le : g ≤ scale := Nat.gcd_le_left q hscpos
  set q' : ℕ := q / g
  set sc' : ℕ := scale / g
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_right scale q)) hg_pos
  have hq_eq : q' * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right scale q)
  have hsc_eq : sc' * g = scale := Nat.div_mul_cancel (Nat.gcd_dvd_left scale q)
  have hcop' : q'.Coprime sc' := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  -- Every `w ∈ F` has `w.val.val ≡ w₀.val.val [MOD q']`.
  have hmod (w : (ZMod q)ˣ) (hw : w ∈ F) : (w : ZMod q).val ≡ (w₀ : ZMod q).val [MOD q'] := by
    have h1 := (Finset.mem_filter.mp hw).2
    have h0 := (Finset.mem_filter.mp hw₀).2
    have hcv : ((c * v : ℕ) : ℤ) ∣ ε * (scale : ℤ) * (unitRep w₀ - unitRep w) := by
      have hm := h1.1.symm.trans h0.1
      have hd := Int.modEq_iff_dvd.mp hm
      convert hd using 1; ring
    have hcu : ((c * u : ℕ) : ℤ) ∣ ε * (scale : ℤ) * (unitRep w₀ - unitRep w) := by
      have hm := h1.2.symm.trans h0.2
      have hd := Int.modEq_iff_dvd.mp hm
      convert hd using 1; ring
    -- Since `u.Coprime v`, `(c * u * v) ∣ ε * scale * (unitRep w₀ - unitRep w)`.
    have hq_dvd : (q : ℤ) ∣ ε * (scale : ℤ) * (unitRep w₀ - unitRep w) := by
      obtain ⟨k₁, hk₁⟩ := hcv
      have hcZ : (c : ℤ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hc).ne'
      have hu_dvd_vk : (u : ℤ) ∣ (v : ℤ) * k₁ := by
        obtain ⟨k₂, hk₂⟩ := hcu
        refine ⟨k₂, ?_⟩
        have : (c : ℤ) * ((v : ℤ) * k₁) = (c : ℤ) * ((u : ℤ) * k₂) := by
          push_cast at hk₁ hk₂; linarith
        exact mul_left_cancel₀ hcZ this
      obtain ⟨k₃, hk₃⟩ := hcop.isCoprime.dvd_of_dvd_mul_left hu_dvd_vk
      refine ⟨k₃, ?_⟩
      unfold q; push_cast at hk₁ ⊢
      rw [hk₁, hk₃]; ring
    -- Cancel `ε` (`|ε| = 1`, so `ε^2 = 1`).
    have hq_dvd2 : (q : ℤ) ∣ (scale : ℤ) * (unitRep w₀ - unitRep w) := by
      obtain ⟨k, hk⟩ := hq_dvd
      refine ⟨ε * k, ?_⟩
      have hε2 : ε * ε = 1 := by
        rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> decide
      calc
        (scale : ℤ) * (unitRep w₀ - unitRep w)
            = ε * (ε * (scale : ℤ) * (unitRep w₀ - unitRep w)) := by
          rw [← mul_assoc, ← mul_assoc, hε2, one_mul]
        _ = ε * ((q : ℤ) * k) := by rw [hk]
        _ = (q : ℤ) * (ε * k) := by ring
    -- Replace `unitRep` by `ZMod.val` modulo `q`.
    have hq_dvd3 : (q : ℤ) ∣ (scale : ℤ) * (((w₀ : ZMod q).val : ℤ) - ((w : ZMod q).val : ℤ)) := by
      have hdiff_mod : unitRep w₀ - unitRep w ≡ ((w₀ : ZMod q).val : ℤ) - ((w : ZMod q).val : ℤ)
          [ZMOD (q : ℤ)] :=
        (centered_modEq q _).sub (centered_modEq q _)
      have hdiff_dvd := Int.modEq_iff_dvd.mp hdiff_mod
      obtain ⟨m, hm⟩ := hdiff_dvd
      have hmul : (scale : ℤ) * (((w₀ : ZMod q).val : ℤ) - ((w : ZMod q).val : ℤ)) =
          (scale : ℤ) * (unitRep w₀ - unitRep w) + (q : ℤ) * ((scale : ℤ) * m) := by
        have : (((w₀ : ZMod q).val : ℤ) - ((w : ZMod q).val : ℤ)) =
            (unitRep w₀ - unitRep w) + (q : ℤ) * m := by linarith
        rw [this]; ring
      rw [hmul]
      exact dvd_add hq_dvd2 (dvd_mul_right _ _)
    -- Divide by `g = gcd(scale, q)` and cancel coprime `sc'`.
    have hq'_dvd : (q' : ℤ) ∣ (sc' : ℤ) * (((w₀ : ZMod q).val : ℤ) - ((w : ZMod q).val : ℤ)) := by
      obtain ⟨k, hk⟩ := hq_dvd3
      have h1 : (q : ℤ) = (q' : ℤ) * (g : ℤ) := by exact_mod_cast hq_eq.symm
      have h2 : (scale : ℤ) = (sc' : ℤ) * (g : ℤ) := by exact_mod_cast hsc_eq.symm
      rw [h1, h2] at hk
      have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      refine ⟨k, ?_⟩
      have : (g : ℤ) * ((sc' : ℤ) * (((w₀ : ZMod q).val : ℤ) - ((w : ZMod q).val : ℤ))) =
          (g : ℤ) * ((q' : ℤ) * k) := by linarith
      exact mul_left_cancel₀ hgZ this
    have hfinal := hcop'.isCoprime.dvd_of_dvd_mul_left hq'_dvd
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hfinal)
  -- Inject `F` into `Finset.range g` via `w ↦ (w : ZMod q).val / q'`.
  have hinj : Set.InjOn (fun w : (ZMod q)ˣ => (w : ZMod q).val / q') (F : Set (ZMod q)ˣ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hma : (a : ZMod q).val % q' = (w₀ : ZMod q).val % q' := hmod a ha
    have hmb : (b : ZMod q).val % q' = (w₀ : ZMod q).val % q' := hmod b hb
    have ha_eq : (a : ZMod q).val / q' * q' + (a : ZMod q).val % q' = (a : ZMod q).val :=
      Nat.div_add_mod' _ _
    have hb_eq : (b : ZMod q).val / q' * q' + (b : ZMod q).val % q' = (b : ZMod q).val :=
      Nat.div_add_mod' _ _
    have hval : (a : ZMod q).val = (b : ZMod q).val := by rw [← ha_eq, ← hb_eq, hab, hma, hmb]
    exact Units.ext (ZMod.val_injective q hval)
  have hsub : F.image (fun w : (ZMod q)ˣ => (w : ZMod q).val / q') ⊆ Finset.range g := by
    intro k hk
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hk
    have hlt : (w : ZMod q).val < q' * g := hq_eq.symm ▸ ZMod.val_lt (w : ZMod q)
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq'_pos).mpr (by linarith))
  calc
    F.card = (F.image (fun w : (ZMod q)ˣ => (w : ZMod q).val / q')).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range g).card := Finset.card_le_card hsub
    _ = g := Finset.card_range g
    _ ≤ scale := hg_le

/-- Number of positive naturals `d ∈ I` dividing a nonzero integer `D` with `D.natAbs ≤ X`. -/
theorem card_int_divisors_le {D : ℤ} {X τ_div : ℕ} (hD : D ≠ 0) (hDX : D.natAbs ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) (I : Finset ℕ) :
    (I.filter (fun d : ℕ => (d : ℤ) ∣ D)).card ≤ τ_div := by
  have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hD
  have hsub : I.filter (fun d : ℕ => (d : ℤ) ∣ D) ⊆ D.natAbs.divisors := by
    intro d hd
    have hdvdZ : (d : ℤ) ∣ D := (Finset.mem_filter.mp hd).2
    have hdvdN : d ∣ D.natAbs := Int.natCast_dvd.mp hdvdZ
    exact Nat.mem_divisors.mpr ⟨hdvdN, hpos.ne'⟩
  exact (Finset.card_le_card hsub).trans (hτ D.natAbs hpos hDX)

/-- Number of integer pairs `(a, b) ∈ S` solving `a * b = M` (`M ≠ 0`, `M.natAbs ≤ X`)
is at most `2 * τ_div`. -/
theorem card_int_mul_eq_le {M : ℤ} {X τ_div : ℕ} (hM : M ≠ 0) (hMX : M.natAbs ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) (S : Finset (ℤ × ℤ)) :
    (S.filter (fun p => p.1 * p.2 = M)).card ≤ 2 * τ_div := by
  have hpos : 0 < M.natAbs := Int.natAbs_pos.mpr hM
  let F := S.filter (fun p => p.1 * p.2 = M)
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (decide (p.1 < 0), p.1.natAbs)) (F : Set (ℤ × ℤ)) := by
    intro a ha b hb hab
    dsimp only at hab
    obtain ⟨hsgn, habs⟩ := Prod.ext_iff.mp hab
    dsimp only at hsgn habs
    have ha_eq := (Finset.mem_filter.mp ha).2
    have hb_eq := (Finset.mem_filter.mp hb).2
    have ha1_ne : a.1 ≠ 0 := left_ne_zero_of_mul (ha_eq.symm ▸ hM)
    have hb1_ne : b.1 ≠ 0 := left_ne_zero_of_mul (hb_eq.symm ▸ hM)
    have h1 : a.1 = b.1 := by
      have hs : (a.1 < 0) ↔ (b.1 < 0) := by
        simpa [decide_eq_decide] using hsgn
      omega
    have h2 : a.2 = b.2 := mul_left_cancel₀ ha1_ne (ha_eq.trans (h1 ▸ hb_eq.symm))
    exact Prod.ext h1 h2
  have hsub : F.image (fun p : ℤ × ℤ => (decide (p.1 < 0), p.1.natAbs)) ⊆
      (Finset.univ : Finset Bool) ×ˢ M.natAbs.divisors := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hpeq := (Finset.mem_filter.mp hp).2
    have hdvd : p.1.natAbs ∣ M.natAbs := ⟨p.2.natAbs, by rw [← Int.natAbs_mul, hpeq]⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Nat.mem_divisors.mpr ⟨hdvd, hpos.ne'⟩⟩
  calc
    F.card = (F.image (fun p : ℤ × ℤ => (decide (p.1 < 0), p.1.natAbs))).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ M.natAbs.divisors).card := Finset.card_le_card hsub
    _ = 2 * M.natAbs.divisors.card := by rw [Finset.card_product]; rfl
    _ ≤ 2 * τ_div := Nat.mul_le_mul_left 2 (hτ M.natAbs hpos hMX)

/-- For any `(u, v) ∈ [T₀², 4 T₀²]²`, at most `τ_div²` tuples `τ ∈ Tuples` map to `(u, v)`. -/
theorem card_tuples_uv_le {T₀ X τ_div : ℕ} (hT₀ : 1 ≤ T₀) (hX : 4 * T₀ ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div)
    (Tuples : Finset (ℕ × ℕ × ℕ × ℕ)) {u v : ℕ}
    (hu1 : T₀ ^ 2 ≤ u) (hu2 : u ≤ 4 * T₀ ^ 2) (hv1 : T₀ ^ 2 ≤ v) (hv2 : v ≤ 4 * T₀ ^ 2) :
    (Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 = u ∧ τ.1 * τ.2.2.1 = v)).card ≤ τ_div ^ 2 := by
  let F := Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 = u ∧ τ.1 * τ.2.2.1 = v)
  have hu_pos : 0 < u := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hu1
  have hv_pos : 0 < v := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hv1
  have hinj : Set.InjOn (fun τ : ℕ × ℕ × ℕ × ℕ => (τ.2.1, τ.1)) (F : Set _) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha_eq := (Finset.mem_filter.mp ha).2
    have hb_eq := (Finset.mem_filter.mp hb).2
    obtain ⟨h21, h1⟩ := Prod.ext_iff.mp hab
    dsimp only at h21 h1
    have ha21_pos : 0 < a.2.1 := Nat.pos_of_mul_pos_right (ha_eq.1.symm ▸ hu_pos)
    have ha1_pos : 0 < a.1 := Nat.pos_of_mul_pos_right (ha_eq.2.symm ▸ hv_pos)
    have h222 : a.2.2.2 = b.2.2.2 := by
      apply Nat.eq_of_mul_eq_mul_left ha21_pos
      rw [ha_eq.1, h21, hb_eq.1]
    have h221 : a.2.2.1 = b.2.2.1 := by
      apply Nat.eq_of_mul_eq_mul_left ha1_pos
      rw [ha_eq.2, h1, hb_eq.2]
    exact Prod.ext h1 (Prod.ext h21 (Prod.ext h221 h222))
  have hsub : F.image (fun τ => (τ.2.1, τ.1)) ⊆ u.divisors ×ˢ v.divisors := by
    intro p hp
    obtain ⟨τ, hτf, rfl⟩ := Finset.mem_image.mp hp
    have heq := (Finset.mem_filter.mp hτf).2
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨τ.2.2.2, heq.1.symm⟩, hu_pos.ne'⟩,
        Nat.mem_divisors.mpr ⟨⟨τ.2.2.1, heq.2.symm⟩, hv_pos.ne'⟩⟩
  calc
    F.card = (F.image (fun τ => (τ.2.1, τ.1))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (u.divisors ×ˢ v.divisors).card := Finset.card_le_card hsub
    _ = u.divisors.card * v.divisors.card := Finset.card_product _ _
    _ ≤ τ_div * τ_div := Nat.mul_le_mul (hτ u hu_pos (hu2.trans hX)) (hτ v hv_pos (hv2.trans hX))
    _ = τ_div ^ 2 := by ring

/-! ### 3. Full 5-subcase hyperbola sum over `(r, r')` with `c ∣ (r r' + scale²)` -/

/-- Sum of `radWeightQ` over a single integer variable `r ∈ Icc (-R_max) R_max`. -/
theorem sum_radWeightQ_1d_le {N₀ Q_lev : ℝ} {scale c : ℕ} {R_max : ℤ}
    (hN : 0 < N₀) (hQ : 0 < Q_lev) (hscale : 1 ≤ scale) (hc : 1 ≤ c) (hRmax : 0 ≤ R_max) :
    let R_star : ℝ := 32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀
    (∑ r ∈ Finset.Icc (-R_max) R_max, radWeightQ N₀ scale c Q_lev r) ≤
      4 * heightK * (scale : ℝ) + 1 + 8 * R_star := by
  intro R_star
  have hK1 := one_le_heightK
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  have hRpos : 0 < R_star := by unfold R_star; positivity
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-R_max) R_max)
    (fun r : ℤ => |(r : ℝ)| ≤ 2 * heightK * (scale : ℝ))]
  refine add_le_add ?_ ?_
  · -- Small `|r| ≤ 2 * heightK * scale`.
    set B₀ : ℤ := ⌊2 * heightK * (scale : ℝ)⌋
    have hB0_nn : 0 ≤ B₀ := Int.floor_nonneg.mpr (by positivity)
    have hsub : (Finset.Icc (-R_max) R_max).filter (fun r : ℤ => |(r : ℝ)| ≤ 2 * heightK * (scale : ℝ)) ⊆
        Finset.Icc (-B₀) B₀ := by
      intro r hr
      have habs : |(r : ℝ)| ≤ 2 * heightK * (scale : ℝ) := (Finset.mem_filter.mp hr).2
      rw [← Int.cast_abs] at habs
      exact Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr habs))
    have hcard : (((Finset.Icc (-R_max) R_max).filter (fun r : ℤ => |(r : ℝ)| ≤ 2 * heightK * (scale : ℝ))).card : ℝ) ≤
        4 * heightK * (scale : ℝ) + 1 := by
      have hc1 := Finset.card_le_card hsub
      have hIcc : (Finset.Icc (-B₀) B₀).card = (2 * B₀ + 1).toNat := by rw [Int.card_Icc]; omega
      have hcast : ((Finset.Icc (-B₀) B₀).card : ℝ) = 2 * (B₀ : ℝ) + 1 := by
        rw [hIcc]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ 2 * B₀ + 1)
      have hBf : (B₀ : ℝ) ≤ 2 * heightK * (scale : ℝ) := Int.floor_le _
      have hle : (((Finset.Icc (-R_max) R_max).filter (fun r : ℤ => |(r : ℝ)| ≤ 2 * heightK * (scale : ℝ))).card : ℝ) ≤
          ((Finset.Icc (-B₀) B₀).card : ℝ) := by exact_mod_cast hc1
      linarith
    refine (Finset.sum_le_sum fun r _ => radWeightQ_le_one N₀ scale c Q_lev r).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hcard
  · -- Large `|r| > 2 * heightK * scale`: dyadic shells `2^j ≤ r.natAbs < 2^{j+1}`.
    set S_lg := (Finset.Icc (-R_max) R_max).filter (fun r : ℤ => ¬ |(r : ℝ)| ≤ 2 * heightK * (scale : ℝ))
    set L : ℕ := R_max.toNat + 1
    have hmaps : ∀ r ∈ S_lg, Nat.log 2 r.natAbs ∈ Finset.range L := by
      intro r hr
      have hrm := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
      have hle : r.natAbs ≤ R_max.toNat := by omega
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.log_le_self 2 r.natAbs) (by omega))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hshell (j : ℕ) :
        (∑ r ∈ S_lg.filter (fun r => Nat.log 2 r.natAbs = j), radWeightQ N₀ scale c Q_lev r) ≤
          2 * ((2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2) := by
      let Sj := S_lg.filter (fun r => Nat.log 2 r.natAbs = j)
      have hcard : (Sj.card : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
        have hinj : Set.InjOn (fun r : ℤ => (decide (r < 0), r.natAbs)) (Sj : Set ℤ) := by
          intro a _ b _ hab
          dsimp only at hab
          obtain ⟨hs, ha⟩ := Prod.ext_iff.mp hab
          dsimp only at hs ha
          have : (a < 0) ↔ (b < 0) := by simpa [decide_eq_decide] using hs
          omega
        have hsub : Sj.image (fun r : ℤ => (decide (r < 0), r.natAbs)) ⊆
            (Finset.univ : Finset Bool) ×ˢ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
          intro p hp
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
          have hgt : 2 * heightK * (scale : ℝ) < |(r : ℝ)| := not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
          have hpos : r.natAbs ≠ 0 := by
            intro h0; have : r = 0 := Int.natAbs_eq_zero.mp h0; subst this
            simp at hgt; linarith [mul_pos (zero_lt_one.trans_le hK1) hscpos]
          have hlog := (Finset.mem_filter.mp hr).2
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
          · rw [← hlog]; exact Nat.pow_log_le_self 2 hpos
          · rw [← hlog]; exact Nat.lt_pow_succ_log_self (by decide) r.natAbs
        have hc1 : Sj.card ≤ 2 * 2 ^ j := by
          calc
            Sj.card = (Sj.image _).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card :=
              Finset.card_le_card hsub
            _ = 2 * (2 ^ (j + 1) - 2 ^ j) := by rw [Finset.card_product, Nat.card_Ico]; rfl
            _ = 2 * 2 ^ j := by rw [pow_succ]; omega
        exact_mod_cast hc1
      have hterm (r : ℤ) (hr : r ∈ Sj) :
          radWeightQ N₀ scale c Q_lev r ≤ (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 := by
        have hgt : 2 * heightK * (scale : ℝ) < |(r : ℝ)| :=
          not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
        have hpos : r.natAbs ≠ 0 := by
          intro h0; have : r = 0 := Int.natAbs_eq_zero.mp h0; subst this
          simp at hgt; linarith [mul_pos (zero_lt_one.trans_le hK1) hscpos]
        have hlog := (Finset.mem_filter.mp hr).2
        have hgeN : 2 ^ j ≤ r.natAbs := by rw [← hlog]; exact Nat.pow_log_le_self 2 hpos
        have hgeR : (2 : ℝ) ^ j ≤ |(r : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hgeN
        exact radWeightQ_le_of_dyadic hN hQ hscale hc hgt hgeR
      calc
        ∑ r ∈ Sj, radWeightQ N₀ scale c Q_lev r
            ≤ ∑ _r ∈ Sj, (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 := Finset.sum_le_sum hterm
        _ = (Sj.card : ℝ) * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (2 : ℝ) ^ j) * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => hshell j).trans ?_
    rw [← Finset.mul_sum]
    linarith [sum_dyadic_weight_le hRpos L]

/-- Helper applying `BilateralLocal.hyperbola_card` to a filtered subset `S ⊆ Icc (-R) R × Icc (-R) R`
of nonzero-product pairs with `r * r' ≡ -scale² [ZMOD c]` and `c ≤ 2 * |r * r'| ≤ N_bound`. -/
private theorem hyperbola_box_card_le {c scale X τ_div : ℕ} {N_bd : ℤ}
    (hc : 1 ≤ c) (hN : 0 ≤ N_bd)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div)
    (S : Finset (ℤ × ℤ))
    (hmod : ∀ p ∈ S, ((c : ℤ) ∣ p.1 * p.2 + (scale : ℤ) ^ 2))
    (hne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hge : ∀ p ∈ S, (c : ℤ) ≤ 2 * |p.1 * p.2|)
    (hle : ∀ p ∈ S, 2 * |p.1 * p.2| ≤ N_bd)
    (hX : ∀ p ∈ S, (p.1 * p.2).natAbs ≤ X) :
    (S.card : ℝ) ≤ 4 * (N_bd : ℝ) * (τ_div : ℝ) / (c : ℝ) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  rcases S.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hc_le_N : (c : ℤ) ≤ N_bd := (hge p₀ hp₀).trans (hle p₀ hp₀)
  have hc_le_NR : (c : ℝ) ≤ (N_bd : ℝ) := by exact_mod_cast hc_le_N
  have hhyp : S.card ≤ ((N_bd / (c : ℤ)).toNat + 1) * (2 * τ_div) := by
    refine hyperbola_card S (M := (c : ℤ)) (N := N_bd) (A := -((scale : ℤ) ^ 2))
      (by omega) hN ?_ ?_ ?_ ?_
    · intro p hp; exact mul_ne_zero (hne p hp).1 (hne p hp).2
    · intro p hp
      rw [Int.modEq_iff_dvd]
      have hd := hmod p hp
      convert hd.neg_right using 1; ring
    · intro p hp p' hp'
      have h1 := hle p hp
      have h2 := hle p' hp'
      have htri := abs_sub (p.1 * p.2) (p'.1 * p'.2)
      linarith
    · intro p hp
      have hpos : 0 < (p.1 * p.2).natAbs := Int.natAbs_pos.mpr (mul_ne_zero (hne p hp).1 (hne p hp).2)
      exact hτ _ hpos (hX p hp)
  have hcast : (S.card : ℝ) ≤ (((N_bd / (c : ℤ)).toNat : ℝ) + 1) * (2 * (τ_div : ℝ)) := by
    exact_mod_cast hhyp
  have hdiv_le : ((N_bd / (c : ℤ)).toNat : ℝ) ≤ (N_bd : ℝ) / (c : ℝ) := by
    have hnn : 0 ≤ N_bd / (c : ℤ) := Int.ediv_nonneg hN (by omega)
    rw [le_div_iff₀ hcpos]
    have hmul : (N_bd / (c : ℤ)) * (c : ℤ) ≤ N_bd := Int.ediv_mul_le _ (by omega)
    have heq : ((N_bd / (c : ℤ)).toNat : ℤ) = N_bd / (c : ℤ) := Int.toNat_of_nonneg hnn
    exact_mod_cast (heq ▸ hmul)
  have hone_le : (1 : ℝ) ≤ (N_bd : ℝ) / (c : ℝ) := (one_le_div hcpos).mpr hc_le_NR
  calc
    (S.card : ℝ) ≤ ((N_bd : ℝ) / (c : ℝ) + (N_bd : ℝ) / (c : ℝ)) * (2 * (τ_div : ℝ)) :=
      hcast.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = 4 * (N_bd : ℝ) * (τ_div : ℝ) / (c : ℝ) := by ring

/-- **Master per-`c` hyperbola sum bound (`Case A`)**:
for fixed `c ≥ 1`, `R_max ≥ 0`, and `hτ` covering `X ≥ R_max² + scale²`, bounds
```
  ∑ r, ∑ r' ∈ [-R_max, R_max], [c ∣ (r r' + scale²) ∧ r r' + scale² ≠ 0] radWeightQ r * radWeightQ r'
```
across all 5 subcases (`zero`, `small_prod`, `both_small`, `one_small`, `both_large`). -/
theorem sum_radWeightQ_hyperbola_le {N₀ Q_lev : ℝ} {scale c X τ_div : ℕ} {R_max : ℤ}
    (hN : 0 < N₀) (hQ : 0 < Q_lev) (hscale : 1 ≤ scale) (hc : 1 ≤ c) (hRmax : 0 ≤ R_max)
    (hX : R_max.toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let R_star : ℝ := 32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀
    (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
      if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
        radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
      else 0) ≤
      (if c ∣ scale ^ 2 then 2 * (4 * heightK * (scale : ℝ) + 1 + 8 * R_star) else 0) +
      (if c ≤ 2 * scale ^ 2 then 2 * (τ_div : ℝ) else 0) +
      36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / (c : ℝ) +
      288 * heightK * (scale : ℝ) * (τ_div : ℝ) * (R_star / (c : ℝ)) +
      512 * (τ_div : ℝ) * (R_star ^ 2 / (c : ℝ)) := by
  intro R_star
  have hK1 := one_le_heightK
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  have hRpos : 0 < R_star := by unfold R_star; positivity
  set Box : Finset (ℤ × ℤ) := Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max
  set Valid : Finset (ℤ × ℤ) :=
    Box.filter (fun p => ((c : ℤ) ∣ p.1 * p.2 + (scale : ℤ) ^ 2) ∧ p.1 * p.2 + (scale : ℤ) ^ 2 ≠ 0)
  let w (p : ℤ × ℤ) : ℝ := radWeightQ N₀ scale c Q_lev p.1 * radWeightQ N₀ scale c Q_lev p.2
  have hw_nn (p : ℤ × ℤ) : 0 ≤ w p :=
    mul_nonneg (radWeightQ_pos _ _ _ _ _).le (radWeightQ_pos _ _ _ _ _).le
  have hw_le1 (p : ℤ × ℤ) : w p ≤ 1 :=
    (mul_le_mul (radWeightQ_le_one _ _ _ _ _) (radWeightQ_le_one _ _ _ _ _)
      (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
  have hsum_union_le (s₁ s₂ : Finset (ℤ × ℤ)) :
      (∑ p ∈ s₁ ∪ s₂, w p) ≤ (∑ p ∈ s₁, w p) + ∑ p ∈ s₂, w p := by
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := w)
    have hnn : 0 ≤ ∑ p ∈ s₁ ∩ s₂, w p := Finset.sum_nonneg fun p _ => hw_nn p
    linarith
  have hlhs_eq :
      (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
        if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
          radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
        else 0) = ∑ p ∈ Valid, w p := by
    rw [← Finset.sum_product']
    unfold Valid w
    rw [Finset.sum_filter]
  rw [hlhs_eq]
  -- Partition `Valid` into 6 pieces:
  -- P0 (`r = 0 ∨ r' = 0`), Psp (`r ≠ 0, r' ≠ 0, 2|rr'| < c`),
  -- Pss (both small), Psl (`r` small, `r'` large), Pls (`r` large, `r'` small), Pll (both large).
  set K2s : ℝ := 2 * heightK * (scale : ℝ)
  let P0 := Valid.filter (fun p => p.1 = 0 ∨ p.2 = 0)
  let Psp := Valid.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 2 * |p.1 * p.2| < (c : ℤ))
  let Pss := Valid.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (c : ℤ) ≤ 2 * |p.1 * p.2| ∧
    |(p.1 : ℝ)| ≤ K2s ∧ |(p.2 : ℝ)| ≤ K2s)
  let Psl := Valid.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (c : ℤ) ≤ 2 * |p.1 * p.2| ∧
    |(p.1 : ℝ)| ≤ K2s ∧ K2s < |(p.2 : ℝ)|)
  let Pls := Valid.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (c : ℤ) ≤ 2 * |p.1 * p.2| ∧
    K2s < |(p.1 : ℝ)| ∧ |(p.2 : ℝ)| ≤ K2s)
  let Pll := Valid.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (c : ℤ) ≤ 2 * |p.1 * p.2| ∧
    K2s < |(p.1 : ℝ)| ∧ K2s < |(p.2 : ℝ)|)
  have hcover : Valid ⊆ P0 ∪ (Psp ∪ (Pss ∪ (Psl ∪ (Pls ∪ Pll)))) := by
    intro p hp
    by_cases h0 : p.1 = 0 ∨ p.2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
    · push Not at h0
      refine Finset.mem_union_right _ ?_
      by_cases hsp : 2 * |p.1 * p.2| < (c : ℤ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0.1, h0.2, hsp⟩)
      · have hge : (c : ℤ) ≤ 2 * |p.1 * p.2| := not_lt.mp hsp
        refine Finset.mem_union_right _ ?_
        by_cases h1 : |(p.1 : ℝ)| ≤ K2s <;> by_cases h2 : |(p.2 : ℝ)| ≤ K2s
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0.1, h0.2, hge, h1, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hp, h0.1, h0.2, hge, h1, not_le.mp h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hp, h0.1, h0.2, hge, not_le.mp h1, h2⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp, h0.1, h0.2, hge, not_le.mp h1, not_le.mp h2⟩)))
  have hsum_cov :
      (∑ p ∈ Valid, w p) ≤
        (∑ p ∈ P0, w p) + (∑ p ∈ Psp, w p) + (∑ p ∈ Pss, w p) +
        ((∑ p ∈ Psl, w p) + (∑ p ∈ Pls, w p)) + (∑ p ∈ Pll, w p) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover fun p _ _ => hw_nn p
    have u1 := hsum_union_le P0 (Psp ∪ (Pss ∪ (Psl ∪ (Pls ∪ Pll))))
    have u2 := hsum_union_le Psp (Pss ∪ (Psl ∪ (Pls ∪ Pll)))
    have u3 := hsum_union_le Pss (Psl ∪ (Pls ∪ Pll))
    have u4 := hsum_union_le Psl (Pls ∪ Pll)
    have u5 := hsum_union_le Pls Pll
    linarith
  have hprod_le_X (p : ℤ × ℤ) (hp : p ∈ Valid) : (p.1 * p.2).natAbs ≤ X := by
    have hb := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have h1 := Finset.mem_Icc.mp hb.1
    have h2 := Finset.mem_Icc.mp hb.2
    have ha1 : p.1.natAbs ≤ R_max.toNat := by omega
    have ha2 : p.2.natAbs ≤ R_max.toNat := by omega
    rw [Int.natAbs_mul]
    calc
      p.1.natAbs * p.2.natAbs ≤ R_max.toNat * R_max.toNat := Nat.mul_le_mul ha1 ha2
      _ = R_max.toNat ^ 2 := by ring
      _ ≤ X := by omega
  -- Subcase 1: `P0` (`r = 0 ∨ r' = 0`).
  have hP0 : (∑ p ∈ P0, w p) ≤
      if c ∣ scale ^ 2 then 2 * (4 * heightK * (scale : ℝ) + 1 + 8 * R_star) else 0 := by
    by_cases hcd : c ∣ scale ^ 2
    · rw [ite_eq_left hcd]
      set S₁ := (Finset.Icc (-R_max) R_max).image (fun r' : ℤ => ((0 : ℤ), r'))
      set S₂ := (Finset.Icc (-R_max) R_max).image (fun r : ℤ => (r, (0 : ℤ)))
      have hsub : P0 ⊆ S₁ ∪ S₂ := by
        intro p hp
        have hb := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        rcases (Finset.mem_filter.mp hp).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, hb.2, Prod.ext h1.symm rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, hb.1, Prod.ext rfl h2.symm⟩)
      have h1d := sum_radWeightQ_1d_le (R_max := R_max) hN hQ hscale hc hRmax
      have hs1 : (∑ p ∈ S₁, w p) ≤ 4 * heightK * (scale : ℝ) + 1 + 8 * R_star := by
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).2)]
        refine (Finset.sum_le_sum fun r' _ => ?_).trans h1d
        unfold w
        exact mul_le_of_le_one_left (radWeightQ_pos _ _ _ _ _).le (radWeightQ_le_one _ _ _ _ _)
      have hs2 : (∑ p ∈ S₂, w p) ≤ 4 * heightK * (scale : ℝ) + 1 + 8 * R_star := by
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).1)]
        refine (Finset.sum_le_sum fun r _ => ?_).trans h1d
        unfold w
        exact mul_le_of_le_one_right (radWeightQ_pos _ _ _ _ _).le (radWeightQ_le_one _ _ _ _ _)
      have hcov := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw_nn _).trans
        (hsum_union_le S₁ S₂)
      linarith
    · rw [ite_eq_right hcd]
      have hemp : P0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hdvd := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        have hmul0 : p.1 * p.2 = 0 := by
          rcases (Finset.mem_filter.mp hp).2 with h | h <;> simp [h]
        rw [hmul0, zero_add] at hdvd
        exact hcd (Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd))
      rw [hemp, Finset.sum_empty]
  -- Subcase 2: `Psp` (`r ≠ 0, r' ≠ 0, 2|rr'| < c`).
  have hPsp : (∑ p ∈ Psp, w p) ≤ if c ≤ 2 * scale ^ 2 then 2 * (τ_div : ℝ) else 0 := by
    rcases Psp.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
    · rw [hemp, Finset.sum_empty]; split_ifs <;> positivity
    have hp0_v := (Finset.mem_filter.mp hp₀).1
    have hp0_f := (Finset.mem_filter.mp hp₀).2
    have hp0_d := (Finset.mem_filter.mp hp0_v).2
    have hc_le : c ≤ 2 * scale ^ 2 := by
      have hdvdN : c ∣ (p₀.1 * p₀.2 + (scale : ℤ) ^ 2).natAbs := Int.natCast_dvd.mp hp0_d.1
      have hc_le_absN : c ≤ (p₀.1 * p₀.2 + (scale : ℤ) ^ 2).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hp0_d.2) hdvdN
      have hc_le_abs : (c : ℤ) ≤ |p₀.1 * p₀.2 + (scale : ℤ) ^ 2| := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hc_le_absN
      have htri : |p₀.1 * p₀.2 + (scale : ℤ) ^ 2| ≤ |p₀.1 * p₀.2| + (scale : ℤ) ^ 2 := by
        have h := abs_add_le (p₀.1 * p₀.2) ((scale : ℤ) ^ 2)
        rwa [abs_of_nonneg (sq_nonneg (scale : ℤ))] at h
      have h2c : (c : ℤ) ≤ 2 * (scale : ℤ) ^ 2 := by linarith [hp0_f.2.2]
      exact_mod_cast h2c
    rw [ite_eq_left hc_le]
    -- Every `p ∈ Psp` has the EXACT same product `p.1 * p.2 = p₀.1 * p₀.2`!
    have hprod_eq (p : ℤ × ℤ) (hp : p ∈ Psp) : p.1 * p.2 = p₀.1 * p₀.2 := by
      have hp_f := (Finset.mem_filter.mp hp).2
      have hp_d := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have hdiff_dvd : (c : ℤ) ∣ p.1 * p.2 - p₀.1 * p₀.2 := by
        have h := dvd_sub hp_d hp0_d.1
        convert h using 1; ring
      have hdiff_lt : |p.1 * p.2 - p₀.1 * p₀.2| < (c : ℤ) := by
        have h1 := abs_sub (p.1 * p.2) (p₀.1 * p₀.2)
        linarith [hp_f.2.2, hp0_f.2.2]
      obtain ⟨k, hk⟩ := hdiff_dvd
      have hk0 : k = 0 := by
        by_contra hne
        have h1 : 1 ≤ |k| := Int.one_le_abs hne
        have h2 : (c : ℤ) ≤ |(c : ℤ) * k| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hc)]
          nlinarith
        rw [← hk] at h2; linarith
      rw [hk0, mul_zero] at hk
      linarith
    have hsub : Psp ⊆ Box.filter (fun p => p.1 * p.2 = p₀.1 * p₀.2) := fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, hprod_eq p hp⟩
    have hc_le_2τ : Psp.card ≤ 2 * τ_div :=
      (Finset.card_le_card hsub).trans
        (card_int_mul_eq_le (mul_ne_zero hp0_f.1 hp0_f.2.1) (hprod_le_X p₀ hp0_v) hτ Box)
    refine (Finset.sum_le_sum fun p _ => hw_le1 p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc_le_2τ
  -- Subcase 3: `Pss` (both small `|r|, |r'| ≤ 2 * heightK * scale`, `c ≤ 2 |r r'|`).
  have hPss : (∑ p ∈ Pss, w p) ≤ 36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / (c : ℝ) := by
    set N_bd : ℤ := ⌈8 * heightK ^ 2 * (scale : ℝ) ^ 2⌉
    have hN_nn : 0 ≤ N_bd := Int.ceil_nonneg (by positivity)
    have hcard : (Pss.card : ℝ) ≤ 4 * (N_bd : ℝ) * (τ_div : ℝ) / (c : ℝ) := by
      refine hyperbola_box_card_le hc hN_nn hτ Pss
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1)
        (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2.1⟩)
        (fun p hp => (Finset.mem_filter.mp hp).2.2.2.1)
        (fun p hp => ?_)
        (fun p hp => hprod_le_X p (Finset.mem_filter.mp hp).1)
      have hf := (Finset.mem_filter.mp hp).2.2.2.2
      have hreal : 2 * |(p.1 * p.2 : ℝ)| ≤ 8 * heightK ^ 2 * (scale : ℝ) ^ 2 := by
        rw [abs_mul]
        have hmul := mul_le_mul hf.1 hf.2 (abs_nonneg _) (by unfold K2s; positivity)
        unfold K2s at hmul
        nlinarith
      have hcast : ((2 * |p.1 * p.2| : ℤ) : ℝ) ≤ (N_bd : ℝ) := by
        push_cast; exact hreal.trans (Int.le_ceil _)
      exact_mod_cast hcast
    have hN_le : (N_bd : ℝ) ≤ 9 * heightK ^ 2 * (scale : ℝ) ^ 2 := by
      have hlt := Int.ceil_lt_add_one (8 * heightK ^ 2 * (scale : ℝ) ^ 2)
      have h1 : (1 : ℝ) ≤ heightK ^ 2 * (scale : ℝ) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ (by exact_mod_cast hscale))
      linarith
    refine (Finset.sum_le_sum fun p _ => hw_le1 p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hcard.trans (by
      calc
        4 * (N_bd : ℝ) * (τ_div : ℝ) / (c : ℝ)
            ≤ 4 * (9 * heightK ^ 2 * (scale : ℝ) ^ 2) * (τ_div : ℝ) / (c : ℝ) := by gcongr
        _ = 36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / (c : ℝ) := by ring)
  -- Subcase 4a: `Psl` (`|r| ≤ K2s`, `K2s < |r'|`, `c ≤ 2 |r r'|`).
  set L : ℕ := R_max.toNat + 1
  have hPsl : (∑ p ∈ Psl, w p) ≤ 144 * heightK * (scale : ℝ) * (τ_div : ℝ) * (R_star / (c : ℝ)) := by
    have hmaps : ∀ p ∈ Psl, Nat.log 2 p.2.natAbs ∈ Finset.range L := by
      intro p hp
      have hb := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      have hle : p.2.natAbs ≤ R_max.toNat := by omega
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.log_le_self 2 p.2.natAbs) (by omega))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hshell (j : ℕ) :
        (∑ p ∈ Psl.filter (fun p => Nat.log 2 p.2.natAbs = j), w p) ≤
          36 * heightK * (scale : ℝ) * (τ_div : ℝ) / (c : ℝ) *
            ((2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2) := by
      let Sj := Psl.filter (fun p => Nat.log 2 p.2.natAbs = j)
      set N_bd : ℤ := ⌈8 * heightK * (scale : ℝ) * (2 : ℝ) ^ j⌉
      have hN_nn : 0 ≤ N_bd := Int.ceil_nonneg (by positivity)
      have hcard : (Sj.card : ℝ) ≤ 4 * (N_bd : ℝ) * (τ_div : ℝ) / (c : ℝ) := by
        refine hyperbola_box_card_le hc hN_nn hτ Sj
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.1)
          (fun p hp => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1⟩)
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2.1)
          (fun p hp => ?_)
          (fun p hp => hprod_le_X p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2.2.1
        have hlog := (Finset.mem_filter.mp hp).2
        have h2lt : p.2.natAbs < 2 ^ (j + 1) := by rw [← hlog]; exact Nat.lt_pow_succ_log_self (by decide) _
        have h2le : |(p.2 : ℝ)| ≤ 2 * (2 : ℝ) ^ j := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]
          have : (p.2.natAbs : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h2lt.le
          simpa [pow_succ, mul_comm] using this
        have hreal : 2 * |(p.1 * p.2 : ℝ)| ≤ 8 * heightK * (scale : ℝ) * (2 : ℝ) ^ j := by
          rw [abs_mul]
          have hmul := mul_le_mul h1 h2le (abs_nonneg _) (by unfold K2s; positivity)
          unfold K2s at hmul; linarith
        have hcast : ((2 * |p.1 * p.2| : ℤ) : ℝ) ≤ (N_bd : ℝ) := by
          push_cast; exact hreal.trans (Int.le_ceil _)
        exact_mod_cast hcast
      have hN_le : (N_bd : ℝ) ≤ 9 * heightK * (scale : ℝ) * (2 : ℝ) ^ j := by
        have hlt := Int.ceil_lt_add_one (8 * heightK * (scale : ℝ) * (2 : ℝ) ^ j)
        have h1 : (1 : ℝ) ≤ heightK * (scale : ℝ) * (2 : ℝ) ^ j :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hK1 (by exact_mod_cast hscale)) (one_le_pow₀ (by norm_num))
        linarith
      have hterm (p : ℤ × ℤ) (hp : p ∈ Sj) : w p ≤ (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 := by
        have hgt : 2 * heightK * (scale : ℝ) < |(p.2 : ℝ)| :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2.2.2
        have hp2_ne : p.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
        have hlog := (Finset.mem_filter.mp hp).2
        have hgeN : 2 ^ j ≤ p.2.natAbs := by
          rw [← hlog]; exact Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hp2_ne)
        have hgeR : (2 : ℝ) ^ j ≤ |(p.2 : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hgeN
        unfold w
        exact (mul_le_of_le_one_left (radWeightQ_pos _ _ _ _ _).le (radWeightQ_le_one _ _ _ _ _)).trans
          (radWeightQ_le_of_dyadic hN hQ hscale hc hgt hgeR)
      calc
        ∑ p ∈ Sj, w p ≤ ∑ _p ∈ Sj, (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 := Finset.sum_le_sum hterm
        _ = (Sj.card : ℝ) * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (9 * heightK * (scale : ℝ) * (2 : ℝ) ^ j) * (τ_div : ℝ) / (c : ℝ)) *
              (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (hcard.trans ?_) (by positivity)
          gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => hshell j).trans ?_
    rw [← Finset.mul_sum]
    calc
      36 * heightK * (scale : ℝ) * (τ_div : ℝ) / (c : ℝ) *
          ∑ j ∈ Finset.range L, (2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2
          ≤ 36 * heightK * (scale : ℝ) * (τ_div : ℝ) / (c : ℝ) * (4 * R_star) :=
        mul_le_mul_of_nonneg_left (sum_dyadic_weight_le hRpos L) (by positivity)
      _ = 144 * heightK * (scale : ℝ) * (τ_div : ℝ) * (R_star / (c : ℝ)) := by ring
  -- Subcase 4b: `Pls` equals `Psl` by swapping `(r, r') ↦ (r', r)`.
  have hPls : (∑ p ∈ Pls, w p) = ∑ p ∈ Psl, w p := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpV, h1, h2, hge, hlg, hsm⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpB, hdvd, hne⟩ := Finset.mem_filter.mp hpV
      have hpB' : (p.2, p.1) ∈ Box := by
        obtain ⟨a, b⟩ := Finset.mem_product.mp hpB; exact Finset.mem_product.mpr ⟨b, a⟩
      have hcomm : p.2 * p.1 = p.1 * p.2 := mul_comm _ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpB', hcomm ▸ hdvd, hcomm ▸ hne⟩,
        h2, h1, hcomm ▸ hge, hsm, hlg⟩
    · intro a _ b _ hab
      obtain ⟨h2, h1⟩ := Prod.ext_iff.mp hab; exact Prod.ext h1 h2
    · intro p hp
      obtain ⟨hpV, h1, h2, hge, hsm, hlg⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpB, hdvd, hne⟩ := Finset.mem_filter.mp hpV
      have hpB' : (p.2, p.1) ∈ Box := by
        obtain ⟨a, b⟩ := Finset.mem_product.mp hpB; exact Finset.mem_product.mpr ⟨b, a⟩
      have hcomm : p.2 * p.1 = p.1 * p.2 := mul_comm _ _
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpB', hcomm ▸ hdvd, hcomm ▸ hne⟩,
        h2, h1, hcomm ▸ hge, hlg, hsm⟩, rfl⟩
    · intro p _; unfold w; ring
  -- Subcase 5: `Pll` (`K2s < |r|`, `K2s < |r'|`, `c ≤ 2 |r r'|`).
  have hPll : (∑ p ∈ Pll, w p) ≤ 512 * (τ_div : ℝ) * (R_star ^ 2 / (c : ℝ)) := by
    have hmaps : ∀ p ∈ Pll, (Nat.log 2 p.1.natAbs, Nat.log 2 p.2.natAbs) ∈ Finset.range L ×ˢ Finset.range L := by
      intro p hp
      have hb := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have h1 := Finset.mem_Icc.mp hb.1
      have h2 := Finset.mem_Icc.mp hb.2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.log_le_self 2 p.1.natAbs) (by omega)),
          Finset.mem_range.mpr (lt_of_le_of_lt (Nat.log_le_self 2 p.2.natAbs) (by omega))⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
    have hshell (i j : ℕ) :
        (∑ p ∈ Pll.filter (fun p => (Nat.log 2 p.1.natAbs, Nat.log 2 p.2.natAbs) = (i, j)), w p) ≤
          32 * (τ_div : ℝ) / (c : ℝ) *
            ((2 : ℝ) ^ i * (max 1 ((2 : ℝ) ^ i / R_star))⁻¹ ^ 2) *
            ((2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2) := by
      let Sij := Pll.filter (fun p => (Nat.log 2 p.1.natAbs, Nat.log 2 p.2.natAbs) = (i, j))
      set N_bd : ℤ := 8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j
      have hN_nn : 0 ≤ N_bd := by unfold N_bd; positivity
      have hcard : (Sij.card : ℝ) ≤ 4 * (N_bd : ℝ) * (τ_div : ℝ) / (c : ℝ) := by
        refine hyperbola_box_card_le hc hN_nn hτ Sij
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.1)
          (fun p hp => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1⟩)
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2.1)
          (fun p hp => ?_)
          (fun p hp => hprod_le_X p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        obtain ⟨hi, hj⟩ := Prod.ext_iff.mp (Finset.mem_filter.mp hp).2
        dsimp only at hi hj
        have h1lt : p.1.natAbs < 2 ^ (i + 1) := by rw [← hi]; exact Nat.lt_pow_succ_log_self (by decide) _
        have h2lt : p.2.natAbs < 2 ^ (j + 1) := by rw [← hj]; exact Nat.lt_pow_succ_log_self (by decide) _
        have hnat : 2 * (p.1 * p.2).natAbs ≤ 8 * 2 ^ i * 2 ^ j := by
          rw [Int.natAbs_mul]
          have a1 : p.1.natAbs ≤ 2 * 2 ^ i := by simpa [pow_succ, mul_comm] using h1lt.le
          have a2 : p.2.natAbs ≤ 2 * 2 ^ j := by simpa [pow_succ, mul_comm] using h2lt.le
          calc
            2 * (p.1.natAbs * p.2.natAbs) ≤ 2 * ((2 * 2 ^ i) * (2 * 2 ^ j)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul a1 a2)
            _ = 8 * 2 ^ i * 2 ^ j := by ring
        have hcast : ((2 * (p.1 * p.2).natAbs : ℕ) : ℤ) ≤ ((8 * 2 ^ i * 2 ^ j : ℕ) : ℤ) := by
          exact_mod_cast hnat
        simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.natCast_natAbs, N_bd] using hcast
      have hterm (p : ℤ × ℤ) (hp : p ∈ Sij) :
          w p ≤ (max 1 ((2 : ℝ) ^ i / R_star))⁻¹ ^ 2 * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 := by
        have hpll := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        obtain ⟨hi, hj⟩ := Prod.ext_iff.mp (Finset.mem_filter.mp hp).2
        dsimp only at hi hj
        have hge1 : (2 : ℝ) ^ i ≤ |(p.1 : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast (by rw [← hi]; exact Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hpll.1))
        have hge2 : (2 : ℝ) ^ j ≤ |(p.2 : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast (by rw [← hj]; exact Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hpll.2.1))
        unfold w
        exact mul_le_mul
          (radWeightQ_le_of_dyadic hN hQ hscale hc hpll.2.2.2.1 hge1)
          (radWeightQ_le_of_dyadic hN hQ hscale hc hpll.2.2.2.2 hge2)
          (radWeightQ_pos _ _ _ _ _).le (by positivity)
      calc
        ∑ p ∈ Sij, w p
            ≤ ∑ _p ∈ Sij, (max 1 ((2 : ℝ) ^ i / R_star))⁻¹ ^ 2 * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2 :=
          Finset.sum_le_sum hterm
        _ = (Sij.card : ℝ) * ((max 1 ((2 : ℝ) ^ i / R_star))⁻¹ ^ 2 * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (N_bd : ℝ) * (τ_div : ℝ) / (c : ℝ)) *
              ((max 1 ((2 : ℝ) ^ i / R_star))⁻¹ ^ 2 * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by unfold N_bd; push_cast; ring
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hshell i j).trans ?_
    have hfact :
        (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          32 * (τ_div : ℝ) / (c : ℝ) *
            ((2 : ℝ) ^ i * (max 1 ((2 : ℝ) ^ i / R_star))⁻¹ ^ 2) *
            ((2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2)) =
        32 * (τ_div : ℝ) / (c : ℝ) *
          (∑ i ∈ Finset.range L, (2 : ℝ) ^ i * (max 1 ((2 : ℝ) ^ i / R_star))⁻¹ ^ 2) *
          (∑ j ∈ Finset.range L, (2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
    rw [hfact]
    have hd := sum_dyadic_weight_le hRpos L
    calc
      32 * (τ_div : ℝ) / (c : ℝ) *
          (∑ i ∈ Finset.range L, (2 : ℝ) ^ i * (max 1 ((2 : ℝ) ^ i / R_star))⁻¹ ^ 2) *
          (∑ j ∈ Finset.range L, (2 : ℝ) ^ j * (max 1 ((2 : ℝ) ^ j / R_star))⁻¹ ^ 2)
          ≤ 32 * (τ_div : ℝ) / (c : ℝ) * (4 * R_star) * (4 * R_star) := by
        have hnn : 0 ≤ ∑ i ∈ Finset.range L, (2 : ℝ) ^ i * (max 1 ((2 : ℝ) ^ i / R_star))⁻¹ ^ 2 :=
          Finset.sum_nonneg fun _ _ => by positivity
        gcongr
      _ = 512 * (τ_div : ℝ) * (R_star ^ 2 / (c : ℝ)) := by ring
  linarith

end PascadiTwf.Bilinear
end
