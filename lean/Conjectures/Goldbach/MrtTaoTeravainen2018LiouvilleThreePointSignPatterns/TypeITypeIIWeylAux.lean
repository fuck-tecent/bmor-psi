import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.BohrAndFourierComplexity

/-!
# Auxiliary Lemmas for Quadratic Weyl Differencing and Dirichlet Approximation

Provides linear exponential sum bounds, Dirichlet approximation with coprime numerator,
simultaneous Bohr step existence, 2-step quadratic Weyl differencing, and the
divisible/non-divisible reciprocal-square Weyl major-arc bounds.
-/

namespace MrtTt2018

open Finset

noncomputable section

/-! ## Elementary Character and Harmonic-Square Helpers -/

lemma eR_nat_mul (t : ℝ) (n : ℕ) : eR (t * (n : ℝ)) = (eR t) ^ n := by
  induction n with
  | zero => simp [eR_zero]
  | succ k ih => push_cast; rw [mul_add, mul_one, eR_add, ih, pow_succ]

lemma eR_int_mul (t : ℝ) (k : ℤ) : eR (t * (k : ℝ)) = (eR t) ^ k := by
  cases k with
  | ofNat n => simpa using eR_nat_mul t n
  | negSucc n =>
    simp only [Int.cast_negSucc, zpow_negSucc]
    rw [mul_neg, eR_neg, ← eR_nat_mul]

lemma eP_nat_mul_eq_eR (P : ℕ) [NeZero P] (ξ : ZMod P) (m : ℕ) :
    eP P (ξ * (m : ZMod P)) = eR (((ξ.val : ℝ) / (P : ℝ)) * (m : ℝ)) := by
  rw [mul_comm, eP_nat_mul, eR_nat_mul]; rfl

lemma torusDist_le_abs (t : ℝ) : torusDist t ≤ |t| := by
  simpa using torusDist_le_abs_sub_int t 0

lemma torusDist_sub_le (s t : ℝ) : torusDist (s - t) ≤ torusDist s + torusDist t := by
  rw [sub_eq_add_neg, ← torusDist_neg t]; exact torusDist_add_le s (-t)

lemma eR_ne_one_of_torusDist_pos {t : ℝ} (h : 0 < torusDist t) : eR t ≠ 1 := by
  intro h1
  obtain ⟨k, rfl⟩ := (eR_eq_one_iff t).mp h1
  have h0 : torusDist (k : ℝ) = 0 := by
    have := torusDist_add_int 0 k; rwa [zero_add, torusDist_zero] at this
  linarith

lemma sum_inv_sq_tail_le (K : ℕ) (hK : 1 ≤ K) :
    ∀ N : ℕ, ∑ k ∈ Icc (K + 1) N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  intro N
  suffices h : ∀ N : ℕ, K ≤ N →
      ∑ k ∈ Icc (K + 1) N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / (N : ℝ) by
    rcases le_or_gt K N with hKN | hNK
    · linarith [h N hKN, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
    · have hemp : Icc (K + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
  intro N hKN
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hKN with hEq | hlt
    · have hemp : Icc (K + 1) (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, hEq, sub_self]
    · have hm : K ≤ m := by omega
      have hIcc : Icc (K + 1) (m + 1) = insert (m + 1) (Icc (K + 1) m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : 1 / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
            1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos)
          (by rw [sq]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hm1_pos.le)
      linarith [ih hm]

lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hsplit : Icc 1 N = insert 1 (Icc 2 N) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_inv_sq_tail_le 1 le_rfl N
    norm_num at htail ⊢; linarith

/-! ## Linear Geometric Sum Bounds -/

/-- Unified upper bound `min(M, 1 / (2 ‖t‖_{ℝ/ℤ}))` for linear exponential sums. -/
def weylLinearBound (M t : ℝ) : ℝ :=
  if torusDist t = 0 then M else min M (1 / (2 * torusDist t))

lemma weylLinearBound_nonneg {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : 0 ≤ weylLinearBound M t := by
  unfold weylLinearBound
  split_ifs with h
  · exact hM
  · exact le_min hM (div_nonneg zero_le_one (mul_nonneg zero_le_two (torusDist_nonneg t)))

lemma weylLinearBound_le_self (M t : ℝ) : weylLinearBound M t ≤ M := by
  unfold weylLinearBound; split_ifs; exact le_rfl; exact min_le_left _ _

lemma weylLinearBound_le_inv {M t : ℝ} (ht : 0 < torusDist t) :
    weylLinearBound M t ≤ 1 / (2 * torusDist t) := by
  unfold weylLinearBound; rw [ite_eq_right (fun h => (ht.ne' h).elim)]; exact min_le_right _ _

lemma weylLinearBound_mono {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (t : ℝ) :
    weylLinearBound M₁ t ≤ weylLinearBound M₂ t := by
  unfold weylLinearBound; split_ifs; exact hM; exact min_le_min_right _ hM

lemma norm_sum_eR_linear_Icc_le (a b : ℕ) (α β : ℝ) :
    ‖∑ m ∈ Icc a b, eR (α * (m : ℝ) + β)‖ ≤ weylLinearBound ((Icc a b).card : ℝ) α := by
  have htriv : ‖∑ m ∈ Icc a b, eR (α * (m : ℝ) + β)‖ ≤ ((Icc a b).card : ℝ) := by
    calc ‖∑ m ∈ Icc a b, eR (α * (m : ℝ) + β)‖
        ≤ ∑ m ∈ Icc a b, ‖eR (α * (m : ℝ) + β)‖ := norm_sum_le _ _
      _ = ((Icc a b).card : ℝ) := by simp [norm_eR]
  unfold weylLinearBound
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have ht : 0 < torusDist α := lt_of_le_of_ne (torusDist_nonneg α) (Ne.symm h0)
    by_cases hab : a ≤ b
    · set L : ℕ := b + 1 - a
      have hne : eR α ≠ 1 := eR_ne_one_of_torusDist_pos ht
      have hrew : ∑ m ∈ Icc a b, eR (α * (m : ℝ) + β) =
          eR (α * (a : ℝ) + β) * ∑ j ∈ Finset.range L, (eR α) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun m => m - a)
          (fun m hm => Finset.mem_range.mpr (by have := mem_Icc.mp hm; omega))
          (fun m₁ hm₁ m₂ hm₂ hEq => by
            dsimp only at hEq; have := mem_Icc.mp hm₁; have := mem_Icc.mp hm₂; omega)
          (fun j hj => ⟨a + j, mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega),
            by dsimp only; omega⟩)
          (fun m hm => by
            have hma := (mem_Icc.mp hm).1
            rw [← eR_nat_mul, ← eR_add]
            congr 1; rw [Nat.cast_sub hma]; ring)
      rw [hrew, geom_sum_eq hne L, norm_mul, norm_eR, one_mul, norm_div]
      have hnum : ‖(eR α) ^ L - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_pow, norm_eR, one_pow, norm_one]; norm_num)
      have hden : 4 * torusDist α ≤ ‖eR α - 1‖ := four_mul_torusDist_le_norm_eR_sub_one α
      calc ‖(eR α) ^ L - 1‖ / ‖eR α - 1‖
          ≤ 2 / (4 * torusDist α) := div_le_div₀ (by norm_num) hnum (by linarith) hden
        _ = 1 / (2 * torusDist α) := by field_simp [ht.ne']; ring
    · have hemp : Icc a b = ∅ := Finset.Icc_eq_empty hab
      rw [hemp, Finset.sum_empty, norm_zero]
      exact div_nonneg zero_le_one (mul_nonneg zero_le_two ht.le)

/-! ## Dirichlet Approximation and Simultaneous Bohr Step -/

/-- 1D Dirichlet approximation with coprime numerator and denominator. -/
theorem dirichlet_approx (θ : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ q : ℕ, ∃ a : ℤ, 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
      |(q : ℝ) * θ - (a : ℝ)| ≤ 1 / (Q : ℝ) := by
  have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  let bucket : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊(Q : ℝ) * Int.fract ((k.val : ℝ) * θ)⌋₊,
      Nat.floor_lt (mul_nonneg hQR.le (Int.fract_nonneg _)) |>.mpr
        (by nlinarith [Int.fract_lt_one ((k.val : ℝ) * θ)])⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hord : ∃ u v : Fin (Q + 1), u.val < v.val ∧ bucket u = bucket v := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i, j, h, hEq⟩
    · exact ⟨j, i, h, hEq.symm⟩
  obtain ⟨u, v, huv, hbuv⟩ := hord
  set q₀ : ℕ := v.val - u.val
  have hq₀_pos : 1 ≤ q₀ := by omega
  have hq₀_le : q₀ ≤ Q := by have := v.isLt; omega
  set a₀ : ℤ := ⌊(v.val : ℝ) * θ⌋ - ⌊(u.val : ℝ) * θ⌋
  have hfloor_eq : ⌊(Q : ℝ) * Int.fract ((u.val : ℝ) * θ)⌋₊ =
      ⌊(Q : ℝ) * Int.fract ((v.val : ℝ) * θ)⌋₊ := congrArg Fin.val hbuv
  have hu1 := Nat.floor_le (mul_nonneg hQR.le (Int.fract_nonneg ((u.val : ℝ) * θ)))
  have hu2 := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((u.val : ℝ) * θ))
  have hv1 := Nat.floor_le (mul_nonneg hQR.le (Int.fract_nonneg ((v.val : ℝ) * θ)))
  have hv2 := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((v.val : ℝ) * θ))
  rw [hfloor_eq] at hu1 hu2
  have hdiff_Q : (Q : ℝ) * |Int.fract ((v.val : ℝ) * θ) - Int.fract ((u.val : ℝ) * θ)| ≤ 1 := by
    rw [← abs_of_pos hQR, ← abs_mul, mul_sub, abs_le]; constructor <;> linarith
  have hfrac_eq : Int.fract ((v.val : ℝ) * θ) - Int.fract ((u.val : ℝ) * θ) =
      (q₀ : ℝ) * θ - (a₀ : ℝ) := by
    simp only [Int.fract, a₀, q₀, Int.cast_sub, Nat.cast_sub huv.le]; ring
  have hbound₀ : |(q₀ : ℝ) * θ - (a₀ : ℝ)| ≤ 1 / (Q : ℝ) := by
    rw [← hfrac_eq, le_div_iff₀ hQR, mul_comm]; exact hdiff_Q
  set g : ℕ := Nat.gcd a₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_dvd_q : g ∣ q₀ := Nat.gcd_dvd_right _ _
  have hg_dvd_a : g ∣ a₀.natAbs := Nat.gcd_dvd_left _ _
  have hg_dvd_aZ : (g : ℤ) ∣ a₀ := Int.ofNat_dvd_left.mpr hg_dvd_a
  set q : ℕ := q₀ / g
  set a : ℤ := a₀ / (g : ℤ)
  have hqg : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q
  have hag : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_aZ
  have hanat : a.natAbs = a₀.natAbs / g := by
    have h1 : a.natAbs * g = a₀.natAbs := by
      have := congrArg Int.natAbs hag; simpa [Int.natAbs_mul] using this
    exact Nat.eq_div_of_mul_eq_left hg_pos.ne' h1
  have hcop : Nat.Coprime a.natAbs q := by
    rw [hanat]; exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hqg; omega
  have hq_le : q ≤ Q := (Nat.div_le_self q₀ g).trans hq₀_le
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hscale : (g : ℝ) * |(q : ℝ) * θ - (a : ℝ)| = |(q₀ : ℝ) * θ - (a₀ : ℝ)| := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < (g : ℝ)), ← abs_mul]
    congr 1
    have hqR : (g : ℝ) * (q : ℝ) = (q₀ : ℝ) := by exact_mod_cast (mul_comm g q ▸ hqg)
    have haR : (g : ℝ) * (a : ℝ) = (a₀ : ℝ) := by exact_mod_cast (mul_comm (g : ℤ) a ▸ hag)
    rw [← hqR, ← haR]; ring
  refine ⟨q, a, hq_pos, hq_le, hcop, ?_⟩
  have h1 : |(q : ℝ) * θ - (a : ℝ)| ≤ |(q₀ : ℝ) * θ - (a₀ : ℝ)| := by
    nlinarith [abs_nonneg ((q : ℝ) * θ - (a : ℝ))]
  exact h1.trans hbound₀

/-- Simultaneous Bohr step existence via pigeonhole on `[0, 1)^{|S|}`. -/
theorem exists_bohr_step {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (d : ZMod P)
    {r : ℝ} (hr₀ : 0 < r) (hr₂ : r ≤ 2) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (2 / r) ^ S.card ∧ (q : ZMod P) * d ∈ BohrSet S r := by
  by_cases hr1 : 1 / 2 ≤ r
  · refine ⟨1, le_rfl, one_le_pow₀ ((one_le_div hr₀).mpr hr₂), ?_⟩
    rw [bohrSet_eq_univ_of_half_le S hr1]; exact Finset.mem_univ _
  · push Not at hr1
    set K : ℕ := ⌈1 / r⌉₊
    have h1r : (1 : ℝ) ≤ 1 / r := (one_le_div hr₀).mpr (by linarith)
    have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 => by
      have := Nat.le_ceil (1 / r); rw [show ⌈1 / r⌉₊ = 0 from h0, Nat.cast_zero] at this; linarith
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hinv_le : 1 / (K : ℝ) ≤ r := by
      rw [div_le_iff₀ hKR]; linarith [(div_le_iff₀ hr₀).mp (Nat.le_ceil (1 / r))]
    have hK_le : (K : ℝ) ≤ 2 / r := by
      have hlt : (K : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 / r = 1 / r + 1 / r := by ring
      linarith
    have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
    let bucket : Fin (K ^ S.card + 1) → (S → Fin K) := fun k ξ =>
      ⟨⌊(K : ℝ) * (((ξ.1 * ((k.val : ZMod P) * d)).val : ℝ) / (P : ℝ))⌋₊,
        Nat.floor_lt (by positivity) |>.mpr
          (by
            have hlt : (((ξ.1 * ((k.val : ZMod P) * d)).val : ℝ) / (P : ℝ)) < 1 :=
              (div_lt_one hPR).mpr (by exact_mod_cast ZMod.val_lt _)
            nlinarith)⟩
    have hcard : Fintype.card (S → Fin K) < Fintype.card (Fin (K ^ S.card + 1)) := by
      simp [Fintype.card_pi]
    obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
    have hord : ∃ u v : Fin (K ^ S.card + 1), u.val < v.val ∧ bucket u = bucket v := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact ⟨i, j, h, hEq⟩
      · exact ⟨j, i, h, hEq.symm⟩
    obtain ⟨u, v, huv, hbuv⟩ := hord
    set q : ℕ := v.val - u.val
    have hq_pos : 1 ≤ q := by omega
    have hq_le : q ≤ K ^ S.card := by have := v.isLt; omega
    have hqR_le : (q : ℝ) ≤ (2 / r) ^ S.card :=
      (by exact_mod_cast hq_le : (q : ℝ) ≤ (K : ℝ) ^ S.card).trans
        (pow_le_pow_left₀ hKR.le hK_le S.card)
    refine ⟨q, hq_pos, hqR_le, mem_bohrSet.mpr fun ξ hξ => ?_⟩
    have hfl : ⌊(K : ℝ) * (((ξ * ((u.val : ZMod P) * d)).val : ℝ) / (P : ℝ))⌋₊ =
        ⌊(K : ℝ) * (((ξ * ((v.val : ZMod P) * d)).val : ℝ) / (P : ℝ))⌋₊ :=
      congrArg Fin.val (congrFun hbuv ⟨ξ, hξ⟩)
    set xu : ℝ := ((ξ * ((u.val : ZMod P) * d)).val : ℝ) / (P : ℝ)
    set xv : ℝ := ((ξ * ((v.val : ZMod P) * d)).val : ℝ) / (P : ℝ)
    have hu1 := Nat.floor_le (by dsimp [xu]; positivity : 0 ≤ (K : ℝ) * xu)
    have hu2 := Nat.lt_floor_add_one ((K : ℝ) * xu)
    have hv1 := Nat.floor_le (by dsimp [xv]; positivity : 0 ≤ (K : ℝ) * xv)
    have hv2 := Nat.lt_floor_add_one ((K : ℝ) * xv)
    rw [hfl] at hu1 hu2
    have habs : |xv - xu| ≤ 1 / (K : ℝ) := by
      rw [le_div_iff₀ hKR, mul_comm, ← abs_of_pos hKR, ← abs_mul, mul_sub, abs_le]
      constructor <;> linarith
    have hsub : ξ * ((q : ZMod P) * d) =
        ξ * ((v.val : ZMod P) * d) - ξ * ((u.val : ZMod P) * d) := by
      rw [Nat.cast_sub huv.le]; ring
    obtain ⟨t, ht⟩ := zmod_val_sub_div_sub P (ξ * ((v.val : ZMod P) * d))
      (ξ * ((u.val : ZMod P) * d))
    rw [hsub, ht, torusDist_add_int]
    exact (torusDist_le_abs _).trans (habs.trans hinv_le)

/-! ## Quadratic Weyl Differencing and Reciprocal-Square Sums -/

lemma weyl_diff_quad_Icc (M : ℕ) (α β : ℝ) :
    ‖∑ m ∈ Icc 1 M, eR (α * (m : ℝ) ^ 2 + β * (m : ℝ))‖ ^ 2 ≤
      (M : ℝ) + 2 * ∑ h ∈ Icc 1 M, weylLinearBound (M : ℝ) (2 * α * (h : ℝ)) := by
  set S : ℂ := ∑ m ∈ Icc 1 M, eR (α * (m : ℝ) ^ 2 + β * (m : ℝ))
  let g : ℕ → ℕ → ℂ := fun m₁ m₂ =>
    eR (α * ((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2) + β * ((m₁ : ℝ) - (m₂ : ℝ)))
  have hsqC : ((‖S‖ ^ 2 : ℝ) : ℂ) = ∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ Icc 1 M, g m₁ m₂ := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [S, map_sum, star_eR]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    dsimp only [g]; rw [← eR_add]; congr 1; ring
  have hsplit : ∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ Icc 1 M, g m₁ m₂ =
      (∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ (Icc 1 M).filter (fun m₂ => m₁ = m₂), g m₁ m₂) +
      ((∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ (Icc 1 M).filter (fun m₂ => m₂ < m₁), g m₁ m₂) +
      (∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ (Icc 1 M).filter (fun m₂ => m₁ < m₂), g m₁ m₂)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 M) (fun m₂ => m₁ = m₂)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((Icc 1 M).filter (fun m₂ => ¬ m₁ = m₂))
      (fun m₂ => m₂ < m₁)]
    congr 1 <;> refine Finset.sum_congr (by ext m₂; simp; omega) fun _ _ => rfl
  have hdiag : ∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ (Icc 1 M).filter (fun m₂ => m₁ = m₂), g m₁ m₂ = (M : ℂ) := by
    calc ∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ (Icc 1 M).filter (fun m₂ => m₁ = m₂), g m₁ m₂
        = ∑ _m₁ ∈ Icc 1 M, (1 : ℂ) := Finset.sum_congr rfl fun m₁ hm₁ => by
          rw [Finset.sum_eq_single m₁ (fun m₂ hm₂ hne => (hne (Finset.mem_filter.mp hm₂).2.symm).elim)
            (fun h => (h (Finset.mem_filter.mpr ⟨hm₁, rfl⟩)).elim)]
          simp [g, eR_zero]
      _ = (M : ℂ) := by simp
  have hlt_eq : ∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ (Icc 1 M).filter (fun m₂ => m₁ < m₂), g m₁ m₂ =
      starRingEnd ℂ (∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ (Icc 1 M).filter (fun m₂ => m₂ < m₁), g m₁ m₂) := by
    rw [map_sum]; simp_rw [map_sum]
    trans ∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ Icc 1 M, if m₁ < m₂ then g m₁ m₂ else 0
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
    rw [Finset.sum_comm]
    trans ∑ m₂ ∈ Icc 1 M, ∑ m₁ ∈ Icc 1 M, if m₁ < m₂ then starRingEnd ℂ (g m₂ m₁) else 0
    · refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₁ _ => ?_
      split_ifs
      · simp only [g, star_eR]; congr 1; ring
      · rfl
    · exact Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
  have hgt_eq : ∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ (Icc 1 M).filter (fun m₂ => m₂ < m₁), g m₁ m₂ =
      ∑ h ∈ Icc 1 (M - 1),
        ∑ m ∈ Icc 1 (M - h),
          eR ((2 * α * (h : ℝ)) * (m : ℝ) + (α * (h : ℝ) ^ 2 + β * (h : ℝ))) := by
    have h1 : ∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ (Icc 1 M).filter (fun m₂ => m₂ < m₁), g m₁ m₂ =
        ∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun p => p.2 < p.1), g p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun m₁ _ => Finset.sum_filter _ _
    have h2 : ∑ h ∈ Icc 1 (M - 1), ∑ m ∈ Icc 1 (M - h),
          eR ((2 * α * (h : ℝ)) * (m : ℝ) + (α * (h : ℝ) ^ 2 + β * (h : ℝ))) =
        ∑ q ∈ ((Icc 1 (M - 1)) ×ˢ (Icc 1 M)).filter (fun q => q.2 ≤ M - q.1),
          eR ((2 * α * (q.1 : ℝ)) * (q.2 : ℝ) + (α * (q.1 : ℝ) ^ 2 + β * (q.1 : ℝ))) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext m; simp only [mem_Icc, Finset.mem_filter]; omega) fun _ _ => rfl
    rw [h1, h2]
    refine Finset.sum_bij (fun p _ => (p.1 - p.2, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_Icc] at hp ⊢; omega
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Prod.mk.injEq] at hEq
      simp only [Finset.mem_filter, Finset.mem_product, mem_Icc] at hp₁ hp₂
      exact Prod.ext (by omega) hEq.2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, mem_Icc] at hq
      exact ⟨(q.2 + q.1, q.2),
        by simp only [Finset.mem_filter, Finset.mem_product, mem_Icc]; omega,
        Prod.ext (by omega) rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_Icc] at hp
      dsimp only [g]; congr 1; rw [Nat.cast_sub hp.2.le]; ring
  set U : ℂ := ∑ m₁ ∈ Icc 1 M, ∑ m₂ ∈ (Icc 1 M).filter (fun m₂ => m₂ < m₁), g m₁ m₂
  have hnorm_sq : ‖S‖ ^ 2 ≤ (M : ℝ) + 2 * ‖U‖ := by
    have hnormC : ‖S‖ ^ 2 = ‖((‖S‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnormC, hsqC, hsplit, hdiag, hlt_eq]
    calc ‖(M : ℂ) + (U + starRingEnd ℂ U)‖
        ≤ ‖(M : ℂ)‖ + ‖U + starRingEnd ℂ U‖ := norm_add_le _ _
      _ ≤ ‖(M : ℂ)‖ + (‖U‖ + ‖starRingEnd ℂ U‖) := add_le_add le_rfl (norm_add_le _ _)
      _ = (M : ℝ) + 2 * ‖U‖ := by rw [Complex.norm_natCast, starRingEnd_apply, norm_star]; ring
  have hU_le : ‖U‖ ≤ ∑ h ∈ Icc 1 M, weylLinearBound (M : ℝ) (2 * α * (h : ℝ)) := by
    rw [hgt_eq]
    calc ‖∑ h ∈ Icc 1 (M - 1),
            ∑ m ∈ Icc 1 (M - h),
              eR ((2 * α * (h : ℝ)) * (m : ℝ) + (α * (h : ℝ) ^ 2 + β * (h : ℝ)))‖
        ≤ ∑ h ∈ Icc 1 (M - 1),
            ‖∑ m ∈ Icc 1 (M - h),
              eR ((2 * α * (h : ℝ)) * (m : ℝ) + (α * (h : ℝ) ^ 2 + β * (h : ℝ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h ∈ Icc 1 (M - 1), weylLinearBound (M : ℝ) (2 * α * (h : ℝ)) :=
          Finset.sum_le_sum fun h _ => (norm_sum_eR_linear_Icc_le 1 (M - h) _ _).trans
            (weylLinearBound_mono
              (by simp only [Nat.card_Icc]; exact_mod_cast (by omega : M - h + 1 - 1 ≤ M)) _)
      _ ≤ ∑ h ∈ Icc 1 M, weylLinearBound (M : ℝ) (2 * α * (h : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le M 1))
            (fun _ _ _ => weylLinearBound_nonneg (Nat.cast_nonneg M) _)
  linarith

lemma weyl_ndiv_sq_sum_le {M q : ℕ} (hq : 2 ≤ q) (hqM : q ≤ 4 * M)
    {a : ℤ} (hcop : Nat.Coprime a.natAbs q) {θ : ℝ}
    (happrox : |(q : ℝ) * θ - (a : ℝ)| ≤ 1 / (4 * (M : ℝ))) :
    ∑ h ∈ (Icc 1 M).filter (fun h => ¬ q ∣ h), weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2 ≤
      40 * (M : ℝ) ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let β : ℝ := θ - (a : ℝ) / (q : ℝ)
  have hqβ : (q : ℝ) * |β| ≤ 1 / (4 * (M : ℝ)) := by
    rw [← abs_of_pos hqR, ← abs_mul, show (q : ℝ) * β = (q : ℝ) * θ - (a : ℝ) by
      dsimp [β]; field_simp [hqR.ne']]
    exact happrox
  let zf : ℕ → ZMod q := fun r => (a : ZMod q) * (r : ZMod q)
  let g : ℕ → ℝ := fun r =>
    (4 / 9 : ℝ) * (q : ℝ) ^ 2 / ((min (zf r).val (q - (zf r).val) : ℕ) : ℝ) ^ 2
  have hterm : ∀ h ∈ Icc 1 M, ¬ q ∣ h →
      weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2 ≤ g (h % q) := by
    intro h hh hndiv
    set r : ℕ := h % q
    set k : ℕ := h / q
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => hndiv (Nat.dvd_of_mod_eq_zero h0)
    have hr_lt : r < q := Nat.mod_lt h (by omega)
    set z : ZMod q := zf r
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hdvd : (q : ℤ) ∣ a * (r : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [z, zf] using hz0
      have hdvdN : q ∣ a.natAbs * r := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd; simpa [Int.natAbs_mul] using this
      exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hdvdN)) hr_lt
    have hzv_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 => hz_ne ((ZMod.val_eq_zero z).mp h0)
    have hzv_lt : z.val < q := ZMod.val_lt z
    set j : ℕ := min z.val (q - z.val)
    have hj_pos : 1 ≤ j := by dsimp [j]; omega
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
    have htd_z : torusDist ((z.val : ℝ) / (q : ℝ)) = (j : ℝ) / (q : ℝ) := by
      by_cases h2 : 2 * z.val ≤ q
      · have hj_eq : j = z.val := min_eq_left (by omega)
        have h2R : (2 : ℝ) * (z.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
        rw [hj_eq, torusDist_of_nonneg_of_le_half (by positivity)
          ((div_le_iff₀ hqR).mpr (by linarith))]
      · have hj_eq : j = q - z.val := min_eq_right (by omega)
        have h2R : (q : ℝ) ≤ (2 : ℝ) * (z.val : ℝ) := by exact_mod_cast (by omega : q ≤ 2 * z.val)
        rw [hj_eq, torusDist_of_half_le_of_le_one
          ((le_div_iff₀ hqR).mpr (by linarith))
          ((div_le_one hqR).mpr (by exact_mod_cast hzv_lt.le)), Nat.cast_sub hzv_lt.le]
        field_simp [hqR.ne']
    have hmod_ar : ∃ t : ℤ, a * (r : ℤ) = (z.val : ℤ) + t * (q : ℤ) := by
      have hcong : ((a * (r : ℤ) - (z.val : ℤ) : ℤ) : ZMod q) = 0 := by
        push_cast; simp [z, zf]
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcong
      exact ⟨t, by linarith⟩
    obtain ⟨t, ht⟩ := hmod_ar
    have htd_ar : torusDist ((a : ℝ) * (r : ℝ) / (q : ℝ)) = (j : ℝ) / (q : ℝ) := by
      have heq : (a : ℝ) * (r : ℝ) / (q : ℝ) = (z.val : ℝ) / (q : ℝ) + (t : ℝ) := by
        have htR : (a : ℝ) * (r : ℝ) = (z.val : ℝ) + (t : ℝ) * (q : ℝ) := by exact_mod_cast ht
        field_simp [hqR.ne']; linarith
      rw [heq, torusDist_add_int, htd_z]
    have hh_eq : (h : ℝ) = (k : ℝ) * (q : ℝ) + (r : ℝ) := by
      have hdm : k * q + r = h := by dsimp [k, r]; rw [mul_comm]; exact Nat.div_add_mod h q
      exact_mod_cast hdm.symm
    have hθh : θ * (h : ℝ) = (a : ℝ) * (r : ℝ) / (q : ℝ) + ((h : ℝ) * β) + ((a * (k : ℤ) : ℤ) : ℝ) := by
      have hθ_eq : θ = (a : ℝ) / (q : ℝ) + β := by dsimp [β]; ring
      rw [hθ_eq, hh_eq]; push_cast; field_simp [hqR.ne']; ring
    have hhβ : |(h : ℝ) * β| ≤ 1 / (4 * (q : ℝ)) := by
      have hhM : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast (mem_Icc.mp hh).2
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
      have h1 : (q : ℝ) * ((h : ℝ) * |β|) ≤ (M : ℝ) * ((q : ℝ) * |β|) := by
        have := mul_le_mul_of_nonneg_right hhM (mul_nonneg hqR.le (abs_nonneg β)); linarith
      have h2 : (M : ℝ) * ((q : ℝ) * |β|) ≤ 1 / 4 := by
        calc (M : ℝ) * ((q : ℝ) * |β|) ≤ (M : ℝ) * (1 / (4 * (M : ℝ))) :=
              mul_le_mul_of_nonneg_left hqβ hMR.le
          _ = 1 / 4 := by field_simp [hMR.ne']
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (q : ℝ))]; linarith
    have htd_lb : (3 / 4 : ℝ) * ((j : ℝ) / (q : ℝ)) ≤ torusDist (θ * (h : ℝ)) := by
      have htri : torusDist ((a : ℝ) * (r : ℝ) / (q : ℝ)) ≤
          torusDist (θ * (h : ℝ)) + torusDist ((h : ℝ) * β) := by
        rw [show (a : ℝ) * (r : ℝ) / (q : ℝ) =
            (θ * (h : ℝ) - (h : ℝ) * β) - ((a * (k : ℤ) : ℤ) : ℝ) by linarith,
          torusDist_sub_int]
        exact torusDist_sub_le _ _
      rw [htd_ar] at htri
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
      have h1q : 1 / (4 * (q : ℝ)) ≤ (1 / 4 : ℝ) * ((j : ℝ) / (q : ℝ)) := by
        rw [show (1 / 4 : ℝ) * ((j : ℝ) / (q : ℝ)) = (j : ℝ) / (4 * (q : ℝ)) by ring]
        exact div_le_div_of_nonneg_right hj1 (by positivity)
      linarith [torusDist_le_abs ((h : ℝ) * β)]
    have htd_pos : 0 < torusDist (θ * (h : ℝ)) := lt_of_lt_of_le (by positivity) htd_lb
    have hwb := weylLinearBound_le_inv (M := (M : ℝ)) htd_pos
    have hinv : 1 / (2 * torusDist (θ * (h : ℝ))) ≤ (2 / 3 : ℝ) * (q : ℝ) / (j : ℝ) := by
      have h1 := one_div_le_one_div_of_le
        (by positivity : (0 : ℝ) < 2 * ((3 / 4 : ℝ) * ((j : ℝ) / (q : ℝ))))
        (by linarith : 2 * ((3 / 4 : ℝ) * ((j : ℝ) / (q : ℝ))) ≤ 2 * torusDist (θ * (h : ℝ)))
      exact h1.trans_eq (by field_simp [hqR.ne', hjR.ne']; ring)
    have hwb2 : weylLinearBound (M : ℝ) (θ * (h : ℝ)) ≤ (2 / 3 : ℝ) * (q : ℝ) / (j : ℝ) :=
      hwb.trans hinv
    dsimp only [g]
    calc weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2
        ≤ ((2 / 3 : ℝ) * (q : ℝ) / (j : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (weylLinearBound_nonneg hMR.le _) hwb2 2
      _ = (4 / 9 : ℝ) * (q : ℝ) ^ 2 / ((j : ℝ) ^ 2) := by ring
  have hblock : ∑ r ∈ Icc 1 (q - 1), g r ≤ 2 * (q : ℝ) ^ 2 := by
    have hzf_inj : Set.InjOn zf (Icc 1 (q - 1) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ hEq
      have h1 := mem_Icc.mp hr₁; have h2 := mem_Icc.mp hr₂
      have hsub : ((a * ((r₁ : ℤ) - (r₂ : ℤ)) : ℤ) : ZMod q) = 0 := by
        push_cast; dsimp [zf] at hEq; linear_combination hEq
      have hdvdN : q ∣ a.natAbs * ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub)
        simpa [Int.natAbs_mul] using this
      have hqr : q ∣ ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := hcop.symm.dvd_of_dvd_mul_left hdvdN
      have h0 : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs = 0 := by
        by_contra hne
        exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hqr) (by omega)
      omega
    have hzf_ne : ∀ r ∈ Icc 1 (q - 1), zf r ≠ 0 := by
      intro r hr hz0
      have h1 := mem_Icc.mp hr
      have hdvd : (q : ℤ) ∣ a * (r : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [zf] using hz0
      have hdvdN : q ∣ a.natAbs * r := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd; simpa [Int.natAbs_mul] using this
      exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hdvdN)) (by omega)
    set R1 := (Icc 1 (q - 1)).filter (fun r => 2 * (zf r).val ≤ q)
    set R2 := (Icc 1 (q - 1)).filter (fun r => ¬ 2 * (zf r).val ≤ q)
    have hRsplit : ∑ r ∈ Icc 1 (q - 1), g r = ∑ r ∈ R1, g r + ∑ r ∈ R2, g r :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hhalf : ∀ (T : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f (T : Set ℕ) →
        (∀ r ∈ T, f r ∈ Icc 1 (q / 2)) →
        (∀ r ∈ T, g r = (4 / 9 : ℝ) * (q : ℝ) ^ 2 * (1 / ((f r : ℝ) ^ 2))) →
        ∑ r ∈ T, g r ≤ (8 / 9 : ℝ) * (q : ℝ) ^ 2 := by
      intro T f hinj hmem heq
      calc ∑ r ∈ T, g r
          = ∑ r ∈ T, (4 / 9 : ℝ) * (q : ℝ) ^ 2 * (1 / ((f r : ℝ) ^ 2)) :=
            Finset.sum_congr rfl heq
        _ = (4 / 9 : ℝ) * (q : ℝ) ^ 2 * ∑ r ∈ T, 1 / ((f r : ℝ) ^ 2) := by rw [← Finset.mul_sum]
        _ = (4 / 9 : ℝ) * (q : ℝ) ^ 2 * ∑ j ∈ T.image f, 1 / ((j : ℝ) ^ 2) := by
            rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
        _ ≤ (4 / 9 : ℝ) * (q : ℝ) ^ 2 * ∑ j ∈ Icc 1 (q / 2), 1 / ((j : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj => by rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩; exact hmem r hr)
                (fun _ _ _ => by positivity)) (by positivity)
        _ ≤ (4 / 9 : ℝ) * (q : ℝ) ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two (q / 2)) (by positivity)
        _ = (8 / 9 : ℝ) * (q : ℝ) ^ 2 := by ring
    have hR1 : ∑ r ∈ R1, g r ≤ (8 / 9 : ℝ) * (q : ℝ) ^ 2 :=
      hhalf R1 (fun r => (zf r).val)
        (fun x hx y hy h => hzf_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
          (ZMod.val_injective q h))
        (fun r hr => mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 =>
          hzf_ne r (Finset.mem_filter.mp hr).1 ((ZMod.val_eq_zero _).mp h0),
          by have := (Finset.mem_filter.mp hr).2; omega⟩)
        (fun r hr => by
          have := (Finset.mem_filter.mp hr).2
          dsimp only [g]; rw [min_eq_left (by omega)]; ring)
    have hR2 : ∑ r ∈ R2, g r ≤ (8 / 9 : ℝ) * (q : ℝ) ^ 2 :=
      hhalf R2 (fun r => q - (zf r).val)
        (fun x hx y hy h => by
          dsimp only at h
          have h1 := ZMod.val_lt (zf x); have h2 := ZMod.val_lt (zf y)
          exact hzf_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
            (ZMod.val_injective q (by omega)))
        (fun r hr => by
          have h1 := (Finset.mem_filter.mp hr).2; have h2 := ZMod.val_lt (zf r)
          exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun r hr => by
          have h1 := (Finset.mem_filter.mp hr).2
          dsimp only [g]; rw [min_eq_right (by omega)]; ring)
    have hq2nn : (0 : ℝ) ≤ (q : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hsub : (Icc 1 M).filter (fun h => ¬ q ∣ h) ⊆
      ((Finset.range (M / q + 1)) ×ˢ Icc 1 (q - 1)).image (fun p => p.1 * q + p.2) := by
    intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hhI, hnd⟩
    refine Finset.mem_image.mpr ⟨(h / q, h % q), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hhI).2))
    · exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0),
        Nat.le_sub_one_of_lt (Nat.mod_lt h (by omega))⟩
    · dsimp only; rw [mul_comm]; exact Nat.div_add_mod h q
  have hsum_le : ∑ h ∈ (Icc 1 M).filter (fun h => ¬ q ∣ h),
      weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2 ≤
      ∑ k ∈ Finset.range (M / q + 1), ∑ r ∈ Icc 1 (q - 1), g r := by
    calc ∑ h ∈ (Icc 1 M).filter (fun h => ¬ q ∣ h), weylLinearBound (M : ℝ) (θ * (h : ℝ)) ^ 2
        ≤ ∑ h ∈ (Icc 1 M).filter (fun h => ¬ q ∣ h), g (h % q) :=
          Finset.sum_le_sum fun h hh =>
            hterm h (Finset.mem_filter.mp hh).1 (Finset.mem_filter.mp hh).2
      _ ≤ ∑ h ∈ ((Finset.range (M / q + 1)) ×ˢ Icc 1 (q - 1)).image (fun p => p.1 * q + p.2),
            g (h % q) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [g]; positivity)
      _ = ∑ p ∈ (Finset.range (M / q + 1)) ×ˢ Icc 1 (q - 1), g ((p.1 * q + p.2) % q) := by
          rw [Finset.sum_image]
          intro p₁ hp₁ p₂ hp₂ hEq
          dsimp only at hEq
          have h1 := mem_Icc.mp (Finset.mem_product.mp hp₁).2
          have h2 := mem_Icc.mp (Finset.mem_product.mp hp₂).2
          have hmod1 : (p₁.1 * q + p₁.2) % q = p₁.2 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hmod2 : (p₂.1 * q + p₂.2) % q = p₂.2 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hp2 : p₁.2 = p₂.2 := by rw [← hmod1, hEq, hmod2]
          have hp1 : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by omega)
          exact Prod.ext hp1 hp2
      _ = ∑ k ∈ Finset.range (M / q + 1), ∑ r ∈ Icc 1 (q - 1), g r := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r hr => ?_
          have h1 := mem_Icc.mp hr
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hcount : ∑ k ∈ Finset.range (M / q + 1), ∑ r ∈ Icc 1 (q - 1), g r ≤
      ((M / q + 1 : ℕ) : ℝ) * (2 * (q : ℝ) ^ 2) := by
    calc _ ≤ ∑ _k ∈ Finset.range (M / q + 1), (2 * (q : ℝ) ^ 2) :=
          Finset.sum_le_sum fun _ _ => hblock
      _ = ((M / q + 1 : ℕ) : ℝ) * (2 * (q : ℝ) ^ 2) := by simp
  have hdiv_le : ((M / q : ℕ) : ℝ) * (q : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self M q
  have hqM_R : (q : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hqM
  calc _ ≤ ((M / q + 1 : ℕ) : ℝ) * (2 * (q : ℝ) ^ 2) := hsum_le.trans hcount
    _ = 2 * (((M / q : ℕ) : ℝ) * (q : ℝ) + (q : ℝ)) * (q : ℝ) := by push_cast; ring
    _ ≤ 2 * ((M : ℝ) + 4 * (M : ℝ)) * (4 * (M : ℝ)) := by nlinarith
    _ = 40 * (M : ℝ) ^ 2 := by ring

end

end MrtTt2018
