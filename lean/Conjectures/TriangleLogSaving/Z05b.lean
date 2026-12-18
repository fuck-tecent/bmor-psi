import Mathlib

namespace Conjectures.TriangleLogSaving.Z05bAux

lemma harmonic_le_one_add_log (L : ℕ) (hL : 1 ≤ L) :
    (∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (L : ℝ) := by
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ j =>
      have hk1 : 1 ≤ j + 1 := Nat.succ_pos j
      have hsplit : Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hk1
      have hstep : (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ≤ Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
        have hdiv_pos : 0 < ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) := div_pos hpos2 hpos1
        have hlog := Real.one_sub_inv_le_log_of_pos hdiv_pos
        rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
        have halg : 1 - (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / ((j + 2 : ℕ) : ℝ) := by
          push_cast
          field_simp [hpos1.ne', hpos2.ne']
          ring
        linarith
      linarith

lemma inv_sq_tail_sum (L K : ℕ) (hL : 1 ≤ L) :
    (∑ m ∈ Finset.Icc (L + 1) K, (4 : ℝ) / ((m : ℝ) ^ 2)) ≤ 4 / (L : ℝ) := by
  have hterm : ∀ m ∈ Finset.Icc (L + 1) K,
      (4 : ℝ) / ((m : ℝ) ^ 2) ≤ 4 / ((m - 1 : ℕ) : ℝ) - 4 / (m : ℝ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      positivity
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hcast]
    rw [div_sub_div _ _ (by linarith) hm_pos.ne']
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  have hle := Finset.sum_le_sum hterm
  have htele : ∀ N : ℕ, (∑ m ∈ Finset.Icc (L + 1) N, (4 / ((m - 1 : ℕ) : ℝ) - 4 / (m : ℝ))) ≤ 4 / (L : ℝ) := by
    intro N
    induction N with
    | zero =>
      have : Finset.Icc (L + 1) 0 = ∅ := by ext m; simp
      rw [this, Finset.sum_empty]
      positivity
    | succ r ihr =>
      by_cases hr : r + 1 < L + 1
      · have : Finset.Icc (L + 1) (r + 1) = ∅ := by ext m; simp; omega
        rw [this, Finset.sum_empty]
        positivity
      · push Not at hr
        by_cases heq : r + 1 = L + 1
        · rw [heq, Finset.Icc_self, Finset.sum_singleton]
          simp only [Nat.add_sub_cancel]
          have hpos : (0 : ℝ) < 4 / ((L + 1 : ℕ) : ℝ) := by positivity
          linarith
        · have hlt : L + 1 ≤ r := by omega
          have hsplit : Finset.Icc (L + 1) (r + 1) = insert (r + 1) (Finset.Icc (L + 1) r) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hsum_exact : ∀ M : ℕ, L + 1 ≤ M →
              (∑ m ∈ Finset.Icc (L + 1) M, (4 / ((m - 1 : ℕ) : ℝ) - 4 / (m : ℝ))) =
              4 / (L : ℝ) - 4 / (M : ℝ) := by
            intro M hM
            induction M with
            | zero => omega
            | succ q ihq =>
              by_cases hq : q + 1 = L + 1
              · rw [hq, Finset.Icc_self, Finset.sum_singleton]
                simp only [Nat.add_sub_cancel]
              · have hqL : L + 1 ≤ q := by omega
                have hsp : Finset.Icc (L + 1) (q + 1) = insert (q + 1) (Finset.Icc (L + 1) q) := by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsp, Finset.sum_insert (by simp), ihq hqL]
                simp only [Nat.add_sub_cancel]
                ring
          rw [hsum_exact (r + 1) hr]
          have hpos : (0 : ℝ) < 4 / ((r + 1 : ℕ) : ℝ) := by positivity
          linarith
  exact hle.trans (htele K)

lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have h := Real.log_two_gt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

end Conjectures.TriangleLogSaving.Z05bAux

theorem Conjectures.TriangleLogSaving.Z05b : (∀ (l A : ℝ) (n : ℕ) (γ : Fin n → ℝ) (φ : ℝ → ℝ) (a : Fin n → ℂ),
  2 ≤ l → 0 ≤ A →
  (∀ u : ℝ,
    ((Finset.univ.filter (fun j : Fin n => u ≤ γ j ∧ γ j < u + 1)).card : ℝ) ≤ A) →
  (∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1) →
  (∀ x y : ℝ, |φ x - φ y| ≤ min (1 : ℝ) (8 * |x - y| / l)) →
  (∀ j : Fin n, ‖a j‖ ≤ 1) →
  let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
  let M : ℝ := ((Finset.univ.filter (fun j : Fin n => φ (γ j) ≠ 0)).card : ℝ)
  (∀ j : Fin n,
    (∑ k : Fin n, min (1 : ℝ) (8 * |γ j - γ k| / l) * w (γ j - γ k))
      ≤ 300 * A * Real.log (2 * l) / l) ∧
  ‖∑ j : Fin n, ∑ k : Fin n,
      ((φ (γ j) * (φ (γ j) - φ (γ k)) : ℝ) : ℂ) *
        a j * starRingEnd ℂ (a k) * (w (γ j - γ k) : ℂ)‖
    ≤ 300 * M * A * Real.log (2 * l) / l) := by
  intro l A n γ φ a hl hA hdens hφ01 hφlip ha w M
  have hl_pos : 0 < l := by linarith
  have hpart1 : ∀ j : Fin n,
      (∑ k : Fin n, min (1 : ℝ) (8 * |γ j - γ k| / l) * w (γ j - γ k))
        ≤ 300 * A * Real.log (2 * l) / l := by
    intro j
    let L : ℕ := ⌊l⌋₊
    have hL2 : 2 ≤ L := (Nat.le_floor_iff hl_pos.le).mpr (by exact_mod_cast hl)
    have hL1 : 1 ≤ L := by omega
    have hL_le : (L : ℝ) ≤ l := Nat.floor_le hl_pos.le
    have hl_lt : l < (L : ℝ) + 1 := Nat.lt_floor_add_one l
    let zfun : Fin n → ℤ := fun k => ⌊γ k - γ j⌋
    let Zset : Finset ℤ := Finset.univ.image zfun
    let K : ℕ := max L (Zset.sup (fun z => z.natAbs) + 1)
    let bound : ℤ → ℝ := fun z =>
      if z = 0 ∨ z = -1 then 8 / l
      else
        let m : ℕ := if 0 ≤ z then z.toNat else (-z - 1).toNat
        if m ≤ L then 32 / (l * (m : ℝ)) else 4 / ((m : ℝ) ^ 2)
    have hbound_nn : ∀ z : ℤ, 0 ≤ bound z := by
      intro z
      dsimp only [bound]
      split_ifs <;> positivity
    have hpt : ∀ k : Fin n,
        min (1 : ℝ) (8 * |γ j - γ k| / l) * w (γ j - γ k) ≤ bound (zfun k) := by
      intro k
      let z := zfun k
      have hz_le : (z : ℝ) ≤ γ k - γ j := Int.floor_le (γ k - γ j)
      have hz_lt : γ k - γ j < (z : ℝ) + 1 := Int.lt_floor_add_one (γ k - γ j)
      have hw_le1 : w (γ j - γ k) ≤ 1 := by
        dsimp only [w]
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg (γ j - γ k)]
      have hw_nn : 0 ≤ w (γ j - γ k) := by dsimp only [w]; positivity
      by_cases h01 : z = 0 ∨ z = -1
      · have hbd : bound z = 8 / l := by simp only [bound, h01, ite_true]
        rw [hbd]
        have habs1 : |γ j - γ k| ≤ 1 := by
          rcases h01 with h0 | h0
          · rw [h0] at hz_le hz_lt
            simp only [Int.cast_zero, zero_add] at hz_le hz_lt
            rw [abs_le]; constructor <;> linarith
          · rw [h0] at hz_le hz_lt
            simp only [Int.cast_neg, Int.cast_one, neg_add_cancel] at hz_le hz_lt
            rw [abs_le]; constructor <;> linarith
        calc min (1 : ℝ) (8 * |γ j - γ k| / l) * w (γ j - γ k)
            ≤ (8 * |γ j - γ k| / l) * 1 :=
              mul_le_mul (min_le_right _ _) hw_le1 hw_nn (by positivity)
          _ = 8 * |γ j - γ k| / l := mul_one _
          _ ≤ 8 * 1 / l := div_le_div_of_nonneg_right (by linarith) hl_pos.le
          _ = 8 / l := by ring
      · let m : ℕ := if 0 ≤ z then z.toNat else (-z - 1).toNat
        have hm1 : 1 ≤ m := by
          dsimp only [m]
          split_ifs with hnn <;> omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd_ge_m : (m : ℝ) ≤ |γ j - γ k| := by
          dsimp only [m]
          split_ifs with hnn
          · have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
            rw [hcast]
            have : 0 ≤ γ k - γ j := by
              have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hnn
              linarith
            rw [abs_sub_comm, abs_of_nonneg this]
            exact hz_le
          · have hneg : z ≤ -2 := by omega
            have hcast : ((-z - 1).toNat : ℝ) = -(z : ℝ) - 1 := by
              have : 0 ≤ -z - 1 := by omega
              have h1 : ((-z - 1).toNat : ℤ) = -z - 1 := Int.toNat_of_nonneg this
              exact_mod_cast h1
            rw [hcast]
            have : 0 ≤ γ j - γ k := by
              have : (z : ℝ) ≤ -2 := by exact_mod_cast hneg
              linarith
            rw [abs_of_nonneg this]
            linarith
        have hbd : bound z = if m ≤ L then 32 / (l * (m : ℝ)) else 4 / ((m : ℝ) ^ 2) := by
          simp only [bound, m, h01, ite_false]
        rw [hbd]
        split_ifs with hmL
        · have hd_pos : 0 < |γ j - γ k| := lt_of_lt_of_le hm_pos hd_ge_m
          have h1 : min (1 : ℝ) (8 * |γ j - γ k| / l) * w (γ j - γ k) ≤
              (8 * |γ j - γ k| / l) * w (γ j - γ k) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hw_nn
          have h2 : (8 * |γ j - γ k| / l) * w (γ j - γ k) ≤ 32 / (l * |γ j - γ k|) := by
            dsimp only [w]
            have hsq : |γ j - γ k| ^ 2 = (γ j - γ k) ^ 2 := sq_abs _
            have hden : |γ j - γ k| ^ 2 ≤ 4 + (γ j - γ k) ^ 2 := by linarith
            rw [show (8 * |γ j - γ k| / l) * (4 / (4 + (γ j - γ k) ^ 2)) =
                (32 * |γ j - γ k|) / (l * (4 + (γ j - γ k) ^ 2)) by
                have hposd : 0 < 4 + (γ j - γ k) ^ 2 := by positivity
                field_simp [hl_pos.ne', hposd.ne']; ring]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have h3 : 32 / (l * |γ j - γ k|) ≤ 32 / (l * (m : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hd_ge_m hl_pos.le)
          exact h1.trans (h2.trans h3)
        · have h1 : min (1 : ℝ) (8 * |γ j - γ k| / l) * w (γ j - γ k) ≤ 1 * w (γ j - γ k) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hw_nn
          have h2 : w (γ j - γ k) ≤ 4 / ((m : ℝ) ^ 2) := by
            dsimp only [w]
            have hsq : (m : ℝ) ^ 2 ≤ (γ j - γ k) ^ 2 := by
              rw [← sq_abs (γ j - γ k)]
              nlinarith [abs_nonneg (γ j - γ k)]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          linarith
    have hgroup : (∑ k : Fin n, min (1 : ℝ) (8 * |γ j - γ k| / l) * w (γ j - γ k)) ≤
        ∑ z ∈ Zset, A * bound z := by
      have h1 : (∑ k : Fin n, min (1 : ℝ) (8 * |γ j - γ k| / l) * w (γ j - γ k)) ≤
          ∑ k : Fin n, bound (zfun k) := Finset.sum_le_sum fun k _ => hpt k
      have h2 : (∑ k : Fin n, bound (zfun k)) =
          ∑ z ∈ Zset, ∑ k ∈ Finset.univ.filter (fun k => zfun k = z), bound (zfun k) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_image_of_mem zfun (Finset.mem_univ k)) _
      rw [h2] at h1
      refine h1.trans (Finset.sum_le_sum fun z _ => ?_)
      have hconst : (∑ k ∈ Finset.univ.filter (fun k => zfun k = z), bound (zfun k)) =
          ((Finset.univ.filter (fun k => zfun k = z)).card : ℝ) * bound z := by
        rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]),
            Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have hcard : ((Finset.univ.filter (fun k => zfun k = z)).card : ℝ) ≤ A := by
        have hsub : Finset.univ.filter (fun k => zfun k = z) ⊆
            Finset.univ.filter (fun k => γ j + (z : ℝ) ≤ γ k ∧ γ k < γ j + (z : ℝ) + 1) := by
          intro k hk
          rw [Finset.mem_filter] at hk ⊢
          refine ⟨Finset.mem_univ k, ?_⟩
          have hfl : ⌊γ k - γ j⌋ = z := hk.2
          have hle := Int.floor_le (γ k - γ j)
          have hlt := Int.lt_floor_add_one (γ k - γ j)
          rw [hfl] at hle hlt
          exact ⟨by linarith, by linarith⟩
        have hle_c : ((Finset.univ.filter (fun k => zfun k = z)).card : ℝ) ≤
            ((Finset.univ.filter (fun k => γ j + (z : ℝ) ≤ γ k ∧ γ k < γ j + (z : ℝ) + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        exact hle_c.trans (hdens (γ j + (z : ℝ)))
      exact mul_le_mul_of_nonneg_right hcard (hbound_nn z)
    have hZsub : Zset ⊆ Finset.Icc (-(K : ℤ) - 1) (K : ℤ) := by
      intro z hz
      rw [Finset.mem_Icc]
      have hleK : z.natAbs ≤ K := by
        have hsup : z.natAbs ≤ Zset.sup (fun y => y.natAbs) := Finset.le_sup (f := fun y : ℤ => y.natAbs) hz
        dsimp only [K]
        omega
      omega
    have hsum_Z : (∑ z ∈ Zset, A * bound z) ≤ A * ∑ z ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), bound z := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hZsub fun z _ _ => mul_nonneg hA (hbound_nn z)
    have hpair : (∑ z ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), bound z) =
        2 * (8 / l) + 2 * (∑ m ∈ Finset.Icc 1 L, 32 / (l * (m : ℝ))) +
        2 * (∑ m ∈ Finset.Icc (L + 1) K, 4 / ((m : ℝ) ^ 2)) := by
      have hpos_neg : (∑ z ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), bound z) =
          (∑ m ∈ Finset.Icc 0 K, bound (m : ℤ)) +
          (∑ m ∈ Finset.Icc 0 K, bound (-(m : ℤ) - 1)) := by
        have hdisj : Disjoint (Finset.Icc (0 : ℤ) (K : ℤ)) (Finset.Icc (-(K : ℤ) - 1) (-1 : ℤ)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
        have hunion : Finset.Icc (-(K : ℤ) - 1) (K : ℤ) =
            Finset.Icc (0 : ℤ) (K : ℤ) ∪ Finset.Icc (-(K : ℤ) - 1) (-1 : ℤ) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        · symm
          refine Finset.sum_nbij (fun m : ℕ => (m : ℤ)) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
          · intro a _ b _ h; dsimp only at h; omega
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_Icc] at hx
            refine ⟨x.toNat, ?_, by dsimp only; omega⟩
            rw [Finset.mem_coe, Finset.mem_Icc]; omega
          · intro m _; rfl
        · symm
          refine Finset.sum_nbij (fun m : ℕ => -(m : ℤ) - 1) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
          · intro a _ b _ h; dsimp only at h; omega
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_Icc] at hx
            refine ⟨(-x - 1).toNat, ?_, by dsimp only; omega⟩
            rw [Finset.mem_coe, Finset.mem_Icc]; omega
          · intro m _; rfl
      have hsym : ∀ m : ℕ, bound (-(m : ℤ) - 1) = bound (m : ℤ) := by
        intro m
        cases m with
        | zero => simp [bound]
        | succ r =>
          have h1 : ¬ ((r + 1 : ℕ) : ℤ) = 0 ∧ ¬ ((r + 1 : ℕ) : ℤ) = -1 := by omega
          have h2 : ¬ (-((r + 1 : ℕ) : ℤ) - 1) = 0 ∧ ¬ (-((r + 1 : ℕ) : ℤ) - 1) = -1 := by omega
          have h3 : (0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by omega
          have h4 : ¬ (0 : ℤ) ≤ -((r + 1 : ℕ) : ℤ) - 1 := by omega
          have h5 : (-(-((r + 1 : ℕ) : ℤ) - 1) - 1).toNat = r + 1 := by omega
          have h6 : (((r + 1 : ℕ) : ℤ)).toNat = r + 1 := by omega
          simp only [bound, h1.1, h1.2, h2.1, h2.2, or_self, ite_false, h3, h4, ite_true, h5, h6]
      rw [hpos_neg, Finset.sum_congr rfl (fun m _ => hsym m)]
      have hLK : L ≤ K := le_max_left _ _
      have h0split : Finset.Icc 0 K = insert 0 (Finset.Icc 1 K) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1split : Finset.Icc 1 K = Finset.Icc 1 L ∪ Finset.Icc (L + 1) K := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj1 : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) K) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2; rw [Finset.mem_Icc] at hm1 hm2; omega
      have hb0 : bound (0 : ℤ) = 8 / l := by simp [bound]
      have hb_lo : ∀ m ∈ Finset.Icc 1 L, bound (m : ℤ) = 32 / (l * (m : ℝ)) := by
        intro m hm; rw [Finset.mem_Icc] at hm
        have h1 : ¬ ((m : ℤ) = 0 ∨ (m : ℤ) = -1) := by omega
        have h2 : (0 : ℤ) ≤ (m : ℤ) := by omega
        have h3 : ((m : ℤ)).toNat = m := Int.toNat_natCast m
        simp only [bound, h1, ite_false, h2, ite_true, h3, hm.2]
      have hb_hi : ∀ m ∈ Finset.Icc (L + 1) K, bound (m : ℤ) = 4 / ((m : ℝ) ^ 2) := by
        intro m hm; rw [Finset.mem_Icc] at hm
        have h1 : ¬ ((m : ℤ) = 0 ∨ (m : ℤ) = -1) := by omega
        have h2 : (0 : ℤ) ≤ (m : ℤ) := by omega
        have h3 : ((m : ℤ)).toNat = m := Int.toNat_natCast m
        have h4 : ¬ m ≤ L := by omega
        simp only [bound, h1, ite_false, h2, ite_true, h3, h4]
      rw [h0split, Finset.sum_insert (by simp), Nat.cast_zero, hb0, h1split, Finset.sum_union hdisj1,
          Finset.sum_congr rfl hb_lo, Finset.sum_congr rfl hb_hi]
      ring
    have hharm_part : (∑ m ∈ Finset.Icc 1 L, 32 / (l * (m : ℝ))) ≤ (32 / l) * (1 + Real.log (L : ℝ)) := by
      have heq : (∑ m ∈ Finset.Icc 1 L, 32 / (l * (m : ℝ))) =
          (32 / l) * ∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (Conjectures.TriangleLogSaving.Z05bAux.harmonic_le_one_add_log L hL1) (by positivity)
    have htail_part : (∑ m ∈ Finset.Icc (L + 1) K, 4 / ((m : ℝ) ^ 2)) ≤ 6 / l := by
      have h1 := Conjectures.TriangleLogSaving.Z05bAux.inv_sq_tail_sum L K hL1
      have h2 : 4 / (L : ℝ) ≤ 6 / l := by
        have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
        have hL2r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
        rw [div_le_div_iff₀ hL_pos hl_pos]
        linarith
      exact h1.trans h2
    have hlogL : Real.log (L : ℝ) ≤ Real.log (2 * l) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_gt1 : (1 : ℝ) < Real.log (2 * l) :=
      lt_of_lt_of_le Conjectures.TriangleLogSaving.Z05bAux.log_four_gt_one
        (Real.log_le_log (by norm_num) (by linarith))
    have hsum_num : (∑ z ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), bound z) ≤ 300 * Real.log (2 * l) / l := by
      rw [hpair]
      have hstep : 2 * (8 / l) + 2 * (∑ m ∈ Finset.Icc 1 L, 32 / (l * (m : ℝ))) +
          2 * (∑ m ∈ Finset.Icc (L + 1) K, 4 / ((m : ℝ) ^ 2)) ≤
          2 * (8 / l) + 2 * ((32 / l) * (1 + Real.log (2 * l))) + 2 * (6 / l) := by
        have hlog1 : (32 / l) * (1 + Real.log (L : ℝ)) ≤ (32 / l) * (1 + Real.log (2 * l)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hfinal : 2 * (8 / l) + 2 * ((32 / l) * (1 + Real.log (2 * l))) + 2 * (6 / l) ≤
          300 * Real.log (2 * l) / l := by
        rw [show 2 * (8 / l) + 2 * ((32 / l) * (1 + Real.log (2 * l))) + 2 * (6 / l) =
            (92 + 64 * Real.log (2 * l)) / l by ring]
        exact div_le_div_of_nonneg_right (by linarith) hl_pos.le
      exact hstep.trans hfinal
    calc (∑ k : Fin n, min (1 : ℝ) (8 * |γ j - γ k| / l) * w (γ j - γ k))
        ≤ ∑ z ∈ Zset, A * bound z := hgroup
      _ ≤ A * ∑ z ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), bound z := hsum_Z
      _ ≤ A * (300 * Real.log (2 * l) / l) := mul_le_mul_of_nonneg_left hsum_num hA
      _ = 300 * A * Real.log (2 * l) / l := by ring
  have hpart2 : ‖∑ j : Fin n, ∑ k : Fin n,
      ((φ (γ j) * (φ (γ j) - φ (γ k)) : ℝ) : ℂ) *
        a j * starRingEnd ℂ (a k) * (w (γ j - γ k) : ℂ)‖
      ≤ 300 * M * A * Real.log (2 * l) / l := by
    let S := Finset.univ.filter (fun j : Fin n => φ (γ j) ≠ 0)
    have hfilter_eq : (∑ j : Fin n, ∑ k : Fin n,
        ((φ (γ j) * (φ (γ j) - φ (γ k)) : ℝ) : ℂ) *
          a j * starRingEnd ℂ (a k) * (w (γ j - γ k) : ℂ)) =
        ∑ j ∈ S, ∑ k : Fin n,
          ((φ (γ j) * (φ (γ j) - φ (γ k)) : ℝ) : ℂ) *
            a j * starRingEnd ℂ (a k) * (w (γ j - γ k) : ℂ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      rw [Finset.mem_filter] at hj
      have h0 : φ (γ j) = 0 := by
        by_contra hne; exact hj ⟨Finset.mem_univ j, hne⟩
      simp [h0]
    rw [hfilter_eq]
    have htri : ‖∑ j ∈ S, ∑ k : Fin n,
        ((φ (γ j) * (φ (γ j) - φ (γ k)) : ℝ) : ℂ) *
          a j * starRingEnd ℂ (a k) * (w (γ j - γ k) : ℂ)‖ ≤
        ∑ j ∈ S, (300 * A * Real.log (2 * l) / l) := by
      refine (norm_sum_le S _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (norm_sum_le Finset.univ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => ?_).trans (hpart1 j)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_conj,
          Real.norm_eq_abs, Real.norm_of_nonneg (by dsimp only [w]; positivity : 0 ≤ w (γ j - γ k)),
          abs_mul, abs_of_nonneg (hφ01 (γ j)).1]
      have h1 : φ (γ j) * |φ (γ j) - φ (γ k)| ≤ min (1 : ℝ) (8 * |γ j - γ k| / l) := by
        calc φ (γ j) * |φ (γ j) - φ (γ k)| ≤ 1 * |φ (γ j) - φ (γ k)| :=
              mul_le_mul_of_nonneg_right (hφ01 (γ j)).2 (abs_nonneg _)
          _ = |φ (γ j) - φ (γ k)| := one_mul _
          _ ≤ min (1 : ℝ) (8 * |γ j - γ k| / l) := hφlip (γ j) (γ k)
      have ha1 : ‖a j‖ * ‖a k‖ ≤ 1 := by
        have := mul_le_mul (ha j) (ha k) (norm_nonneg _) (by norm_num)
        linarith
      have hmin_nn : 0 ≤ min (1 : ℝ) (8 * |γ j - γ k| / l) :=
        le_min (by norm_num) (by positivity)
      have h2 : (φ (γ j) * |φ (γ j) - φ (γ k)|) * ‖a j‖ * ‖a k‖ ≤
          min (1 : ℝ) (8 * |γ j - γ k| / l) := by
        rw [mul_assoc]
        calc (φ (γ j) * |φ (γ j) - φ (γ k)|) * (‖a j‖ * ‖a k‖)
            ≤ min (1 : ℝ) (8 * |γ j - γ k| / l) * 1 :=
              mul_le_mul h1 ha1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hmin_nn
          _ = min (1 : ℝ) (8 * |γ j - γ k| / l) := mul_one _
      exact mul_le_mul_of_nonneg_right h2 (by dsimp only [w]; positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at htri
    calc _ ≤ (S.card : ℝ) * (300 * A * Real.log (2 * l) / l) := htri
      _ = 300 * M * A * Real.log (2 * l) / l := by dsimp only [M, S]; ring
  exact ⟨hpart1, hpart2⟩
