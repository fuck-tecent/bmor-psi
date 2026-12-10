import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.InterpAux1

/-!
Helpers for the interpolation family, part 2: polynomial bounds for `Xqe`, `Hq`, `ZqH` and the
ratio sum `Rsum` (inputs of paper (3.25)). All powers of `q` are independent of `η`.
-/

namespace GouB2

/-! ### The archimedean factor on a strip -/

theorem interp_rpow_le_add_inv {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ 1) : r ^ x ≤ r + r⁻¹ := by
  have hx' := abs_le.mp hx
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  rcases le_total 1 r with h | h
  · have h1 : r ^ x ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hx'.2
    rw [Real.rpow_one] at h1
    linarith
  · have h1 : r ^ x ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr h hx'.1
    rw [Real.rpow_neg_one] at h1
    linarith

theorem interp_qpi_cpow_le (q : ℕ) (hq : 1 ≤ q) {a : ℂ} (h1 : 5 / 16 ≤ a.re)
    (h2 : a.re ≤ 11 / 16) : ‖((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - a)‖ ≤ 5 * q := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr : 0 < (q : ℝ) / Real.pi := div_pos (by linarith) Real.pi_pos
  have e : (q : ℂ) / (Real.pi : ℂ) = (((q : ℝ) / Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_cpow_eq_rpow_re_of_pos hr]
  have hre : (1 / 2 - a).re = 1 / 2 - a.re := by simp
  rw [hre]
  refine (interp_rpow_le_add_inv hr (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
  have h3 : (q : ℝ) / Real.pi ≤ q := div_le_self (by linarith) (by linarith [Real.pi_gt_three])
  have h4 : ((q : ℝ) / Real.pi)⁻¹ ≤ 4 := by
    rw [inv_div, div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_le_four]
  linarith

theorem interp_gamma_ratio : ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℂ, 5 / 32 ≤ z1.re → z1.re ≤ 27 / 32 →
    5 / 32 ≤ z2.re → z2.re ≤ 27 / 32 → |z2.im| = |z1.im| →
    ‖Complex.Gamma z1 / Complex.Gamma z2‖ ≤ C * (1 + |z1.im|) := by
  obtain ⟨cS, CS, hcS, hcCS, hS⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds (5 / 32) (27 / 32)
  obtain ⟨cK, CK, hcK, hK⟩ := gamma_compact_bounds (5 / 32) (27 / 32) (by norm_num)
  have hCS : 0 < CS := lt_of_lt_of_le hcS hcCS
  have hr1 : 0 ≤ CS / cS := (div_pos hCS hcS).le
  have hr2 : 0 ≤ |CK| / cK := div_nonneg (abs_nonneg _) hcK.le
  refine ⟨CS / cS + |CK| / cK + 1, by linarith, ?_⟩
  intro z1 z2 h1 h1' h2 h2' him
  have e1 : Complex.Gamma z1 = Complex.Gamma ((z1.re : ℂ) + (z1.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im]
  have e2 : Complex.Gamma z2 = Complex.Gamma ((z2.re : ℂ) + (z2.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im]
  have hpos2 : 0 < ‖Complex.Gamma z2‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  rw [norm_div, div_le_iff₀ hpos2]
  have ht0 : 0 ≤ |z1.im| := abs_nonneg _
  by_cases ht : 1 ≤ |z1.im|
  · have hA := (hS (σ := z1.re) (t := z1.im) ⟨h1, h1'⟩ ht).2
    have hB := (hS (σ := z2.re) (t := z2.im) ⟨h2, h2'⟩ (by rw [him]; exact ht)).1
    rw [← e1] at hA
    rw [← e2, him] at hB
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(Real.pi / 2) * |z1.im|) := ⟨_, rfl⟩
    rw [← hE] at hA hB
    have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
    have hpw : |z1.im| ^ (z1.re - 1 / 2) ≤ |z1.im| ^ (z2.re - 1 / 2) * |z1.im| := by
      rw [← Real.rpow_add_one (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    have hP0 : 0 < |z1.im| ^ (z2.re - 1 / 2) := Real.rpow_pos_of_pos (by linarith) _
    calc ‖Complex.Gamma z1‖ ≤ CS * E * |z1.im| ^ (z1.re - 1 / 2) := hA
      _ ≤ CS * E * (|z1.im| ^ (z2.re - 1 / 2) * |z1.im|) :=
          mul_le_mul_of_nonneg_left hpw (mul_nonneg hCS.le hE0.le)
      _ = CS / cS * |z1.im| * (cS * E * |z1.im| ^ (z2.re - 1 / 2)) := by
          field_simp
      _ ≤ CS / cS * |z1.im| * ‖Complex.Gamma z2‖ :=
          mul_le_mul_of_nonneg_left hB (mul_nonneg hr1 ht0)
      _ ≤ (CS / cS + |CK| / cK + 1) * (1 + |z1.im|) * ‖Complex.Gamma z2‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hpos2.le
          exact mul_le_mul (by linarith) (by linarith) ht0 (by linarith)
  · rw [not_le] at ht
    have htm : z1.im ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht.le
    have htm2 : z2.im ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by rw [him]; exact ht.le)
    have hA := (hK z1.re ⟨h1, h1'⟩ z1.im htm).2
    have hB := (hK z2.re ⟨h2, h2'⟩ z2.im htm2).1
    rw [← e1] at hA
    rw [← e2] at hB
    calc ‖Complex.Gamma z1‖ ≤ CK := hA
      _ ≤ |CK| := le_abs_self _
      _ = |CK| / cK * cK := by field_simp
      _ ≤ |CK| / cK * ‖Complex.Gamma z2‖ := mul_le_mul_of_nonneg_left hB hr2
      _ ≤ (CS / cS + |CK| / cK + 1) * (1 + |z1.im|) * ‖Complex.Gamma z2‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hpos2.le
          nlinarith

theorem interp_Xqe_bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (e : ℕ), e ≤ 1 → ∀ a : ℂ,
    5 / 16 ≤ a.re → a.re ≤ 11 / 16 → ‖Xqe q e a‖ ≤ C * q * (1 + |a.im|) := by
  obtain ⟨Cg, hCg, hg⟩ := interp_gamma_ratio
  refine ⟨5 * Cg, by positivity, ?_⟩
  intro q hq e he a h1 h2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have he1 : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have hr1 : ((1 - a + (e : ℂ)) / 2).re = (1 - a.re + e) / 2 := by simp
  have hi1 : ((1 - a + (e : ℂ)) / 2).im = -a.im / 2 := by simp
  have hr2 : ((a + (e : ℂ)) / 2).re = (a.re + e) / 2 := by simp
  have hi2 : ((a + (e : ℂ)) / 2).im = a.im / 2 := by simp
  have hG := hg ((1 - a + (e : ℂ)) / 2) ((a + (e : ℂ)) / 2) (by rw [hr1]; linarith)
    (by rw [hr1]; linarith) (by rw [hr2]; linarith) (by rw [hr2]; linarith)
    (by rw [hi1, hi2, neg_div, abs_neg])
  rw [hi1] at hG
  have hP := interp_qpi_cpow_le q hq h1 h2
  have h3 : |-a.im / 2| ≤ |a.im| := by
    rw [neg_div, abs_neg, abs_div, abs_two]
    exact div_le_self (abs_nonneg _) (by norm_num)
  unfold Xqe
  rw [mul_div_assoc, norm_mul]
  calc ‖((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - a)‖ *
        ‖Complex.Gamma ((1 - a + (e : ℂ)) / 2) / Complex.Gamma ((a + (e : ℂ)) / 2)‖
      ≤ (5 * q) * (Cg * (1 + |-a.im / 2|)) :=
        mul_le_mul hP hG (norm_nonneg _) (by positivity)
    _ ≤ (5 * q) * (Cg * (1 + |a.im|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hCg.le)
          (by positivity)
    _ = 5 * Cg * q * (1 + |a.im|) := by ring

theorem interp_Hq_bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a b : ℂ),
    5 / 16 ≤ a.re → a.re ≤ 11 / 16 → 5 / 16 ≤ b.re → b.re ≤ 11 / 16 →
    ‖Hq q a b‖ ≤ C * (q : ℝ) ^ 3 * ((1 + |a.im|) * (1 + |b.im|)) := by
  obtain ⟨Cx, hCx, hX⟩ := interp_Xqe_bound
  refine ⟨2 * Cx ^ 2, by positivity, ?_⟩
  intro q _ a b ha ha' hb hb'
  have hq : 1 ≤ q := NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hM : ∀ e : ℕ, ((Me q e : ℕ) : ℝ) ≤ q := by
    intro e
    have h1 : Me q e ≤ (prim q).card := by
      unfold Me; exact Finset.card_filter_le _ _
    exact (Nat.cast_le.mpr h1 : ((Me q e : ℕ) : ℝ) ≤ ((prim q).card : ℝ)).trans
      (interp_card_prim_le q)
  have hterm : ∀ e : ℕ, e ≤ 1 → ‖(Me q e : ℂ) * Xqe q e a * Xqe q e b‖ ≤
      Cx ^ 2 * (q : ℝ) ^ 3 * ((1 + |a.im|) * (1 + |b.im|)) := by
    intro e he
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 := hX q hq e he a ha ha'
    have h2 := hX q hq e he b hb hb'
    calc (Me q e : ℝ) * ‖Xqe q e a‖ * ‖Xqe q e b‖
        ≤ q * (Cx * q * (1 + |a.im|)) * (Cx * q * (1 + |b.im|)) :=
          mul_le_mul (mul_le_mul (hM e) h1 (norm_nonneg _) (by positivity)) h2 (norm_nonneg _)
            (by positivity)
      _ = Cx ^ 2 * (q : ℝ) ^ 3 * ((1 + |a.im|) * (1 + |b.im|)) := by ring
  unfold Hq
  have h0 := hterm 0 (by norm_num)
  have h1 := hterm 1 le_rfl
  calc ‖(Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b‖
      ≤ ‖(Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b‖ + ‖(Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b‖ :=
        norm_add_le _ _
    _ ≤ 2 * Cx ^ 2 * (q : ℝ) ^ 3 * ((1 + |a.im|) * (1 + |b.im|)) := by linarith

/-! ### The kernel `ZqH` -/

theorem interp_ZqH_bound (hGRH : GRH) : ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ (q : ℕ), 1 ≤ q → ∀ (a b c d : ℂ) (H : ℝ), δ ≤ ‖a + b - 1‖ → δ ≤ ‖c + d - 1‖ →
      1 / 4 ≤ (a + b).re → 3 / 4 ≤ (c + d).re → 13 / 16 ≤ (a + d).re → 13 / 16 ≤ (b + c).re →
      2 + |(a + b).im| ≤ H → 2 + |(c + d).im| ≤ H → 2 + |(a + d).im| ≤ H →
      2 + |(b + c).im| ≤ H →
      ‖ZqH q a b c d‖ ≤ C * (7 / δ) ^ 2 * (q : ℝ) ^ 6 * H ^ 6 := by
  obtain ⟨Ci, hCi, hinv⟩ := interp_invZeta_bound hGRH
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = Real.exp (∑' n : ℕ, 25 * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    ⟨_, rfl⟩
  have hA0p : 0 < A0 := by rw [hA0]; exact Real.exp_pos _
  refine ⟨Ci ^ 2 * A0, by positivity, ?_⟩
  intro δ hδ hδ1 q hq a b c d H hab hcd rab rcd rad rbc iab icd iad ibc
  have hq0 : 0 < q := hq
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hH2 : 2 ≤ H := by linarith [abs_nonneg (a + b).im]
  have hH0 : 0 < H := by linarith
  have h7 : 0 < 7 / δ := by positivity
  have hzeta : ∀ w : ℂ, δ ≤ ‖w - 1‖ → 1 / 4 ≤ w.re → 2 + |w.im| ≤ H →
      ‖zetaQ q w‖ ≤ 7 / δ * H ^ 2 * q := by
    intro w h1 h2 h3
    unfold zetaQ
    rw [norm_mul]
    have h4 := interp_zeta_near_one hδ hδ1 h2 h1
    have h5 : (2 + |w.im|) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h6 := interp_eFac_le q hq0 (w := w) (by linarith)
    exact mul_le_mul (h4.trans (mul_le_mul_of_nonneg_left h5 h7.le)) h6 (norm_nonneg _)
      (by positivity)
  have hinvQ : ∀ w : ℂ, 13 / 16 ≤ w.re → 2 + |w.im| ≤ H →
      ‖invZetaQ q w‖ ≤ Ci * H * (q : ℝ) ^ 2 := by
    intro w h1 h2
    unfold invZetaQ
    rw [norm_mul]
    have h4 := hinv w h1
    have h6 := interp_eFac_inv_le q hq0 (w := w) (by linarith)
    exact mul_le_mul (h4.trans (mul_le_mul_of_nonneg_left h2 hCi.le)) h6 (norm_nonneg _)
      (by positivity)
  have hz1 := hzeta (a + b) hab rab iab
  have hz2 := hzeta (c + d) hcd (by linarith) icd
  have hi1 := hinvQ (a + d) rad iad
  have hi2 := hinvQ (b + c) rbc ibc
  have hA : ‖Aq q a b c d‖ ≤ A0 := by
    rw [hA0]
    exact norm_Aq_le q a b c d rcd (by linarith) (by linarith)
  unfold ZqH
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  calc ‖zetaQ q (a + b)‖ * ‖zetaQ q (c + d)‖ * ‖invZetaQ q (a + d)‖ * ‖invZetaQ q (b + c)‖ *
        ‖Aq q a b c d‖
      ≤ (7 / δ * H ^ 2 * q) * (7 / δ * H ^ 2 * q) * (Ci * H * (q : ℝ) ^ 2) *
          (Ci * H * (q : ℝ) ^ 2) * A0 := by gcongr
    _ = Ci ^ 2 * A0 * (7 / δ) ^ 2 * (q : ℝ) ^ 6 * H ^ 6 := by ring

/-! ### The ratio sum -/

theorem interp_Rsum_bound (hGRH : GRH) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, 1 / 4 ≤ a.re →
      1 / 4 ≤ b.re → 1 / 2 + η ≤ s.re → 1 / 2 + η ≤ t.re →
      ‖Rsum q a b s t‖ ≤ C * (q : ℝ) ^ 5 *
        ((2 + |a.im|) * (2 + |b.im|) * ((2 + |s.im|) * (2 + |t.im|))) := by
  obtain ⟨Ci, hCi, hinv⟩ := inv_LFunction_bound hGRH η hη 1 (by norm_num)
  refine ⟨64 * Ci ^ 2, by positivity, ?_⟩
  intro q _ hq a b s t ha hb hs ht
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hqne : q ≠ 1 := by omega
  unfold Rsum
  have hterm : ∀ χ ∈ prim q,
      ‖DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
        (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)‖ ≤
      64 * Ci ^ 2 * (q : ℝ) ^ 4 *
        ((2 + |a.im|) * (2 + |b.im|) * ((2 + |s.im|) * (2 + |t.im|))) := by
    intro χ hχ
    have hprim : χ.IsPrimitive := interp_mem_prim hχ
    have hχ1 : χ ≠ 1 := primitive_ne_one χ hprim hqne
    have hprim' := interp_isPrimitive_star χ hprim
    have hχ1' : star χ ≠ 1 := primitive_ne_one (star χ) hprim' hqne
    have h1 := LFunction_upper_im χ hχ1 ha
    have h2 := LFunction_upper_im (star χ) hχ1' hb
    have h3 := hinv q χ hprim s hs
    have h4 := hinv q (star χ) hprim' t ht
    rw [Real.rpow_one] at h3 h4
    have hs0 := abs_nonneg s.im
    have ht0 := abs_nonneg t.im
    have ha0 := abs_nonneg a.im
    have hb0 := abs_nonneg b.im
    rw [norm_div, norm_mul, norm_mul, div_eq_mul_inv, mul_inv, ← norm_inv, ← norm_inv]
    calc ‖DirichletCharacter.LFunction χ a‖ * ‖DirichletCharacter.LFunction (star χ) b‖ *
          (‖(DirichletCharacter.LFunction χ s)⁻¹‖ *
            ‖(DirichletCharacter.LFunction (star χ) t)⁻¹‖)
        ≤ (8 * q * (2 + |a.im|)) * (8 * q * (2 + |b.im|)) *
            ((Ci * (q * (2 + |s.im|))) * (Ci * (q * (2 + |t.im|)))) := by gcongr
      _ = 64 * Ci ^ 2 * (q : ℝ) ^ 4 *
            ((2 + |a.im|) * (2 + |b.im|) * ((2 + |s.im|) * (2 + |t.im|))) := by ring
  have hnn : 0 ≤ 64 * Ci ^ 2 * (q : ℝ) ^ 4 *
      ((2 + |a.im|) * (2 + |b.im|) * ((2 + |s.im|) * (2 + |t.im|))) := by positivity
  calc ‖∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
        (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)‖
      ≤ ∑ χ ∈ prim q, ‖DirichletCharacter.LFunction χ a *
          DirichletCharacter.LFunction (star χ) b /
          (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _χ ∈ prim q, (64 * Ci ^ 2 * (q : ℝ) ^ 4 *
          ((2 + |a.im|) * (2 + |b.im|) * ((2 + |s.im|) * (2 + |t.im|)))) :=
        Finset.sum_le_sum hterm
    _ = ((prim q).card : ℝ) * (64 * Ci ^ 2 * (q : ℝ) ^ 4 *
          ((2 + |a.im|) * (2 + |b.im|) * ((2 + |s.im|) * (2 + |t.im|)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (64 * Ci ^ 2 * (q : ℝ) ^ 4 *
          ((2 + |a.im|) * (2 + |b.im|) * ((2 + |s.im|) * (2 + |t.im|)))) :=
        mul_le_mul_of_nonneg_right (interp_card_prim_le q) hnn
    _ = 64 * Ci ^ 2 * (q : ℝ) ^ 5 *
          ((2 + |a.im|) * (2 + |b.im|) * ((2 + |s.im|) * (2 + |t.im|))) := by ring

/-- Imaginary parts of the four sums occurring in `ZqH`. -/
theorem interp_im_bound (x y Hh : ℝ) (h : |x| + |y| + 1 ≤ Hh) :
    2 + |x + y| ≤ 2 * Hh ∧ 2 + |0 - x + y| ≤ 2 * Hh ∧ 2 + |0 - x + (0 - y)| ≤ 2 * Hh := by
  have hx1 := le_abs_self x
  have hx2 := neg_abs_le x
  have hy1 := le_abs_self y
  have hy2 := neg_abs_le y
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  refine ⟨?_, ?_, ?_⟩
  · have h1 : |x + y| ≤ |x| + |y| := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have h1 : |0 - x + y| ≤ |x| + |y| := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have h1 : |0 - x + (0 - y)| ≤ |x| + |y| := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

end GouB2
