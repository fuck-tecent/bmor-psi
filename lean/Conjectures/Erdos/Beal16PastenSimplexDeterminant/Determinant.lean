import Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness.SlabHeight

/- SPDX-License-Identifier: Apache-2.0
Adapted from shuxuanxu, Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness
(SlabHeight, 19f5d0f17), based on laoshucike 8300ef3e and
Miyamoto-Renya/ABC-RESEARCH 799aa19f. Adaptations for OurGoldbachProofs
Manuscript 16: variable boxes, dyadic selection, signed heights and sharp constants. -/

namespace Pasten16
open Mahler1933RadicalAux Nat Finset BigOperators Matrix

lemma meanWeight (m D : ℕ) (hD : 1 ≤ D) :
    let half := (D+1)/2
    let base := (D-1)/2
    let cells := simplexFin m half
    (cells.card : ℝ) * (D : ℝ) * (1 - ((m * base : ℕ) : ℝ) / (((m+1)*D : ℕ) : ℝ)) =
      ((∑ row ∈ cells, (D - ∑ idx, row idx) : ℕ) : ℝ) := by
  classical
  intro half base cells
  have hhalf : half = base + 1 := by unfold half base; omega
  let deg (row : Fin m → ℕ) := ∑ idx, row idx
  have hdeg : ∀ row ∈ cells, deg row ≤ base := by
    intro row hr
    have hh := mem_simplexFin.mp hr
    unfold deg
    omega
  have hequal (idx : Fin m) : ∑ row ∈ cells, row idx = ∑ row ∈ cells, (base - deg row) := by
    let flip (row : Fin m → ℕ) := Function.update row idx (base - deg row)
    have hs (row : Fin m → ℕ) (hr : row ∈ cells) : deg (flip row) + row idx = base := by
      have hsum : deg (flip row) + row idx = deg row + (base - deg row) := by
        unfold deg
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
          ← Finset.add_sum_erase Finset.univ row (Finset.mem_univ idx)]
        have hx : ∑ key ∈ Finset.univ.erase idx, flip row key = ∑ key ∈ Finset.univ.erase idx, row key :=
          Finset.sum_congr rfl fun key hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
        rw [hx, show flip row idx = base - deg row by simp [flip]]
        unfold deg
        rw [← Finset.add_sum_erase Finset.univ row (Finset.mem_univ idx)]
        omega
      have := hdeg row hr
      omega
    have hc (row) (hr : row ∈ cells) : flip row ∈ cells := by
      apply mem_simplexFin.mpr
      change deg (flip row) < half
      have := hs row hr
      omega
    have hf (row) (hr : row ∈ cells) : flip (flip row) = row := by
      have he : base - deg (flip row) = row idx := by have := hs row hr; omega
      change Function.update (flip row) idx _ = row
      rw [he]; simp [flip]
    refine Finset.sum_bij' (fun row _ => flip row) (fun row _ => flip row) hc hc hf hf ?_
    intro row hr
    have := hs row hr
    omega
  have htotal : (∑ row ∈ cells, deg row) = m * ∑ row ∈ cells, (base - deg row) := by
    unfold deg at *
    rw [Finset.sum_comm]
    simp_rw [hequal]
    simp
  have hadd : (∑ row ∈ cells, deg row) + (∑ row ∈ cells, (base - deg row)) = cells.card * base := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun row hr => Nat.add_sub_of_le (hdeg row hr))]
    simp
  have hrest : (∑ row ∈ cells, (D - deg row)) + (∑ row ∈ cells, deg row) = cells.card * D := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun row hr => Nat.sub_add_cancel
      (le_trans (hdeg row hr) (show base ≤ D by unfold base; omega)))]
    simp
  have hid : (m+1)*(∑ row ∈ cells, (D - deg row)) + cells.card*(m*base) = (m+1)*(cells.card*D) := by
    linear_combination (m+1)*hrest - m*hadd - htotal
  have hreal := congrArg (fun num : ℕ => (num : ℝ)) hid
  change _ = ((∑ row ∈ cells, (D - deg row) : ℕ) : ℝ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hreal
  field_simp
  linarith only [hreal]

lemma finishBound
    {m q Q N_tot N₀ N₁ E_exp : ℕ} {t B_max absΔ : ℝ}
    (hm : 5 ≤ m) (hq : 4 ≤ q) (hQ : 2 ≤ Q)
    (hB_ge1 : 1 ≤ B_max)
    (hN_eq : N_tot = N₀ + N₁) (hN₁_pos : 1 ≤ N₁)
    (_hN₀_card : N₀ ≤ ((m + 1) * q) * 2 ^ ((m + 1) * q + m))
    (hN₁_card : N₁ ≤ 2 ^ (((m + 1) * q + 1) / 2 + m))
    (hN₀_bin : N₀ ≤ (m + 1) * 2 ^ m * N₁)
    (hE_ge : let D := (m+1)*q; (N₁ : ℝ) * (D : ℝ) * (1 - ((m * ((D - 1) / 2) : ℕ) : ℝ) / (((m + 1) * D : ℕ) : ℝ)) = (E_exp : ℝ))
    (hQ_le_absΔ : (Q : ℝ) ^ E_exp ≤ absΔ)
    (habsΔ_le : absΔ ≤ (N_tot.factorial : ℝ) *
      ((2 : ℝ) ^ (5 * ((m + 1) * q) * N₀) *
        ((2 : ℝ) ^ (((m + 1) * q + q) * N₁) * B_max ^ N₁ *
          Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)))) :
    let D : ℕ := (m + 1) * q
    (1 - ((m * ((D - 1) / 2) : ℕ) : ℝ) / (((m + 1) * D : ℕ) : ℝ)) * (Real.log (Q : ℝ) - t) ≤
      Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) + 5 * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
  intro D
  have hD_pos : 0 < D := Nat.mul_pos (by omega) (by omega)
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hm1_rpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hN_le_pow : N_tot ≤ 2 ^ (2 * D) := by
    have hsmall : m+1 < 2^(m+1) := Nat.lt_two_pow_self
    have hD : 4*(m+1) ≤ D := by unfold D; nlinarith
    calc N_tot ≤ ((m+1)*2^m+1)*N₁ := by nlinarith
      _ ≤ 2^(m+1)*2^m * 2^((D+1)/2+m) := Nat.mul_le_mul (by
        exact Nat.mul_lt_mul_of_pos_right hsmall (by positivity)) hN₁_card
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hfact_le : (N_tot.factorial : ℝ) ≤ (2 : ℝ) ^ (2 * D * N_tot) := by
    have h1 : N_tot.factorial ≤ N_tot ^ N_tot := Nat.factorial_le_pow N_tot
    have h2 : N_tot ^ N_tot ≤ (2 ^ (2 * D)) ^ N_tot := Nat.pow_le_pow_left hN_le_pow N_tot
    rw [← pow_mul] at h2
    exact_mod_cast le_trans h1 h2
  have hpow_comb : (2 : ℝ) ^ (5 * D * N₀) * (2 : ℝ) ^ ((D + q) * N₁) ≤ (2 : ℝ) ^ (5 * D * N_tot) := by
    rw [← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hK_le : D + q ≤ 5 * D := by dsimp only [D]; nlinarith
    have hKN1 : (D + q) * N₁ ≤ 5 * D * N₁ := Nat.mul_le_mul_right N₁ hK_le
    nlinarith [hN_eq]
  have hQ_comb : (Q : ℝ) ^ E_exp ≤
      (2 : ℝ) ^ (7 * D * N_tot) * B_max ^ N₁ *
        Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t) := by
    have hprod_le : (2 : ℝ) ^ (5 * D * N₀) *
        ((2 : ℝ) ^ ((D + q) * N₁) * B_max ^ N₁ *
          Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) ≤
        (2 : ℝ) ^ (5 * D * N_tot) * B_max ^ N₁ *
          Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t) := by
      calc (2 : ℝ) ^ (5 * D * N₀) *
            ((2 : ℝ) ^ ((D + q) * N₁) * B_max ^ N₁ *
              Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t))
          = ((2 : ℝ) ^ (5 * D * N₀) * (2 : ℝ) ^ ((D + q) * N₁)) *
              (B_max ^ N₁ * Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) := by ring
        _ ≤ (2 : ℝ) ^ (5 * D * N_tot) *
              (B_max ^ N₁ * Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) :=
            mul_le_mul_of_nonneg_right hpow_comb (by positivity)
        _ = _ := by ring
    calc (Q : ℝ) ^ E_exp ≤ absΔ := hQ_le_absΔ
      _ ≤ (N_tot.factorial : ℝ) *
            ((2 : ℝ) ^ (5 * D * N₀) *
              ((2 : ℝ) ^ ((D + q) * N₁) * B_max ^ N₁ *
                Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t))) := habsΔ_le
      _ ≤ (2 : ℝ) ^ (2 * D * N_tot) *
            ((2 : ℝ) ^ (5 * D * N_tot) * B_max ^ N₁ *
              Real.exp (((E_exp + N₁ * q : ℕ) : ℝ) * t)) :=
          mul_le_mul hfact_le hprod_le (by positivity) (by positivity)
      _ = _ := by rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; ring
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hB_pos : 0 < B_max := lt_of_lt_of_le zero_lt_one hB_ge1
  have hlog_ineq := Real.log_le_log (pow_pos hQ_pos E_exp) hQ_comb
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (pow_ne_zero _ hB_pos.ne'),
      Real.log_pow, Real.log_pow, Real.log_exp] at hlog_ineq
  have hNbound : 49 * (N_tot : ℝ) ≤ 50 * ((m : ℝ)+1) * 2^m * (N₁ : ℝ) := by
    have hlarge : 49 ≤ (m+1)*2^m := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
      nlinarith
    have hnat : 49*N_tot ≤ 50*(m+1)*2^m*N₁ := by nlinarith [Nat.mul_le_mul_right N₁ hlarge]
    exact_mod_cast hnat
  have herr_term : 7 * (D : ℝ) * (N_tot : ℝ) * Real.log 2 ≤
      5 * ((m : ℝ)+1) * 2^m * ((N₁ : ℝ)*(D : ℝ)) := by
    have hl : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 7*(D : ℝ)*(N_tot : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hNbound hD_rpos.le]
  have hN1_rpos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_pos
  have hN1D_pos : 0 < (N₁ : ℝ) * (D : ℝ) := mul_pos hN1_rpos hD_rpos
  have hmain_mul : ((1 - ((m * ((D - 1) / 2) : ℕ) : ℝ) / (((m + 1) * D : ℕ) : ℝ)) * (Real.log (Q : ℝ) - t)) * ((N₁ : ℝ) * (D : ℝ)) ≤
      (Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) +
        5 * ((m : ℝ) + 1) * (2 : ℝ) ^ m) * ((N₁ : ℝ) * (D : ℝ)) := by
    have hlhs_le : ((1 - ((m * ((D - 1) / 2) : ℕ) : ℝ) / (((m + 1) * D : ℕ) : ℝ)) * (Real.log (Q : ℝ) - t)) * ((N₁ : ℝ) * (D : ℝ)) ≤
        (E_exp : ℝ) * (Real.log (Q : ℝ) - t) := by
      change (N₁ : ℝ) * (D : ℝ) * (1 - ((m * ((D - 1) / 2) : ℕ) : ℝ) / (((m + 1) * D : ℕ) : ℝ)) = (E_exp : ℝ) at hE_ge
      rw [← hE_ge]; exact le_of_eq (by ring)
    have hq_div_D : (q : ℝ) / (D : ℝ) = 1 / ((m : ℝ) + 1) := by
      have hD_cast : (D : ℝ) = ((m : ℝ) + 1) * (q : ℝ) := by dsimp only [D]; push_cast; ring
      rw [hD_cast]
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hq_ne, hm1_rpos.ne']
    have hrhs_eq :
        (Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) +
          5 * ((m : ℝ) + 1) * (2 : ℝ) ^ m) * ((N₁ : ℝ) * (D : ℝ)) =
        (N₁ : ℝ) * Real.log B_max + (N₁ : ℝ) * (q : ℝ) * t +
          5 * ((m : ℝ) + 1) * (2 : ℝ) ^ m * ((N₁ : ℝ) * (D : ℝ)) := by
      have ht_term : (t / ((m : ℝ) + 1)) * ((N₁ : ℝ) * (D : ℝ)) = (N₁ : ℝ) * (q : ℝ) * t := by
        calc (t / ((m : ℝ) + 1)) * ((N₁ : ℝ) * (D : ℝ))
            = (N₁ : ℝ) * (D : ℝ) * (1 / ((m : ℝ) + 1)) * t := by ring
          _ = (N₁ : ℝ) * (D : ℝ) * ((q : ℝ) / (D : ℝ)) * t := by rw [← hq_div_D]
          _ = (N₁ : ℝ) * (q : ℝ) * t := by field_simp [hD_rpos.ne']
      have hB_term : (Real.log B_max / (D : ℝ)) * ((N₁ : ℝ) * (D : ℝ)) =
          (N₁ : ℝ) * Real.log B_max := by field_simp [hD_rpos.ne']
      linarith
    rw [hrhs_eq]
    push_cast at hlog_ineq
    linarith only [hlhs_le, hlog_ineq, herr_term]
  exact le_of_mul_le_mul_right hmain_mul hN1D_pos

set_option maxHeartbeats 2400000 in
theorem sharpDeterminant
    {m q Q : ℕ} (hm5 : 5 ≤ m) (hq4 : 4 ≤ q) (hm : 2 ≤ m) (hq : q.Prime) (hQ : 2 ≤ Q)
    (v : Fin m → ℤ) (hv_mod : ∀ i : Fin m, Int.emod (v i) (m : ℤ) = (i.val : ℤ))
    (hv_bound : ∀ i : Fin m, 2 * (v i).natAbs ≤ m * q)
    (z : ℚ) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (z_num : ℤ) (z_den : ℕ) (hz_den_pos : 1 ≤ z_den) (hz_cop : Nat.Coprime z_den Q)
    (hz_cong : z - 1 = (z_num : ℚ) * (Q : ℚ) ^ q / (z_den : ℚ))
    (w : Fin m → ℚ) (hw0 : ∀ i : Fin m, w i ≠ 0)
    (w_num : Fin m → ℤ) (w_den : Fin m → ℕ)
    (hw_den_pos : ∀ i : Fin m, 1 ≤ w_den i) (hw_cop : ∀ i : Fin m, Nat.Coprime (w_den i) Q)
    (hw_eq : ∀ i : Fin m, w i = (w_num i : ℚ) / (w_den i : ℚ))
    (ρ_star : ℕ) (ρ : Fin m → ℕ)
    (hρ_star_pos : 1 ≤ ρ_star) (hρ_pos : ∀ i : Fin m, 1 ≤ ρ i)
    (hρ_star_cop : Nat.Coprime ρ_star Q)
    (f_num : Fin m → ℤ)
    (hf_cong : ∀ i : Fin m,
      (ρ i : ℚ) * w i - (ρ_star : ℚ) = (f_num i : ℚ) * (Q : ℚ) / (w_den i : ℚ))
    (t B_max : ℝ) (_ht_nn : 0 ≤ t) (hB_ge1 : 1 ≤ B_max)
    (hρ_star_le : (ρ_star : ℝ) ≤ Real.exp t)
    (hρ_le : ∀ i : Fin m, (ρ i : ℝ) ≤ Real.exp t)
    (b_val : ℤ × (Fin m → ℕ) → ℤ)
    (γ_num : ℤ) (γ_den : ℕ) (hγ_num : γ_num ≠ 0)
    (hγ_den_pos : 1 ≤ γ_den) (hγ_cop : Nat.Coprime γ_den Q)
    (hb_eq : ∀ s ∈ slabS m q v,
      (b_val s : ℚ) = ((γ_num : ℚ) / (γ_den : ℚ)) *
        z ^ (s.1 + (((m + 1) * q + q : ℕ) : ℤ)).toNat * ∏ i : Fin m, (w i) ^ (s.2 i))
    (hb_bound : ∀ s ∈ slabS m q v, |(b_val s : ℝ)| ≤ B_max) :
    let D : ℕ := (m + 1) * q
    (1 - ((m * ((D - 1) / 2) : ℕ) : ℝ) / (((m + 1) * D : ℕ) : ℝ)) * (Real.log (Q : ℝ) - t) ≤
      Real.log B_max / (D : ℝ) + t / ((m : ℝ) + 1) + 5 * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
  classical
  intro D
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : 1 ≤ q := hq.pos
  have hD_pos : 0 < D := Nat.mul_pos (by omega) hq1
  set K : ℕ := D + q
  set D₁ : ℕ := (D + 1) / 2
  set γ : ℚ := (γ_num : ℚ) / (γ_den : ℚ)
  have hγ_ne : γ ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hγ_num) (Nat.cast_ne_zero.mpr (by omega))
  let f : Fin m → ℚ := fun i => (ρ i : ℚ) * w i / (ρ_star : ℚ)
  have hρs_ne : (ρ_star : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρ_ne : ∀ i : Fin m, (ρ i : ℚ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (by have := hρ_pos i; omega)
  have hf0 : ∀ i : Fin m, f i ≠ 0 := fun i =>
    div_ne_zero (mul_ne_zero (hρ_ne i) (hw0 i)) hρs_ne
  let matEntry : RowSlab m q → (ℤ × (Fin m → ℕ)) → ℤ := fun row s =>
    match row with
    | Sum.inl p =>
      intChoose (s.1 + (K : ℤ)) p.val.1 * ∏ i : Fin m, ((s.2 i).choose (p.val.2 i) : ℤ)
    | Sum.inr β =>
      b_val s * (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℤ)) *
        (ρ_star : ℤ) ^ (K - ∑ i : Fin m, s.2 i) *
        ∏ i : Fin m, (ρ i : ℤ) ^ (s.2 i - β.val i)
  let c_scale : (Fin m → ℕ) → ℚ := fun β =>
    γ * (ρ_star : ℚ) ^ K * ∏ i : Fin m, ((ρ i : ℚ) ^ (β i))⁻¹
  have hc_scale_ne : ∀ β, c_scale β ≠ 0 := fun β =>
    mul_ne_zero (mul_ne_zero hγ_ne (pow_ne_zero _ hρs_ne))
      (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (pow_ne_zero _ (hρ_ne i)))
  have hC_rat_eq : ∀ (β : {β // β ∈ simplexFin m D₁}) (s : ℤ × (Fin m → ℕ)),
      s ∈ slabS m q v →
      (matEntry (Sum.inr β) s : ℚ) =
        c_scale β.val * z ^ (s.1 + (K : ℤ)).toNat *
          (∏ i : Fin m, (f i) ^ (s.2 i)) *
          (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) := by
    intro β s hs
    have hyK : ∑ i : Fin m, s.2 i ≤ K := (slabS_coord_bounds hs).2.2
    dsimp only [matEntry, c_scale, f]
    push_cast
    rw [hb_eq s hs]
    change γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
        (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
        (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
        (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) = _
    by_cases hle : ∀ i : Fin m, β.val i ≤ s.2 i
    · have hρ_prod : (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) *
          (∏ i : Fin m, ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i)) =
          (∏ i : Fin m, w i ^ (s.2 i)) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
            ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ := by
        have h1 : (∏ i : Fin m, ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i)) =
            (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i)) * (∏ i : Fin m, w i ^ (s.2 i)) *
              (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹) := by
          simp_rw [div_eq_mul_inv, mul_pow, inv_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have h2 : (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i)) =
            ∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hadd : β.val i + (s.2 i - β.val i) = s.2 i := Nat.add_sub_of_le (hle i)
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero (β.val i) (hρ_ne i)]
        have h3 : (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹) =
            ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ :=
          prod_inv_pow_eq Finset.univ (ρ_star : ℚ) s.2
        rw [h1]
        calc (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) *
              ((∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i)) * (∏ i : Fin m, w i ^ (s.2 i)) *
                (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹))
            = ((∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i))) *
                (∏ i : Fin m, w i ^ (s.2 i)) * (∏ i : Fin m, ((ρ_star : ℚ) ^ (s.2 i))⁻¹) := by ring
          _ = (∏ i : Fin m, w i ^ (s.2 i)) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
                ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ := by rw [h2, h3]; ring
      have hρs_pow : (ρ_star : ℚ) ^ K * ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹ =
          (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) := by
        have hadd : (∑ i : Fin m, s.2 i) + (K - ∑ i : Fin m, s.2 i) = K := Nat.add_sub_of_le hyK
        conv_lhs => rw [← hadd, pow_add]
        field_simp [pow_ne_zero (∑ i : Fin m, s.2 i) hρs_ne]
      calc γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
            (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
            (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
            (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i))
          = γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              ((ρ_star : ℚ) ^ K * ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹) *
              ((∏ i : Fin m, w i ^ s.2 i) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i))) := by
            rw [hρs_pow]; ring
        _ = γ * (ρ_star : ℚ) ^ K * z ^ (s.1 + (K : ℤ)).toNat *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              ((∏ i : Fin m, w i ^ s.2 i) * (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
                ((ρ_star : ℚ) ^ (∑ i : Fin m, s.2 i))⁻¹) := by ring
        _ = γ * (ρ_star : ℚ) ^ K * (∏ i : Fin m, ((ρ i : ℚ) ^ (β.val i))⁻¹) *
              z ^ (s.1 + (K : ℤ)).toNat *
              (∏ i : Fin m, ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ s.2 i) *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) := by
            rw [← hρ_prod]; ring
    · push Not at hle
      rcases hle with ⟨i₀, hi₀⟩
      have h0 : (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
      rw [h0]; ring
  have hrow_indep : ∀ c : RowSlab m q → ℚ,
      (∀ s ∈ slabS m q v, ∑ row : RowSlab m q, c row * (matEntry row s : ℚ) = 0) →
      ∀ row : RowSlab m q, c row = 0 := by
    intro c hvan
    let cA : ℕ × (Fin m → ℕ) → ℚ := fun p =>
      if hp : p ∈ weightSimplex m q D then c (Sum.inl ⟨p, hp⟩) else 0
    let cC : (Fin m → ℕ) → ℚ := fun β =>
      if hβ : β ∈ simplexFin m D₁ then c (Sum.inr ⟨β, hβ⟩) * c_scale β else 0
    have hrel : ∀ s ∈ slabS m q v,
        (∑ p ∈ weightSimplex m q D, cA p * (intChoose (s.1 + (K : ℤ)) p.1 : ℚ) *
          ∏ i : Fin m, ((s.2 i).choose (p.2 i) : ℚ)) +
        z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (s.2 i)) *
          (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((s.2 i).choose (β i) : ℚ)) = 0 := by
      intro s hs
      have hv0 := hvan s hs
      rw [Fintype.sum_sum_type] at hv0
      have h1 : (∑ p : {p // p ∈ weightSimplex m q D}, c (Sum.inl p) * (matEntry (Sum.inl p) s : ℚ)) =
          ∑ p ∈ weightSimplex m q D, cA p * (intChoose (s.1 + (K : ℤ)) p.1 : ℚ) *
            ∏ i : Fin m, ((s.2 i).choose (p.2 i) : ℚ) := by
        refine sum_subtype_eq_sum (weightSimplex m q D) _ _ fun p => ?_
        dsimp only [cA, matEntry]
        rw [dite_eq_left p.property]; push_cast; ring
      have h2 : (∑ β : {β // β ∈ simplexFin m D₁}, c (Sum.inr β) * (matEntry (Sum.inr β) s : ℚ)) =
          z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, (f i) ^ (s.2 i)) *
            (∑ β ∈ simplexFin m D₁, cC β * ∏ i : Fin m, ((s.2 i).choose (β i) : ℚ)) := by
        rw [Finset.mul_sum]
        refine sum_subtype_eq_sum (simplexFin m D₁) _ _ fun β => ?_
        rw [hC_rat_eq β s hs]
        dsimp only [cC]
        rw [dite_eq_left β.property]; ring
      rw [← h1, ← h2]; exact hv0
    rcases slab_joint_linear_indep hm hq v hv_mod hv_bound z hz0 hz1 f hf0 cA cC hrel with
      ⟨hcA0, hcC0⟩
    intro row
    cases row with
    | inl p =>
      have h := hcA0 p.val p.property
      dsimp only [cA] at h; rwa [dite_eq_left p.property] at h
    | inr β =>
      have h := hcC0 β.val β.property
      dsimp only [cC] at h; rw [dite_eq_left β.property] at h
      exact (mul_eq_zero.mp h).resolve_right (hc_scale_ne β.val)
  obtain ⟨T, hT_mem, hΔ_ne⟩ := exists_nonzero_minor_of_row_indep (slabS m q v) matEntry hrow_indep
  set M_int : Matrix (RowSlab m q) (RowSlab m q) ℤ :=
    Matrix.of fun row col => matEntry row (T col)
  set Δ : ℤ := M_int.det
  let coeff_β : (Fin m → ℕ) → ℕ → (Fin m → ℕ) → ℚ := fun β r τ =>
    γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β i) * (∏ i : Fin m, (w i) ^ (β i)) *
      (∏ i : Fin m, ((β i + τ i).choose (β i) : ℚ)) * (z - 1) ^ r *
      (∏ i : Fin m, (f i - 1) ^ (τ i))
  let TauBox : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m => Finset.range (K + 1)
  have hTaylor_row : ∀ (β : {β // β ∈ simplexFin m D₁}) (s : ℤ × (Fin m → ℕ)),
      s ∈ slabS m q v →
      (matEntry (Sum.inr β) s : ℚ) =
        ∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox,
          coeff_β β.val r τ *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) *
              ∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) := by
    intro β s hs
    rcases slabS_coord_bounds hs with ⟨hxK_nn, hn_le, hyK⟩
    have hlhs_f : (matEntry (Sum.inr β) s : ℚ) =
        γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, (w i) ^ (β.val i)) *
          z ^ (s.1 + (K : ℤ)).toNat *
          ∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) * (f i) ^ (s.2 i - β.val i)) := by
      dsimp only [matEntry, f]
      push_cast
      rw [hb_eq s hs]
      change γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
          (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
          (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
          (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) = _
      by_cases hle : ∀ i : Fin m, β.val i ≤ s.2 i
      · have hprod_f : ∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) *
              ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i - β.val i)) =
            (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) *
              (∏ i : Fin m, (w i) ^ (s.2 i - β.val i)) *
              ((ρ_star : ℚ) ^ (∑ i : Fin m, (s.2 i - β.val i)))⁻¹ := by
          simp_rw [div_eq_mul_inv, mul_pow, inv_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              prod_inv_pow_eq Finset.univ (ρ_star : ℚ) (fun i => s.2 i - β.val i)]
          ring
        have hw_comb : (∏ i : Fin m, (w i) ^ (β.val i)) *
            (∏ i : Fin m, (w i) ^ (s.2 i - β.val i)) = ∏ i : Fin m, (w i) ^ (s.2 i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add, Nat.add_sub_of_le (hle i)]
        have hsum_sub : ∑ i : Fin m, (s.2 i - β.val i) = (∑ i : Fin m, s.2 i) - ∑ i : Fin m, β.val i := by
          have h1 : (∑ i : Fin m, β.val i) + ∑ i : Fin m, (s.2 i - β.val i) = ∑ i : Fin m, s.2 i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
          omega
        have hsum_le : ∑ i : Fin m, β.val i ≤ ∑ i : Fin m, s.2 i := Finset.sum_le_sum fun i _ => hle i
        have hρs_comb : (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
            ((ρ_star : ℚ) ^ (∑ i : Fin m, (s.2 i - β.val i)))⁻¹ =
            (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) := by
          rw [hsum_sub]
          have hadd : ((∑ i : Fin m, s.2 i) - ∑ i : Fin m, β.val i) + (K - ∑ i : Fin m, s.2 i) =
              K - ∑ i : Fin m, β.val i := by omega
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero _ hρs_ne]
        rw [hprod_f]
        calc γ * z ^ (s.1 + (K : ℤ)).toNat * (∏ i : Fin m, w i ^ s.2 i) *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              (ρ_star : ℚ) ^ (K - ∑ i : Fin m, s.2 i) *
              (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i))
            = γ * ((ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                ((ρ_star : ℚ) ^ (∑ i : Fin m, (s.2 i - β.val i)))⁻¹) *
              ((∏ i : Fin m, w i ^ β.val i) * (∏ i : Fin m, w i ^ (s.2 i - β.val i))) *
              z ^ (s.1 + (K : ℤ)).toNat *
              (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) *
              (∏ i : Fin m, (ρ i : ℚ) ^ (s.2 i - β.val i)) := by
              rw [hρs_comb, hw_comb]; ring
          _ = _ := by ring
      · push Not at hle
        rcases hle with ⟨i₀, hi₀⟩
        have h0_l : (∏ i : Fin m, ((s.2 i).choose (β.val i) : ℚ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        have h0_r : (∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) *
            ((ρ i : ℚ) * w i / (ρ_star : ℚ)) ^ (s.2 i - β.val i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        rw [h0_l, h0_r]; ring
    have hz_exp : z ^ (s.1 + (K : ℤ)).toNat =
        ∑ r ∈ Finset.range (2 * K + 1), (intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r := by
      have hz_rew : z = (z - 1) + 1 := by ring
      conv_lhs => rw [hz_rew, add_pow]
      simp_rw [one_pow, mul_one]
      have hsub_n : (s.1 + (K : ℤ)).toNat + 1 ≤ 2 * K + 1 := by omega
      rw [← Finset.sum_subset (Finset.range_mono hsub_n)]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [intChoose_of_nonneg hxK_nn, Int.cast_natCast, mul_comm]
      · intro r _ hr_not
        simp only [Finset.mem_range, not_lt] at hr_not
        have hgt : (s.1 + (K : ℤ)).toNat < r := by omega
        rw [intChoose_of_nonneg hxK_nn, Nat.choose_eq_zero_of_lt hgt]
        simp
    have hf_exp : (∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) * (f i) ^ (s.2 i - β.val i))) =
        ∑ τ ∈ TauBox, (∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) *
          (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
          (∏ i : Fin m, (f i - 1) ^ (τ i)) := by
      have hy_i : ∀ i : Fin m, s.2 i ≤ K := fun i =>
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hyK
      have h1 : (∏ i : Fin m, (((s.2 i).choose (β.val i) : ℚ) * (f i) ^ (s.2 i - β.val i))) =
          ∏ i : Fin m, ∑ t ∈ Finset.range (K + 1),
            ((s.2 i).choose (β.val i + t) : ℚ) * ((β.val i + t).choose (β.val i) : ℚ) *
              (f i - 1) ^ t :=
        Finset.prod_congr rfl fun i _ => choose_mul_pow_sub_taylor (hy_i i) (f i)
      rw [h1, prod_sum_piFinset]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [hlhs_f, hz_exp, hf_exp]
    have hmul_eq :
        γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
          (∑ r ∈ Finset.range (2 * K + 1), (intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r) *
          (∑ τ ∈ TauBox, (∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) *
            (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
            (∏ i : Fin m, (f i - 1) ^ τ i)) =
        ∑ r ∈ Finset.range (2 * K + 1),
          (γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r)) *
          (∑ τ ∈ TauBox, (∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ)) *
            (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
            (∏ i : Fin m, (f i - 1) ^ τ i)) := by
      have hleft : γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
          (∑ r ∈ Finset.range (2 * K + 1), (intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r) =
        ∑ r ∈ Finset.range (2 * K + 1),
          γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) * (z - 1) ^ r) := Finset.mul_sum _ _ _
      rw [hleft, Finset.sum_mul]
    rw [hmul_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [coeff_β]; ring
  let lowCoeff : {β // β ∈ simplexFin m D₁} → {p // p ∈ weightSimplex m q D} → ℚ :=
    fun β p =>
      if ∀ i : Fin m, β.val i ≤ p.val.2 i then
        coeff_β β.val p.val.1 (fun i => p.val.2 i - β.val i)
      else 0
  let highSum : {β // β ∈ simplexFin m D₁} → (ℤ × (Fin m → ℕ)) → ℚ :=
    fun β s =>
      ∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox,
        if D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) then
          coeff_β β.val r τ *
            ((intChoose (s.1 + (K : ℤ)) r : ℚ) *
              ∏ i : Fin m, ((s.2 i).choose (β.val i + τ i) : ℚ))
        else 0
  have hrow_split : ∀ (β : {β // β ∈ simplexFin m D₁}) (col : RowSlab m q),
      (matEntry (Sum.inr β) (T col) : ℚ) -
        (∑ p : {p // p ∈ weightSimplex m q D}, lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
      highSum β (T col) := by
    intro β col
    have hs := hT_mem col
    rw [hTaylor_row β (T col) hs]
    have hlow_eq :
        (∑ p : {p // p ∈ weightSimplex m q D}, lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
        ∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox,
          if q * r + ∑ i : Fin m, (β.val i + τ i) < D then
            coeff_β β.val r τ *
              ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ))
          else 0 := by
      rw [← Finset.sum_product']
      let LowPairs := (Finset.range (2 * K + 1) ×ˢ TauBox).filter
        (fun rt : ℕ × (Fin m → ℕ) => q * rt.1 + ∑ i : Fin m, (β.val i + rt.2 i) < D)
      have hrhs_f : (∑ rt ∈ Finset.range (2 * K + 1) ×ˢ TauBox,
            if q * rt.1 + ∑ i : Fin m, (β.val i + rt.2 i) < D then
              coeff_β β.val rt.1 rt.2 *
                ((intChoose ((T col).1 + (K : ℤ)) rt.1 : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + rt.2 i) : ℚ))
            else 0) =
          ∑ rt ∈ LowPairs, coeff_β β.val rt.1 rt.2 *
            ((intChoose ((T col).1 + (K : ℤ)) rt.1 : ℚ) *
              ∏ i : Fin m, (((T col).2 i).choose (β.val i + rt.2 i) : ℚ)) := by
        rw [← Finset.sum_filter]
      rw [hrhs_f]
      let W_ge := (weightSimplex m q D).filter (fun p => ∀ i : Fin m, β.val i ≤ p.2 i)
      have hlhs_f : (∑ p : {p // p ∈ weightSimplex m q D},
            lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
          ∑ p ∈ W_ge, coeff_β β.val p.1 (fun i => p.2 i - β.val i) *
            ((intChoose ((T col).1 + (K : ℤ)) p.1 : ℚ) *
              ∏ i : Fin m, (((T col).2 i).choose (p.2 i) : ℚ)) := by
        have hsub_sum : (∑ p : {p // p ∈ weightSimplex m q D},
              lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) =
            ∑ p ∈ weightSimplex m q D,
              (if ∀ i : Fin m, β.val i ≤ p.2 i then
                coeff_β β.val p.1 (fun i => p.2 i - β.val i)
              else 0) * ((intChoose ((T col).1 + (K : ℤ)) p.1 : ℚ) *
                ∏ i : Fin m, (((T col).2 i).choose (p.2 i) : ℚ)) := by
          refine sum_subtype_eq_sum (weightSimplex m q D) _ _ fun p => ?_
          dsimp only [lowCoeff, matEntry]
          push_cast; rfl
        rw [hsub_sum, ← Finset.sum_filter_add_sum_filter_not (weightSimplex m q D)
          (fun p => ∀ i : Fin m, β.val i ≤ p.2 i)]
        have h0 : (∑ p ∈ (weightSimplex m q D).filter (fun p => ¬ ∀ i : Fin m, β.val i ≤ p.2 i),
            (if ∀ i : Fin m, β.val i ≤ p.2 i then coeff_β β.val p.1 (fun i => p.2 i - β.val i) else 0) *
              ((intChoose ((T col).1 + (K : ℤ)) p.1 : ℚ) *
                ∏ i : Fin m, (((T col).2 i).choose (p.2 i) : ℚ))) = 0 :=
          Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      rw [hlhs_f]
      refine Finset.sum_bij (fun p _ => (p.1, fun i => p.2 i - β.val i)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpW, hle⟩
        have hw := (mem_weightSimplex hq1).mp hpW
        have hr_lt : p.1 < 2 * K + 1 := by
          have : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq1
          dsimp only [K] at *; omega
        have hτ_mem : (fun i => p.2 i - β.val i) ∈ TauBox := by
          simp only [TauBox, Fintype.mem_piFinset, Finset.mem_range]
          intro i
          have hi : p.2 i ≤ ∑ j : Fin m, p.2 j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          dsimp only [K] at *; omega
        have hadd : (fun i => β.val i + (p.2 i - β.val i)) = p.2 :=
          funext fun i => Nat.add_sub_of_le (hle i)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr_lt, hτ_mem⟩, ?_⟩
        dsimp only; rwa [hadd]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hle₁ := (Finset.mem_filter.mp hp₁).2
        have hle₂ := (Finset.mem_filter.mp hp₂).2
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        refine Prod.ext h1 (funext fun i => ?_)
        have hi := congrFun h2 i
        have := hle₁ i; have := hle₂ i; omega
      · intro rt hrt
        rcases Finset.mem_filter.mp hrt with ⟨_, hlt_D⟩
        refine ⟨(rt.1, fun i => β.val i + rt.2 i), Finset.mem_filter.mpr
          ⟨(mem_weightSimplex hq1).mpr hlt_D, fun i => Nat.le_add_right _ _⟩, ?_⟩
        exact Prod.ext rfl (funext fun i => Nat.add_sub_cancel_left _ _)
      · intro p hp
        have hle := (Finset.mem_filter.mp hp).2
        have hadd : ∀ i : Fin m, β.val i + (p.2 i - β.val i) = p.2 i :=
          fun i => Nat.add_sub_of_le (hle i)
        simp_rw [hadd]
    rw [hlow_eq]
    dsimp only [highSum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hlt : q * r + ∑ i : Fin m, (β.val i + τ i) < D
    · have hnot : ¬ D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) := not_le.mpr hlt
      simp [hlt, hnot]
    · have hge : D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) := not_lt.mp hlt
      simp [hlt, hge]
  let lowMat : Matrix {β // β ∈ simplexFin m D₁} {p // p ∈ weightSimplex m q D} ℚ :=
    Matrix.of fun β p => -lowCoeff β p
  let E_red : Matrix (RowSlab m q) (RowSlab m q) ℚ :=
    Matrix.fromBlocks 1 0 lowMat 1
  have hE_det : E_red.det = 1 := by
    dsimp only [E_red]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let M_rat : Matrix (RowSlab m q) (RowSlab m q) ℚ :=
    M_int.map (Int.castRingHom ℚ)
  let M_red : Matrix (RowSlab m q) (RowSlab m q) ℚ := E_red * M_rat
  have hM_red_det : M_red.det = (Δ : ℚ) := by
    dsimp only [M_red, M_rat, Δ]
    rw [Matrix.det_mul, hE_det, one_mul, matrix_map_det]; rfl
  have hM_red_inl : ∀ p col, M_red (Sum.inl p) col = (matEntry (Sum.inl p) (T col) : ℚ) := by
    intro p col
    dsimp only [M_red, M_rat, M_int]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : (∑ x : {p // p ∈ weightSimplex m q D},
          E_red (Sum.inl p) (Sum.inl x) *
            (matEntry (Sum.inl x) (T col) : ℚ)) = (matEntry (Sum.inl p) (T col) : ℚ) := by
      rw [Finset.sum_eq_single p]
      · simp [E_red]
      · intro x _ hne; simp [E_red, hne.symm]
      · intro h; exact absurd (Finset.mem_univ p) h
    have h2 : (∑ x : {β // β ∈ simplexFin m D₁},
          E_red (Sum.inl p) (Sum.inr x) *
            (matEntry (Sum.inr x) (T col) : ℚ)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [E_red]
    change (∑ x : {p // p ∈ weightSimplex m q D},
        E_red (Sum.inl p) (Sum.inl x) * (matEntry (Sum.inl x) (T col) : ℚ)) +
      (∑ x : {β // β ∈ simplexFin m D₁},
        E_red (Sum.inl p) (Sum.inr x) * (matEntry (Sum.inr x) (T col) : ℚ)) = _
    rw [h1, h2, add_zero]
  have hM_red_inr : ∀ β col, M_red (Sum.inr β) col = highSum β (T col) := by
    intro β col
    have hmul : M_red (Sum.inr β) col =
        (∑ p : {p // p ∈ weightSimplex m q D}, -lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ)) +
          (matEntry (Sum.inr β) (T col) : ℚ) := by
      dsimp only [M_red, M_rat, M_int]
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : (∑ p : {p // p ∈ weightSimplex m q D},
            E_red (Sum.inr β) (Sum.inl p) *
              (matEntry (Sum.inl p) (T col) : ℚ)) =
          ∑ p : {p // p ∈ weightSimplex m q D}, -lowCoeff β p * (matEntry (Sum.inl p) (T col) : ℚ) :=
        Finset.sum_congr rfl fun p _ => rfl
      have h2 : (∑ x : {β // β ∈ simplexFin m D₁},
            E_red (Sum.inr β) (Sum.inr x) *
              (matEntry (Sum.inr x) (T col) : ℚ)) = (matEntry (Sum.inr β) (T col) : ℚ) := by
        rw [Finset.sum_eq_single β]
        · simp [E_red]
        · intro x _ hne; simp [E_red, hne.symm]
        · intro h; exact absurd (Finset.mem_univ β) h
      change (∑ p : {p // p ∈ weightSimplex m q D},
          E_red (Sum.inr β) (Sum.inl p) * (matEntry (Sum.inl p) (T col) : ℚ)) +
        (∑ x : {β // β ∈ simplexFin m D₁},
          E_red (Sum.inr β) (Sum.inr x) * (matEntry (Sum.inr x) (T col) : ℚ)) = _
      rw [h1, h2]
    rw [hmul, ← hrow_split β col]
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib]; ring
  let f_den : Fin m → ℕ := fun i => ρ_star * w_den i
  have hf_den_pos : ∀ i : Fin m, 1 ≤ f_den i := fun i => Nat.mul_pos hρ_star_pos (hw_den_pos i)
  have hf_den_cop : ∀ i : Fin m, Nat.Coprime (f_den i) Q :=
    fun i => Nat.Coprime.mul_left hρ_star_cop (hw_cop i)
  have hf_sub1 : ∀ i : Fin m, f i - 1 = (f_num i : ℚ) * (Q : ℚ) / (f_den i : ℚ) := by
    intro i
    dsimp only [f, f_den]
    have hwd_ne : (w_den i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hw_den_pos i; omega)
    have hcong := hf_cong i
    push_cast
    calc (ρ i : ℚ) * w i / (ρ_star : ℚ) - 1
        = ((ρ i : ℚ) * w i - (ρ_star : ℚ)) / (ρ_star : ℚ) := by field_simp [hρs_ne]
      _ = ((f_num i : ℚ) * (Q : ℚ) / (w_den i : ℚ)) / (ρ_star : ℚ) := by rw [hcong]
      _ = (f_num i : ℚ) * (Q : ℚ) / ((ρ_star : ℚ) * (w_den i : ℚ)) := by
            field_simp [hρs_ne, hwd_ne]
  let U_den : ℕ :=
    γ_den * z_den ^ (2 * K) * (∏ i : Fin m, (w_den i) ^ K) * (∏ i : Fin m, (f_den i) ^ K)
  have hU_cop : Nat.Coprime U_den Q := by
    dsimp only [U_den]
    refine Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun i _ => (hf_den_cop i).pow_left K)
    refine Nat.Coprime.mul_left ?_ (Nat.Coprime.prod_left fun i _ => (hw_cop i).pow_left K)
    exact Nat.Coprime.mul_left hγ_cop (hz_cop.pow_left (2 * K))
  have hU_high : ∀ (β : {β // β ∈ simplexFin m D₁}) (col : RowSlab m q),
      ∃ z_int : ℤ, (U_den : ℚ) * M_red (Sum.inr β) col =
        (Q : ℚ) ^ (D - ∑ i : Fin m, β.val i) * (z_int : ℚ) := by
    intro β col
    rw [hM_red_inr, Finset.mul_sum]
    have hβ_lt : ∑ i : Fin m, β.val i < D₁ := mem_simplexFin.mp β.property
    have hβ_le_D : ∑ i : Fin m, β.val i ≤ D := by dsimp only [D₁] at hβ_lt; omega
    have hβ_i_le_K : ∀ i : Fin m, β.val i ≤ K := fun i => by
      have hi : β.val i ≤ ∑ j : Fin m, β.val j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [D₁, K] at *; omega
    have hterm_int : ∀ r ∈ Finset.range (2 * K + 1), ∀ τ ∈ TauBox,
        ∃ z_rt : ℤ,
          (U_den : ℚ) *
            (if D ≤ q * r + ∑ i : Fin m, (β.val i + τ i) then
              coeff_β β.val r τ *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ))
            else 0) =
          (Q : ℚ) ^ (D - ∑ i : Fin m, β.val i) * (z_rt : ℚ) := by
      intro r hr τ hτ
      by_cases hge : D ≤ q * r + ∑ i : Fin m, (β.val i + τ i)
      · simp only [hge, ↓reduceIte]
        have hr_le : r ≤ 2 * K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hτ_le : ∀ i : Fin m, τ i ≤ K := fun i =>
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hτ i))
        have hsum_ge : D - ∑ i : Fin m, β.val i ≤ q * r + ∑ i : Fin m, τ i := by
          rw [Finset.sum_add_distrib] at hge; omega
        set e_rem : ℕ := q * r + (∑ i : Fin m, τ i) - (D - ∑ i : Fin m, β.val i)
        let z_rt : ℤ :=
          γ_num * (z_den : ℤ) ^ (2 * K - r) * z_num ^ r *
            (∏ i : Fin m, (w_den i : ℤ) ^ (K - β.val i) * (w_num i) ^ (β.val i)) *
            (∏ i : Fin m, (f_den i : ℤ) ^ (K - τ i) * (f_num i) ^ (τ i)) *
            (ρ_star : ℤ) ^ (K - ∑ i : Fin m, β.val i) *
            (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℤ)) *
            (Q : ℤ) ^ e_rem *
            (intChoose ((T col).1 + (K : ℤ)) r *
              ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℤ))
        refine ⟨z_rt, ?_⟩
        have hγd_ne : (γ_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hzd_ne : (z_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hwd_ne : ∀ i : Fin m, (w_den i : ℚ) ≠ 0 :=
          fun i => Nat.cast_ne_zero.mpr (by have := hw_den_pos i; omega)
        have hfd_ne : ∀ i : Fin m, (f_den i : ℚ) ≠ 0 :=
          fun i => Nat.cast_ne_zero.mpr (by have := hf_den_pos i; omega)
        have hz_pow : (z_den : ℚ) ^ (2 * K) * (z - 1) ^ r =
            (z_den : ℚ) ^ (2 * K - r) * (z_num : ℚ) ^ r * (Q : ℚ) ^ (q * r) := by
          rw [hz_cong, div_pow, mul_pow, ← pow_mul]
          have hadd : (2 * K - r) + r = 2 * K := Nat.sub_add_cancel hr_le
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero r hzd_ne]
        have hw_pow : (∏ i : Fin m, ((w_den i : ℚ) ^ K)) * (∏ i : Fin m, (w i) ^ (β.val i)) =
            ∏ i : Fin m, ((w_den i : ℚ) ^ (K - β.val i) * (w_num i : ℚ) ^ (β.val i)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hw_eq i, div_pow]
          have hadd : (K - β.val i) + β.val i = K := Nat.sub_add_cancel (hβ_i_le_K i)
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero (β.val i) (hwd_ne i)]
        have hf_pow : (∏ i : Fin m, ((f_den i : ℚ) ^ K)) * (∏ i : Fin m, (f i - 1) ^ (τ i)) =
            (∏ i : Fin m, ((f_den i : ℚ) ^ (K - τ i) * (f_num i : ℚ) ^ (τ i))) *
              (Q : ℚ) ^ (∑ i : Fin m, τ i) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hf_sub1 i, div_pow, mul_pow]
          have hadd : (K - τ i) + τ i = K := Nat.sub_add_cancel (hτ_le i)
          conv_lhs => rw [← hadd, pow_add]
          field_simp [pow_ne_zero (τ i) (hfd_ne i)]
        have hQ_split : (Q : ℚ) ^ (q * r) * (Q : ℚ) ^ (∑ i : Fin m, τ i) =
            (Q : ℚ) ^ (D - ∑ i : Fin m, β.val i) * (Q : ℚ) ^ e_rem := by
          rw [← pow_add, ← pow_add]
          congr 1; dsimp only [e_rem]; omega
        have hγ_clear : (γ_den : ℚ) * γ = (γ_num : ℚ) := by
          dsimp only [γ]; field_simp [hγd_ne]
        dsimp only [U_den, coeff_β, z_rt]
        push_cast
        calc ((γ_den : ℚ) * (z_den : ℚ) ^ (2 * K) * (∏ i : Fin m, (w_den i : ℚ) ^ K) *
              (∏ i : Fin m, (f_den i : ℚ) ^ K)) *
              (γ * (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) * (∏ i : Fin m, w i ^ β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) * (z - 1) ^ r *
                (∏ i : Fin m, (f i - 1) ^ τ i) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)))
            = ((γ_den : ℚ) * γ) * ((z_den : ℚ) ^ (2 * K) * (z - 1) ^ r) *
                ((∏ i : Fin m, (w_den i : ℚ) ^ K) * (∏ i : Fin m, w i ^ β.val i)) *
                ((∏ i : Fin m, (f_den i : ℚ) ^ K) * (∏ i : Fin m, (f i - 1) ^ τ i)) *
                (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)) := by ring
          _ = (γ_num : ℚ) * ((z_den : ℚ) ^ (2 * K - r) * (z_num : ℚ) ^ r * (Q : ℚ) ^ (q * r)) *
                (∏ i : Fin m, ((w_den i : ℚ) ^ (K - β.val i) * (w_num i : ℚ) ^ β.val i)) *
                ((∏ i : Fin m, ((f_den i : ℚ) ^ (K - τ i) * (f_num i : ℚ) ^ τ i)) *
                  (Q : ℚ) ^ (∑ i : Fin m, τ i)) *
                (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)) := by
              rw [hγ_clear, hz_pow, hw_pow, hf_pow]
          _ = (γ_num : ℚ) * (z_den : ℚ) ^ (2 * K - r) * (z_num : ℚ) ^ r *
                (∏ i : Fin m, ((w_den i : ℚ) ^ (K - β.val i) * (w_num i : ℚ) ^ β.val i)) *
                (∏ i : Fin m, ((f_den i : ℚ) ^ (K - τ i) * (f_num i : ℚ) ^ τ i)) *
                (ρ_star : ℚ) ^ (K - ∑ i : Fin m, β.val i) *
                (∏ i : Fin m, ((β.val i + τ i).choose (β.val i) : ℚ)) *
                ((Q : ℚ) ^ (q * r) * (Q : ℚ) ^ (∑ i : Fin m, τ i)) *
                ((intChoose ((T col).1 + (K : ℤ)) r : ℚ) *
                  ∏ i : Fin m, (((T col).2 i).choose (β.val i + τ i) : ℚ)) := by ring
          _ = _ := by rw [hQ_split]; ring
      · simp only [hge, ↓reduceIte, mul_zero]
        exact ⟨0, by simp⟩
    let z_fn : ℕ → (Fin m → ℕ) → ℤ := fun r τ =>
      if hr : r ∈ Finset.range (2 * K + 1) then
        if hτ : τ ∈ TauBox then (hterm_int r hr τ hτ).choose else 0
      else 0
    refine ⟨∑ r ∈ Finset.range (2 * K + 1), ∑ τ ∈ TauBox, z_fn r τ, ?_⟩
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    dsimp only [z_fn]
    rw [dite_eq_left hr, dite_eq_left hτ]
    exact (hterm_int r hr τ hτ).choose_spec
  choose z_high hz_high using hU_high
  let M_Z : Matrix (RowSlab m q) (RowSlab m q) ℤ := Matrix.of fun row col =>
    match row with
    | Sum.inl p => (U_den : ℤ) * matEntry (Sum.inl p) (T col)
    | Sum.inr β => z_high β col
  let rowPowQ : RowSlab m q → ℕ := fun row =>
    match row with
    | Sum.inl _ => 0
    | Sum.inr β => D - ∑ i : Fin m, β.val i
  have hscaled_mat :
      ((U_den : ℚ) • M_red) =
        Matrix.diagonal (fun row => (Q : ℚ) ^ rowPowQ row) * M_Z.map (Int.castRingHom ℚ) := by
    ext row col
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.map_apply]
    cases row with
    | inl p =>
      rw [hM_red_inl]
      dsimp only [M_Z, rowPowQ, Matrix.of_apply]
      simp
    | inr β =>
      rw [hz_high β col]
      dsimp only [M_Z, rowPowQ, Matrix.of_apply]
      simp
  have hdet_eq_rat :
      (U_den : ℚ) ^ Fintype.card (RowSlab m q) * (Δ : ℚ) =
        (Q : ℚ) ^ (∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)) * (M_Z.det : ℚ) := by
    have h1 := congrArg Matrix.det hscaled_mat
    rw [Matrix.det_smul, hM_red_det, Matrix.det_mul, Matrix.det_diagonal,
        matrix_map_det] at h1
    have hprod_Q : (∏ row : RowSlab m q, (Q : ℚ) ^ rowPowQ row) =
        (Q : ℚ) ^ (∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)) := by
      rw [Fintype.prod_sum_type]
      have hinl : (∏ p : {p // p ∈ weightSimplex m q D}, (Q : ℚ) ^ rowPowQ (Sum.inl p)) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [rowPowQ]
      have hinr : (∏ β : {β // β ∈ simplexFin m D₁}, (Q : ℚ) ^ rowPowQ (Sum.inr β)) =
          (Q : ℚ) ^ (∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)) := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        exact sum_subtype_eq_sum (simplexFin m D₁) _ _ fun _ => rfl
      rw [hinl, one_mul, hinr]
    rw [hprod_Q] at h1
    exact h1
  set E_exp : ℕ := ∑ β ∈ simplexFin m D₁, (D - ∑ i : Fin m, β i)
  have hQ_dvd_Δ : Q ^ E_exp ∣ Δ.natAbs := by
    have hint_eq : (U_den : ℤ) ^ Fintype.card (RowSlab m q) * Δ =
        (Q : ℤ) ^ E_exp * M_Z.det := by exact_mod_cast hdet_eq_rat
    have hnat_eq : U_den ^ Fintype.card (RowSlab m q) * Δ.natAbs =
        Q ^ E_exp * M_Z.det.natAbs := by
      have h := congrArg Int.natAbs hint_eq
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    have hdvd_mul : Q ^ E_exp ∣ U_den ^ Fintype.card (RowSlab m q) * Δ.natAbs :=
      ⟨M_Z.det.natAbs, hnat_eq⟩
    have hcop_pow : Nat.Coprime (Q ^ E_exp) (U_den ^ Fintype.card (RowSlab m q)) :=
      ((hU_cop.symm).pow_left E_exp).pow_right _
    exact hcop_pow.dvd_of_dvd_mul_left hdvd_mul
  have hQ_le_absΔ : ((Q : ℝ) ^ E_exp) ≤ |(Δ : ℝ)| := by
    have hΔ_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ_ne
    have hle_nat : Q ^ E_exp ≤ Δ.natAbs := Nat.le_of_dvd hΔ_pos hQ_dvd_Δ
    have hle_r : ((Q ^ E_exp : ℕ) : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast hle_nat
    rw [Nat.cast_pow] at hle_r
    have habs_eq : (Δ.natAbs : ℝ) = |(Δ : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    linarith
  let rowBound : RowSlab m q → ℝ := fun row =>
    match row with
    | Sum.inl _ => (2 : ℝ) ^ (5 * D)
    | Sum.inr β => (2 : ℝ) ^ K * B_max * Real.exp (((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) * t)
  have hrowBound_nn : ∀ row, 0 ≤ rowBound row := by
    intro row; cases row <;> dsimp only [rowBound] <;> positivity
  have hEntry_le : ∀ row col : RowSlab m q, |(matEntry row (T col) : ℝ)| ≤ rowBound row := by
    intro row col
    have hs := hT_mem col
    rcases slabS_coord_bounds hs with ⟨hxK_nn, hn_le, hyK⟩
    cases row with
    | inl p =>
      dsimp only [matEntry, rowBound]
      push_cast
      rw [abs_mul, intChoose_of_nonneg hxK_nn, Int.cast_natCast,
          abs_of_nonneg (Nat.cast_nonneg _), Finset.abs_prod]
      have h1' : (((T col).1 + (K : ℤ)).toNat.choose p.val.1 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
        exact_mod_cast le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by omega) hn_le)
      have h2' : (∏ i : Fin m, |(((T col).2 i).choose (p.val.2 i) : ℝ)|) ≤ (2 : ℝ) ^ K := by
        have hch_prod : (∏ i : Fin m, ((T col).2 i).choose (p.val.2 i)) ≤ 2 ^ K := by
          calc ∏ i : Fin m, ((T col).2 i).choose (p.val.2 i)
              ≤ ∏ i : Fin m, 2 ^ ((T col).2 i) :=
                Finset.prod_le_prod fun i _ => Nat.choose_le_two_pow _ _
            _ = 2 ^ (∑ i : Fin m, (T col).2 i) := Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hyK
        have hcast_prod : (∏ i : Fin m, |(((T col).2 i).choose (p.val.2 i) : ℝ)|) =
            ((∏ i : Fin m, ((T col).2 i).choose (p.val.2 i) : ℕ) : ℝ) := by
          rw [Nat.cast_prod]
          exact Finset.prod_congr rfl fun i _ => abs_of_nonneg (Nat.cast_nonneg _)
        rw [hcast_prod]; exact_mod_cast hch_prod
      have h3K_le : 3 * K ≤ 5 * D := by dsimp only [K, D]; nlinarith
      calc (((T col).1 + (K : ℤ)).toNat.choose p.val.1 : ℝ) *
            (∏ i : Fin m, |(((T col).2 i).choose (p.val.2 i) : ℝ)|)
          ≤ (2 : ℝ) ^ (2 * K) * (2 : ℝ) ^ K :=
            mul_le_mul h1' h2' (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (3 * K) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (5 * D) := pow_le_pow_right₀ (by norm_num) h3K_le
    | inr β =>
      dsimp only [matEntry, rowBound]
      by_cases hle : ∀ i : Fin m, β.val i ≤ (T col).2 i
      · push_cast
        rw [abs_mul, abs_mul, abs_mul]
        have hb_le := hb_bound (T col) hs
        have hch_le : |(∏ i : Fin m, (((T col).2 i).choose (β.val i) : ℝ))| ≤ (2 : ℝ) ^ K := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
          have hch_prod : (∏ i : Fin m, ((T col).2 i).choose (β.val i)) ≤ 2 ^ K := by
            calc ∏ i : Fin m, ((T col).2 i).choose (β.val i)
                ≤ ∏ i : Fin m, 2 ^ ((T col).2 i) :=
                  Finset.prod_le_prod fun _ _ => Nat.choose_le_two_pow _ _
              _ = 2 ^ (∑ i : Fin m, (T col).2 i) := Finset.prod_pow_eq_pow_sum _ _ _
              _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hyK
          exact_mod_cast hch_prod
        have hρ1 : |((ρ_star : ℝ) ^ (K - ∑ i : Fin m, (T col).2 i))| ≤
            Real.exp (((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) * t) := by
          rw [abs_of_nonneg (by positivity), mul_comm, Real.exp_mul, Real.rpow_natCast]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hρ_star_le _
        have hρ2 : |(∏ i : Fin m, (ρ i : ℝ) ^ ((T col).2 i - β.val i))| ≤
            Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t) := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
          have hpr : ∏ i : Fin m, (ρ i : ℝ) ^ ((T col).2 i - β.val i) ≤
              ∏ i : Fin m, (Real.exp t) ^ ((T col).2 i - β.val i) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity)
              fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hρ_le i) _
          have hps : (∏ i : Fin m, (Real.exp t) ^ ((T col).2 i - β.val i)) =
              (Real.exp t) ^ (∑ i : Fin m, ((T col).2 i - β.val i)) :=
            Finset.prod_pow_eq_pow_sum _ _ _
          have hexp_pow : (Real.exp t) ^ (∑ i : Fin m, ((T col).2 i - β.val i)) =
              Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t) := by
            set S_diff : ℕ := ∑ i : Fin m, ((T col).2 i - β.val i)
            rw [mul_comm, Real.exp_mul, Real.rpow_natCast]
          linarith
        have hexp_eq : Real.exp (((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) * t) *
            Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t) =
            Real.exp (((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) * t) := by
          rw [← Real.exp_add]
          congr 1
          have hsum_add : (∑ i : Fin m, β.val i) + ∑ i : Fin m, ((T col).2 i - β.val i) =
              ∑ i : Fin m, (T col).2 i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
          have hnat_eq : (K - ∑ i : Fin m, (T col).2 i) + ∑ i : Fin m, ((T col).2 i - β.val i) =
              K - ∑ i : Fin m, β.val i := by omega
          have hcast : ((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) +
              ((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) =
              ((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) := by
            rw [← Nat.cast_add, hnat_eq]
          rw [← add_mul, hcast]
        calc |(b_val (T col) : ℝ)| * |(∏ i : Fin m, (((T col).2 i).choose (β.val i) : ℝ))| *
              |((ρ_star : ℝ) ^ (K - ∑ i : Fin m, (T col).2 i))| *
              |(∏ i : Fin m, (ρ i : ℝ) ^ ((T col).2 i - β.val i))|
            ≤ (B_max * (2 : ℝ) ^ K) *
              (Real.exp (((K - ∑ i : Fin m, (T col).2 i : ℕ) : ℝ) * t) *
                Real.exp (((∑ i : Fin m, ((T col).2 i - β.val i) : ℕ) : ℝ) * t)) := by
              have hp1 := mul_le_mul hb_le hch_le (abs_nonneg _) (by positivity)
              have hp2 := mul_le_mul hρ1 hρ2 (abs_nonneg _) (by positivity)
              have hp3 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
              linarith
          _ = (2 : ℝ) ^ K * B_max * Real.exp (((K - ∑ i : Fin m, β.val i : ℕ) : ℝ) * t) := by
              rw [hexp_eq]; ring
      · push Not at hle
        rcases hle with ⟨i₀, hi₀⟩
        have h0 : (∏ i : Fin m, (((T col).2 i).choose (β.val i) : ℤ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        rw [h0, mul_zero, zero_mul, zero_mul, Int.cast_zero, abs_zero]
        positivity
  let M_real : Matrix (RowSlab m q) (RowSlab m q) ℝ := M_int.map (Int.castRingHom ℝ)
  have hM_real_det : M_real.det = (Δ : ℝ) := by
    dsimp only [M_real, Δ]; rw [matrix_map_det]; rfl
  have habsΔ_raw : |(Δ : ℝ)| ≤ ((Fintype.card (RowSlab m q)).factorial : ℝ) *
      ∏ row : RowSlab m q, rowBound row := by
    rw [← hM_real_det]
    exact abs_det_le_factorial_mul_prod_row M_real rowBound hrowBound_nn hEntry_le
  have hprod_eq : (∏ row : RowSlab m q, rowBound row) =
      (2 : ℝ) ^ (5 * D * (weightSimplex m q D).card) *
        ((2 : ℝ) ^ (K * (simplexFin m D₁).card) * B_max ^ (simplexFin m D₁).card *
          Real.exp (((E_exp + (simplexFin m D₁).card * q : ℕ) : ℝ) * t)) := by
    rw [Fintype.prod_sum_type]
    have hinl : (∏ _p : {p // p ∈ weightSimplex m q D}, rowBound (Sum.inl _p)) =
        (2 : ℝ) ^ (5 * D * (weightSimplex m q D).card) := by
      dsimp only [rowBound]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
    have hinr : (∏ β : {β // β ∈ simplexFin m D₁}, rowBound (Sum.inr β)) =
        (2 : ℝ) ^ (K * (simplexFin m D₁).card) * B_max ^ (simplexFin m D₁).card *
          Real.exp (((E_exp + (simplexFin m D₁).card * q : ℕ) : ℝ) * t) := by
      dsimp only [rowBound]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_univ, Fintype.card_coe, ← pow_mul, ← Real.exp_sum, ← Finset.sum_mul]
      congr 2
      have hsub_sum : (∑ x : {β // β ∈ simplexFin m D₁}, ((K - ∑ i : Fin m, x.val i : ℕ) : ℝ)) =
          ∑ β ∈ simplexFin m D₁, ((K - ∑ i : Fin m, β i : ℕ) : ℝ) :=
        sum_subtype_eq_sum (simplexFin m D₁) _ _ fun _ => rfl
      rw [hsub_sum]
      have hnat_sum : ∑ β ∈ simplexFin m D₁, (K - ∑ i : Fin m, β i) =
          E_exp + (simplexFin m D₁).card * q := by
        dsimp only [E_exp]
        have h1 : ∀ β ∈ simplexFin m D₁, K - ∑ i : Fin m, β i = (D - ∑ i : Fin m, β i) + q := by
          intro β hβ
          have hlt := mem_simplexFin.mp hβ
          dsimp only [K, D₁] at *; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hcast_sum : (∑ β ∈ simplexFin m D₁, ((K - ∑ i : Fin m, β i : ℕ) : ℝ)) =
          ((E_exp + (simplexFin m D₁).card * q : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hnat_sum]
      rw [hcast_sum]
    rw [hinl, hinr]
  rw [hprod_eq] at habsΔ_raw
  have hN_eq : Fintype.card (RowSlab m q) =
      (weightSimplex m q D).card + (simplexFin m D₁).card := by
    dsimp only [RowSlab, D, D₁]
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hN₁_pos : 1 ≤ (simplexFin m D₁).card := by
    have hD₁_pos : 1 ≤ D₁ := by dsimp only [D₁]; omega
    have hzero_mem : (fun _ : Fin m => 0) ∈ simplexFin m D₁ := by
      rw [mem_simplexFin]; simp; omega
    exact Finset.card_pos.mpr ⟨_, hzero_mem⟩
  have hN₀_card : (weightSimplex m q D).card ≤ D * 2 ^ (D + m) := by
    calc (weightSimplex m q D).card
        ≤ (Finset.range D ×ˢ simplexFin m D).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = D * (simplexFin m D).card := by simp
      _ ≤ D * 2 ^ (D + m) := Nat.mul_le_mul_left D (card_simplexFin_le_two_pow m D)
  exact finishBound hm5 hq4 hQ hB_ge1 hN_eq hN₁_pos hN₀_card
    (card_simplexFin_le_two_pow m D₁) (card_weightSimplex_le_mul_two_pow_halfSimplex hq1)
    (meanWeight m D hD_pos) hQ_le_absΔ habsΔ_raw

end Pasten16
