import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.SieveQ2A

namespace Polymath246
noncomputable section
open Finset BigOperators


private lemma blk3_rpow_bounds {R : ℕ} (hR : 1 ≤ R) :
    (1 : ℝ) ≤ (R : ℝ) ^ ((24 : ℝ) / 25) ∧ (R : ℝ) ^ ((24 : ℝ) / 25) ≤ (R : ℝ) ^ ((26 : ℝ) / 25) ∧
    (R : ℝ) ^ ((26 : ℝ) / 25) * (R : ℝ) ^ ((24 : ℝ) / 25) = (R : ℝ) ^ 2 ∧
    (R : ℝ) ^ ((26 : ℝ) / 25) ≤ (R : ℝ) ^ 2 ∧ (R : ℝ) ^ ((24 : ℝ) / 25) ≤ (R : ℝ) := by
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < (R : ℝ) := by linarith
  refine ⟨Real.one_le_rpow hR1 (by norm_num), Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num), ?_, ?_, ?_⟩
  · rw [← Real.rpow_add hR0, show (26 : ℝ) / 25 + 24 / 25 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · calc (R : ℝ) ^ ((26 : ℝ) / 25) ≤ (R : ℝ) ^ (((2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ = (R : ℝ) ^ 2 := Real.rpow_natCast _ 2
  · calc (R : ℝ) ^ ((24 : ℝ) / 25) ≤ (R : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ = (R : ℝ) := Real.rpow_one _

private lemma blk3_R_facts {R : ℕ} (hR : 1 ≤ R) :
    1 ≤ Rminus R ∧ Rminus R ≤ Rplus R ∧ Rplus R * Rminus R ≤ R ^ 2 ∧ Rminus R * Rminus R ≤ R ^ 2 ∧
      Rplus R ≤ R ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := blk3_rpow_bounds hR
  have hRm_le : (Rminus R : ℝ) ≤ (R : ℝ) ^ ((24 : ℝ) / 25) := Nat.floor_le (by linarith)
  have hRp_le : (Rplus R : ℝ) ≤ (R : ℝ) ^ ((26 : ℝ) / 25) := Nat.floor_le (by linarith)
  have hRm_nn : (0 : ℝ) ≤ (Rminus R : ℝ) := Nat.cast_nonneg _
  have hRp_nn : (0 : ℝ) ≤ (Rplus R : ℝ) := Nat.cast_nonneg _
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  refine ⟨Nat.le_floor (by exact_mod_cast h1), Nat.le_floor (hRm_le.trans h2), ?_, ?_, ?_⟩
  · have hle : ((Rplus R * Rminus R : ℕ) : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by
      push_cast
      calc (Rplus R : ℝ) * (Rminus R : ℝ) ≤ (R : ℝ) ^ ((26 : ℝ) / 25) * (R : ℝ) ^ ((24 : ℝ) / 25) :=
            mul_le_mul hRp_le hRm_le hRm_nn (by positivity)
        _ = (R : ℝ) ^ 2 := h3
    exact_mod_cast hle
  · have hle : ((Rminus R * Rminus R : ℕ) : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by
      push_cast
      have hRmR : (Rminus R : ℝ) ≤ (R : ℝ) := hRm_le.trans h5
      nlinarith
    exact_mod_cast hle
  · have hle : ((Rplus R : ℕ) : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact hRp_le.trans h4
    exact_mod_cast hle

private lemma blk3_sqfH_ge_one {W Z : ℕ} (hZ : 1 ≤ Z) : (1 : ℝ) ≤ TZPS.sqfHarmonic W Z := by
  unfold TZPS.sqfHarmonic
  have h1 : (1 : ℕ) ∈ (Finset.Icc 1 Z).filter (fun d => Squarefree d ∧ Nat.Coprime d W) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hZ⟩, squarefree_one, Nat.coprime_one_left W⟩
  have h2 := Finset.single_le_sum (f := fun d => (1 : ℝ) / (d.totient : ℝ)) (fun _ _ => by positivity) h1
  simpa using h2

private lemma blk3_sqfH_mono {W Z1 Z2 : ℕ} (h : Z1 ≤ Z2) :
    TZPS.sqfHarmonic W Z1 ≤ TZPS.sqfHarmonic W Z2 := by
  unfold TZPS.sqfHarmonic
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hx1).1, (mem_Icc.mp hx1).2.trans h⟩, hx2⟩
  · intro _ _ _; positivity

private lemma blk3_Ym_bd {K R W : ℕ} (m : Fin K) (y : (Fin K → ℕ) → ℝ) {My : ℝ}
    (hy_bd : ∀ r, |y r| ≤ My) (a : Fin K → ℕ) :
    |blk3_Ym R W m y a| ≤ My * TZPS.sqfHarmonic W R := by
  unfold blk3_Ym
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show TZPS.sqfHarmonic W R = ∑ rm ∈ TZPS.CoordSqf R W, (1 : ℝ) / (rm.totient : ℝ) from rfl,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun rm _ => ?_
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (rm.totient : ℝ) by positivity), mul_one_div]
  exact div_le_div_of_nonneg_right (hy_bd _) (Nat.cast_nonneg _)

private lemma blk3_main_cmp {ι : Type*} (s : Finset ι) (u v w p2 p1 : ι → ℝ) {A B C : ℝ}
    (hp2 : ∀ a ∈ s, 0 < p2 a) (hp12 : ∀ a ∈ s, p2 a ≤ p1 a)
    (huv : ∀ a ∈ s, |u a - v a| ≤ A) (hv : ∀ a ∈ s, |v a| ≤ B) (hw : ∀ a ∈ s, |w a| ≤ C) :
    |(∑ a ∈ s, u a * w a / p2 a) - ∑ a ∈ s, v a * w a / p1 a| ≤
      A * C * (∑ a ∈ s, 1 / p2 a) + B * C * (∑ a ∈ s, (1 / p2 a - 1 / p1 a)) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  have h2 := hp2 a ha
  have hd : 0 ≤ 1 / p2 a - 1 / p1 a := sub_nonneg.mpr (one_div_le_one_div_of_le h2 (hp12 a ha))
  have hA : 0 ≤ A := (abs_nonneg _).trans (huv a ha)
  have heq : u a * w a / p2 a - v a * w a / p1 a =
      (u a - v a) * w a * (1 / p2 a) + v a * w a * (1 / p2 a - 1 / p1 a) := by
    rw [div_eq_mul_one_div (u a * w a), div_eq_mul_one_div (v a * w a)]; ring
  rw [heq]
  calc |(u a - v a) * w a * (1 / p2 a) + v a * w a * (1 / p2 a - 1 / p1 a)|
      ≤ |(u a - v a) * w a * (1 / p2 a)| + |v a * w a * (1 / p2 a - 1 / p1 a)| := abs_add_le _ _
    _ = |u a - v a| * |w a| * (1 / p2 a) + |v a| * |w a| * (1 / p2 a - 1 / p1 a) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr h2), abs_of_nonneg hd]
    _ ≤ A * C * (1 / p2 a) + B * C * (1 / p2 a - 1 / p1 a) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul (huv a ha) (hw a ha) (abs_nonneg _) hA)
            (one_div_pos.mpr h2).le
        · exact mul_le_mul_of_nonneg_right (mul_le_mul (hv a ha) (hw a ha) (abs_nonneg _)
            ((abs_nonneg _).trans (hv a ha))) hd

private lemma blk3_num_cross {MF S Sm H Dr P2 P5 A S1 Sd E1 E2 : ℝ}
    (hMF : 1 ≤ MF) (hS : 1 ≤ S) (hDr : 40000 ≤ Dr) (hSm : 0 ≤ Sm) (hSmS : Sm ≤ S)
    (hHp : H ^ 49 ≤ 2 * S ^ 49) (hP2 : 0 ≤ P2) (hP2u : P2 ≤ 40000 / Dr)
    (hP5u : P5 ≤ 800 / Dr) (hA : A ≤ 500 / Dr * MF * S)
    (hS1 : S1 ≤ H ^ 49) (hS10 : 0 ≤ S1) (hSd : Sd ≤ P5 * Sm ^ 49)
    (hE1 : E1 ≤ 2 * MF * S * MF * H ^ 49 * P2)
    (hE2 : E2 ≤ A * MF * S1 + MF * S * MF * Sd) :
    E1 + E2 ≤ 200000 * MF ^ 2 / Dr * S ^ 50 := by
  have hDpos : 0 < Dr := by linarith
  have hMF0 : 0 ≤ MF := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hS49 : 0 ≤ S ^ 49 := pow_nonneg hS0 49
  have hSm49 : Sm ^ 49 ≤ S ^ 49 := pow_le_pow_left₀ hSm hSmS 49
  have hc1 : 0 ≤ 2 * MF * S * MF := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMF0) hS0) hMF0
  have hc2 : 0 ≤ MF * S * MF := mul_nonneg (mul_nonneg hMF0 hS0) hMF0
  have h1 : E1 ≤ 2 * MF * S * MF * (2 * S ^ 49) * (40000 / Dr) :=
    hE1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hHp hc1) hP2u hP2
      (mul_nonneg hc1 (mul_nonneg (by norm_num) hS49)))
  have h2 : A * MF * S1 ≤ 500 / Dr * MF * S * MF * (2 * S ^ 49) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hA hMF0) (hS1.trans hHp) hS10
      (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hDpos.le) hMF0) hS0) hMF0)
  have h3 : MF * S * MF * Sd ≤ MF * S * MF * (800 / Dr * S ^ 49) :=
    mul_le_mul_of_nonneg_left (hSd.trans (mul_le_mul hP5u hSm49 (pow_nonneg hSm 49)
      (div_nonneg (by norm_num) hDpos.le))) hc2
  have e1 : 2 * MF * S * MF * (2 * S ^ 49) * (40000 / Dr) = 160000 * (MF ^ 2 * S ^ 50 / Dr) := by ring
  have e2 : 500 / Dr * MF * S * MF * (2 * S ^ 49) = 1000 * (MF ^ 2 * S ^ 50 / Dr) := by ring
  have e3 : MF * S * MF * (800 / Dr * S ^ 49) = 800 * (MF ^ 2 * S ^ 50 / Dr) := by ring
  have e4 : 200000 * MF ^ 2 / Dr * S ^ 50 = 200000 * (MF ^ 2 * S ^ 50 / Dr) := by ring
  have hX : 0 ≤ MF ^ 2 * S ^ 50 / Dr := div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hS0 50)) hDpos.le
  linarith

private lemma blk3_num_self {MF S Sm H Dr P2 P5 S1 Sd E1 E2 : ℝ}
    (hMF : 1 ≤ MF) (hS : 1 ≤ S) (hDr : 40000 ≤ Dr) (hSm : 0 ≤ Sm) (hSmS : Sm ≤ S)
    (hHp : H ^ 49 ≤ 2 * S ^ 49) (hP2 : 0 ≤ P2) (hP2u : P2 ≤ 40000 / Dr)
    (hP5u : P5 ≤ 800 / Dr) (hSd : Sd ≤ P5 * Sm ^ 49)
    (hE1 : E1 ≤ MF * MF * H ^ 49 * P2)
    (hE2 : E2 ≤ 0 * MF * S1 + MF * MF * Sd) :
    E1 + E2 ≤ 200000 * MF ^ 2 / Dr * S ^ 49 := by
  have hDpos : 0 < Dr := by linarith
  have hMF0 : 0 ≤ MF := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hS49 : 0 ≤ S ^ 49 := pow_nonneg hS0 49
  have hSm49 : Sm ^ 49 ≤ S ^ 49 := pow_le_pow_left₀ hSm hSmS 49
  have hc : 0 ≤ MF * MF := mul_nonneg hMF0 hMF0
  have h1 : E1 ≤ MF * MF * (2 * S ^ 49) * (40000 / Dr) :=
    hE1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hHp hc) hP2u hP2
      (mul_nonneg hc (mul_nonneg (by norm_num) hS49)))
  have h3 : MF * MF * Sd ≤ MF * MF * (800 / Dr * S ^ 49) :=
    mul_le_mul_of_nonneg_left (hSd.trans (mul_le_mul hP5u hSm49 (pow_nonneg hSm 49)
      (div_nonneg (by norm_num) hDpos.le))) hc
  have e1 : MF * MF * (2 * S ^ 49) * (40000 / Dr) = 80000 * (MF ^ 2 * S ^ 49 / Dr) := by ring
  have e3 : MF * MF * (800 / Dr * S ^ 49) = 800 * (MF ^ 2 * S ^ 49 / Dr) := by ring
  have e4 : 200000 * MF ^ 2 / Dr * S ^ 49 = 200000 * (MF ^ 2 * S ^ 49 / Dr) := by ring
  have hX : 0 ≤ MF ^ 2 * S ^ 49 / Dr := div_nonneg (mul_nonneg (sq_nonneg _) hS49) hDpos.le
  have e0 : 0 * MF * S1 = 0 := by ring
  linarith

/-! ### Bilinear Q2 bounds -/

private lemma blk3_pow_bd {ε c : ℝ} (hε : 0 ≤ ε) (n : ℕ) (hn : (n : ℝ) * ε ≤ 1 / 2)
    (hc : 2 * (n : ℝ) * ε ≤ c) : 0 ≤ (1 + ε) ^ n - 1 ∧ (1 + ε) ^ n - 1 ≤ c :=
  ⟨sub_nonneg.mpr (one_le_pow₀ (by linarith)), (blk3_pow_le hε n hn).trans hc⟩

private lemma blk3_numfacts {D : ℕ} (hD : 40000 ≤ D) :
    0 ≤ (1 + 8 / (D : ℝ)) ^ 2500 - 1 ∧ (1 + 8 / (D : ℝ)) ^ 2500 - 1 ≤ 40000 / (D : ℝ) ∧
      (1 + 8 / (D : ℝ)) ^ 50 - 1 ≤ 800 / (D : ℝ) ∧ (1 + 8 / (D : ℝ)) ^ 49 ≤ 2 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD40 : (40000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h8 : (0 : ℝ) ≤ 8 / (D : ℝ) := by positivity
  have k1 : ((2500 : ℕ) : ℝ) * (8 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hDpos (by norm_num)]; push_cast; linarith
  have k2 : 2 * ((2500 : ℕ) : ℝ) * (8 / (D : ℝ)) ≤ 40000 / (D : ℝ) := le_of_eq (by push_cast; ring)
  have k3 : ((50 : ℕ) : ℝ) * (8 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hDpos (by norm_num)]; push_cast; linarith
  have k4 : 2 * ((50 : ℕ) : ℝ) * (8 / (D : ℝ)) ≤ 800 / (D : ℝ) := le_of_eq (by push_cast; ring)
  have k5 : ((49 : ℕ) : ℝ) * (8 / (D : ℝ)) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hDpos (by norm_num)]; push_cast; linarith
  have k6 : 2 * ((49 : ℕ) : ℝ) * (8 / (D : ℝ)) ≤ 1 := by
    rw [show 2 * ((49 : ℕ) : ℝ) * (8 / (D : ℝ)) = 784 / (D : ℝ) by push_cast; ring, div_le_one hDpos]
    linarith
  have r1 := blk3_pow_bd h8 2500 k1 k2
  have r2 := blk3_pow_bd h8 50 k3 k4
  have r3 := blk3_pow_bd h8 49 k5 k6
  exact ⟨r1.1, r1.2, r2.2, (sub_le_iff_le_add.mp r3.2).trans_eq (by norm_num)⟩

private lemma blk3_Hp {R D : ℕ} (hR : 1 ≤ R) (hD : 40000 ≤ D) :
    (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 49 ≤
      2 * (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 49 := by
  obtain ⟨_, hRmp, -, -, -⟩ := blk3_R_facts hR
  have hSmS := blk3_sqfH_mono (W := TZPS.primorial D) hRmp
  have hH0 : 0 ≤ blk3_H2 (TZPS.primorial D) (Rminus R) := Finset.sum_nonneg fun _ _ => by positivity
  have hH_le := blk3_H2_le (R := Rminus R) (show 10 ≤ D by omega)
  have h8 : (0 : ℝ) ≤ 8 / (D : ℝ) := by positivity
  have h1 : blk3_H2 (TZPS.primorial D) (Rminus R) ≤
      (1 + 8 / (D : ℝ)) * TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) :=
    hH_le.trans (mul_le_mul_of_nonneg_left hSmS (by linarith))
  have h2 := pow_le_pow_left₀ hH0 h1 49
  rw [mul_pow] at h2
  have h3 := (blk3_numfacts hD).2.2.2
  have hS0 : 0 ≤ TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) := Finset.sum_nonneg fun _ _ => by positivity
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg hS0 49))

private lemma blk3_y_supp {R W : ℕ} (r : Fin 50 → ℕ) (hr : r ∉ TZPS.TupleBox 50 (Rplus R) W) :
    yWeight R W r = 0 := by
  unfold yWeight; exact ite_eq_right hr

private lemma blk3_y_bd {M_F : ℝ} (hMF : 1 ≤ M_F) (hF_bd : ∀ t : Fin 50 → ℝ, 0 ≤ FStep t ∧ FStep t ≤ M_F)
    {R W : ℕ} (r : Fin 50 → ℕ) : |yWeight R W r| ≤ M_F := by
  unfold yWeight; split_ifs
  · rw [abs_of_nonneg (hF_bd _).1]; exact (hF_bd _).2
  · rw [abs_zero]; linarith

private lemma blk3_zt_eq {R D : ℕ} (hR : 2 ≤ R) (hD : 10 ≤ D) (m : Fin 50) {a : Fin 50 → ℕ}
    (ha : a ∈ TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)) (ham : a m = 1) :
    blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) a = GStep m (tOf R a) := by
  have haT : a ∈ TminusM R (TZPS.primorial D) m := mem_filter.mpr ⟨ha, ham⟩
  have h := zTilde_eq_self (R := R) (D := D) hR hD m (Ytilde R (TZPS.primorial D) m 1)
    (fun b hb => by unfold Ytilde; exact ite_eq_right hb) haT
  have hY : Ytilde R (TZPS.primorial D) m 1 a = GStep m (tOf R a) := by
    unfold Ytilde; rw [ite_eq_left haT, one_mul]
  have hset : (TminusM R (TZPS.primorial D) m).filter (fun e => ∀ i : Fin 50, a i ∣ e i) =
      (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter
        (fun d => d m = 1 ∧ ∀ i : Fin 50, a i ∣ d i) := by
    ext e; simp only [TminusM, Tminus, mem_filter, and_assoc]
  rw [← hY, ← h, hset]
  rfl

private lemma blk3_zt_bd {M_F : ℝ} (hMF : 1 ≤ M_F)
    (hG_bd : ∀ (m : Fin 50) (t : Fin 50 → ℝ), 0 ≤ GStep m t ∧ GStep m t ≤ M_F)
    {R D : ℕ} (hR : 2 ≤ R) (hD : 10 ≤ D) (m : Fin 50) (a : Fin 50 → ℕ) :
    |blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) a| ≤ M_F := by
  by_cases ha : a ∈ TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D) ∧ a m = 1
  · rw [blk3_zt_eq hR hD m ha.1 ha.2, abs_of_nonneg (hG_bd m _).1]; exact (hG_bd m _).2
  · rw [blk3_zT_eq_zero m _ ha, abs_zero]; linarith

private lemma blk3_zp_app {M_F : ℝ} (hMF : 1 ≤ M_F)
    (hF_bd : ∀ t : Fin 50 → ℝ, 0 ≤ FStep t ∧ FStep t ≤ M_F)
    {R D : ℕ} (hR : 2 ≤ R) (hD : 40000 ≤ D) (m : Fin 50) {a : Fin 50 → ℕ}
    (ha : a ∈ TZPS.TupleBox 50 (Rplus R) (TZPS.primorial D)) (ham : a m = 1) :
    |blk3_zT (Rplus R) (TZPS.primorial D) m (lamWeight R (TZPS.primorial D)) a -
      Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)) a| ≤
      500 / (D : ℝ) * M_F * TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) := by
  obtain ⟨hRm1, hRmp, -, -, -⟩ := blk3_R_facts (show 1 ≤ R by omega)
  have h := blk3_zplus (K := 50) (R := Rplus R) (D := D) (hRm1.trans hRmp) (by omega) (by omega) m
    (yWeight R (TZPS.primorial D)) (fun r hr => blk3_y_supp r hr) (fun r => blk3_y_bd hMF hF_bd r) ha ham
  have e : (10 * ((50 : ℕ) : ℝ) / (D : ℝ)) = 500 / (D : ℝ) := by push_cast; ring
  rw [e] at h
  exact h

private lemma blk3_zp_bd {M_F : ℝ} (hMF : 1 ≤ M_F)
    (hF_bd : ∀ t : Fin 50 → ℝ, 0 ≤ FStep t ∧ FStep t ≤ M_F)
    {R D : ℕ} (hR : 2 ≤ R) (hD : 40000 ≤ D) (m : Fin 50) (a : Fin 50 → ℕ) :
    |blk3_zT (Rplus R) (TZPS.primorial D) m (lamWeight R (TZPS.primorial D)) a| ≤
      2 * M_F * TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) := by
  obtain ⟨hRm1, hRmp, -, -, -⟩ := blk3_R_facts (show 1 ≤ R by omega)
  have hS1 : 1 ≤ TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) := blk3_sqfH_ge_one (hRm1.trans hRmp)
  have hMF0 : 0 ≤ M_F := by linarith
  have hS0 : 0 ≤ M_F * TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) := mul_nonneg hMF0 (by linarith)
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD40 : (40000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  by_cases ha : a ∈ TZPS.TupleBox 50 (Rplus R) (TZPS.primorial D) ∧ a m = 1
  · have h1 := blk3_zp_app hMF hF_bd hR hD m ha.1 ha.2
    have h2 := blk3_Ym_bd (R := Rplus R) (W := TZPS.primorial D) m (yWeight R (TZPS.primorial D))
      (fun r => blk3_y_bd hMF hF_bd r) a
    have h3 : 500 / (D : ℝ) ≤ 1 := by rw [div_le_one hDpos]; linarith
    have h4 : 500 / (D : ℝ) * M_F * TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) ≤
        M_F * TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) := by
      rw [mul_assoc]; exact mul_le_of_le_one_left hS0 h3
    have h5 := abs_add_le (blk3_zT (Rplus R) (TZPS.primorial D) m (lamWeight R (TZPS.primorial D)) a -
      Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)) a)
      (Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)) a)
    rw [sub_add_cancel] at h5
    have h6 : |Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)) a| ≤
        M_F * TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R) := h2
    linarith
  · rw [blk3_zT_eq_zero m _ ha, abs_zero]; linarith

private lemma blk3_Tm_facts {R D : ℕ} (hD : 2 ≤ D) (m : Fin 50) :
    (∀ a ∈ (TZPS.TupleBox 50 R (TZPS.primorial D)).filter (fun e => e m = 1),
      (0 : ℝ) < ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)) ∧
    (∀ a ∈ (TZPS.TupleBox 50 R (TZPS.primorial D)).filter (fun e => e m = 1),
      ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ) ≤ ∏ i : Fin 50, ((a i).totient : ℝ)) := by
  have hc : ∀ a ∈ (TZPS.TupleBox 50 R (TZPS.primorial D)).filter (fun e => e m = 1),
      ∀ i, a i ∈ TZPS.CoordSqf R (TZPS.primorial D) := fun a ha i =>
    (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp ha).1).1) i
  exact ⟨fun a ha => Finset.prod_pos fun i _ => (blk3_coord_tot hD (hc a ha i)).1,
    fun a ha => TZPS.prod_le_prod_nonneg (fun i _ => (blk3_coord_tot hD (hc a ha i)).1.le)
      (fun i _ => (blk3_coord_tot hD (hc a ha i)).2)⟩

private lemma blk3_Q2_cross {M_F : ℝ} (hMF : 1 ≤ M_F)
    (hF_bd : ∀ t : Fin 50 → ℝ, 0 ≤ FStep t ∧ FStep t ≤ M_F)
    (hG_bd : ∀ (m : Fin 50) (t : Fin 50 → ℝ), 0 ≤ GStep m t ∧ GStep m t ≤ M_F)
    {R D : ℕ} (hR : 2 ≤ R) (hD : 40000 ≤ D) (m : Fin 50) :
    |Q2bilin (Rplus R) (Rminus R) (TZPS.primorial D) m
        (lamWeight R (TZPS.primorial D)) (lamTildeUnit R (TZPS.primorial D) m) -
      ∑ a ∈ TminusM R (TZPS.primorial D) m,
        Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)) a *
          GStep m (tOf R a) / (∏ i : Fin 50, ((a i).totient : ℝ))| ≤
      (200000 * M_F ^ 2 / (D : ℝ)) * (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 50 := by
  obtain ⟨hRm1, hRmp, -, -, -⟩ := blk3_R_facts (show 1 ≤ R by omega)
  have hRp1 : 1 ≤ Rplus R := hRm1.trans hRmp
  have hD10 : 10 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  have hD40 : (40000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  obtain ⟨hP2, hP2u, hP5u, -⟩ := blk3_numfacts hD
  have hp := blk3_Tm_facts (R := Rminus R) hD2 m
  have hT := blk3_sum_Tm_inv_tot2 (K := 50) (R := Rminus R) hD2 m
  have hdiff := blk3_sum_Tm_diff (K := 50) (R := Rminus R) hD10 m
  have hS10 : 0 ≤ ∑ a ∈ (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1),
      (1 : ℝ) / (∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)) :=
    Finset.sum_nonneg fun a ha => (one_div_pos.mpr (hp.1 a ha)).le
  rw [show (50 : ℕ) - 1 = 49 from rfl] at hT hdiff
  have hexp1 : Q2bilin (Rplus R) (Rminus R) (TZPS.primorial D) m
      (lamWeight R (TZPS.primorial D)) (lamTildeUnit R (TZPS.primorial D) m) =
      ∑ gs ∈ blk3_Tup2 50 (Rplus R) (TZPS.primorial D) m,
        blk3_coef gs * (blk3_zT (Rplus R) (TZPS.primorial D) m (lamWeight R (TZPS.primorial D)) (blk3_tA gs) *
          blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) (blk3_tB gs)) :=
    blk3_expand (lam1 := lamWeight R (TZPS.primorial D)) (lam2 := lamTildeUnit R (TZPS.primorial D) m)
      hRp1 le_rfl hRmp (fun c hc => blk3_odd hD2 hc) m
  have hmo := blk3_main_off (K := 50) hRp1 hRmp hD10 m
    (blk3_zT (Rplus R) (TZPS.primorial D) m (lamWeight R (TZPS.primorial D)))
    (blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m))
    (blk3_zp_bd hMF hF_bd hR hD m) (blk3_zt_bd hMF hG_bd hR hD10 m) (fun a ha => blk3_zT_eq_zero m _ ha)
  rw [show (50 : ℕ) - 1 = 49 from rfl, show (50 : ℕ) * 50 = 2500 from rfl] at hmo
  have hmain : (∑ a ∈ (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1),
      blk3_zT (Rplus R) (TZPS.primorial D) m (lamWeight R (TZPS.primorial D)) a *
        blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) a /
          (∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ))) =
      ∑ a ∈ (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1),
        blk3_zT (Rplus R) (TZPS.primorial D) m (lamWeight R (TZPS.primorial D)) a *
          GStep m (tOf R a) / (∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)) :=
    Finset.sum_congr rfl fun a ha => by rw [blk3_zt_eq hR hD10 m (mem_filter.mp ha).1 (mem_filter.mp ha).2]
  rw [hmain] at hmo
  have hcmp := blk3_main_cmp ((TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1))
    (blk3_zT (Rplus R) (TZPS.primorial D) m (lamWeight R (TZPS.primorial D)))
    (Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)))
    (fun a => GStep m (tOf R a)) (fun a => ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ))
    (fun a => ∏ i : Fin 50, ((a i).totient : ℝ))
    (A := 500 / (D : ℝ) * M_F * TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R))
    (B := M_F * TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) (C := M_F) hp.1 hp.2
    (fun a ha => blk3_zp_app hMF hF_bd hR hD m (blk3_TB_mono hRmp (mem_filter.mp ha).1) (mem_filter.mp ha).2)
    (fun a _ => blk3_Ym_bd (R := Rplus R) (W := TZPS.primorial D) m (yWeight R (TZPS.primorial D))
      (fun r => blk3_y_bd hMF hF_bd r) a)
    (fun a _ => by rw [abs_of_nonneg (hG_bd m _).1]; exact (hG_bd m _).2)
  have htri := abs_sub_le
    (∑ gs ∈ blk3_Tup2 50 (Rplus R) (TZPS.primorial D) m,
        blk3_coef gs * (blk3_zT (Rplus R) (TZPS.primorial D) m (lamWeight R (TZPS.primorial D)) (blk3_tA gs) *
          blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) (blk3_tB gs)))
    (∑ a ∈ (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1),
        blk3_zT (Rplus R) (TZPS.primorial D) m (lamWeight R (TZPS.primorial D)) a *
          GStep m (tOf R a) / (∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)))
    (∑ a ∈ (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1),
        Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)) a *
          GStep m (tOf R a) / (∏ i : Fin 50, ((a i).totient : ℝ)))
  have hfin := blk3_num_cross hMF (blk3_sqfH_ge_one hRp1) hD40
    (Finset.sum_nonneg fun _ _ => by positivity) (blk3_sqfH_mono hRmp) (blk3_Hp (show 1 ≤ R by omega) hD)
    hP2 hP2u hP5u le_rfl hT hS10 hdiff hmo hcmp
  rw [hexp1]
  exact htri.trans hfin

private lemma blk3_Q2_self {M_F : ℝ} (hMF : 1 ≤ M_F)
    (hG_bd : ∀ (m : Fin 50) (t : Fin 50 → ℝ), 0 ≤ GStep m t ∧ GStep m t ≤ M_F)
    {R D : ℕ} (hR : 2 ≤ R) (hD : 40000 ≤ D) (m : Fin 50) :
    |Q2bilin (Rminus R) (Rminus R) (TZPS.primorial D) m
        (lamTildeUnit R (TZPS.primorial D) m) (lamTildeUnit R (TZPS.primorial D) m) -
      Dsqf49 R (TZPS.primorial D) m| ≤
      (200000 * M_F ^ 2 / (D : ℝ)) * (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 49 := by
  obtain ⟨hRm1, hRmp, -, -, -⟩ := blk3_R_facts (show 1 ≤ R by omega)
  have hRp1 : 1 ≤ Rplus R := hRm1.trans hRmp
  have hD10 : 10 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  have hD40 : (40000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  obtain ⟨hP2, hP2u, hP5u, -⟩ := blk3_numfacts hD
  have hp := blk3_Tm_facts (R := Rminus R) hD2 m
  have hdiff := blk3_sum_Tm_diff (K := 50) (R := Rminus R) hD10 m
  rw [show (50 : ℕ) - 1 = 49 from rfl] at hdiff
  have hexp2 : Q2bilin (Rminus R) (Rminus R) (TZPS.primorial D) m
      (lamTildeUnit R (TZPS.primorial D) m) (lamTildeUnit R (TZPS.primorial D) m) =
      ∑ gs ∈ blk3_Tup2 50 (Rplus R) (TZPS.primorial D) m,
        blk3_coef gs * (blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) (blk3_tA gs) *
          blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) (blk3_tB gs)) :=
    blk3_expand (lam1 := lamTildeUnit R (TZPS.primorial D) m) (lam2 := lamTildeUnit R (TZPS.primorial D) m)
      hRp1 hRmp hRmp (fun c hc => blk3_odd hD2 hc) m
  have hmo := blk3_main_off (K := 50) hRp1 hRmp hD10 m
    (blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m))
    (blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m))
    (blk3_zt_bd hMF hG_bd hR hD10 m) (blk3_zt_bd hMF hG_bd hR hD10 m) (fun a ha => blk3_zT_eq_zero m _ ha)
  rw [show (50 : ℕ) - 1 = 49 from rfl, show (50 : ℕ) * 50 = 2500 from rfl] at hmo
  have hmain : (∑ a ∈ (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1),
      blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) a *
        blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) a /
          (∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ))) =
      ∑ a ∈ (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1),
        GStep m (tOf R a) * GStep m (tOf R a) / (∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)) :=
    Finset.sum_congr rfl fun a ha => by rw [blk3_zt_eq hR hD10 m (mem_filter.mp ha).1 (mem_filter.mp ha).2]
  rw [hmain] at hmo
  have hG_abs : ∀ a, |GStep m (tOf R a)| ≤ M_F := fun a => by
    rw [abs_of_nonneg (hG_bd m _).1]; exact (hG_bd m _).2
  have hcmp := blk3_main_cmp ((TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1))
    (fun a => GStep m (tOf R a)) (fun a => GStep m (tOf R a))
    (fun a => GStep m (tOf R a)) (fun a => ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ))
    (fun a => ∏ i : Fin 50, ((a i).totient : ℝ)) (A := 0) (B := M_F) (C := M_F) hp.1 hp.2
    (fun a _ => by rw [sub_self, abs_zero]) (fun a _ => hG_abs a) (fun a _ => hG_abs a)
  have hD49 : Dsqf49 R (TZPS.primorial D) m =
      ∑ a ∈ (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1),
        GStep m (tOf R a) * GStep m (tOf R a) / (∏ i : Fin 50, ((a i).totient : ℝ)) := by
    unfold Dsqf49 TminusM Tminus
    exact Finset.sum_congr rfl fun a _ => by rw [sq]
  have htri := abs_sub_le
    (∑ gs ∈ blk3_Tup2 50 (Rplus R) (TZPS.primorial D) m,
        blk3_coef gs * (blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) (blk3_tA gs) *
          blk3_zT (Rminus R) (TZPS.primorial D) m (lamTildeUnit R (TZPS.primorial D) m) (blk3_tB gs)))
    (∑ a ∈ (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1),
        GStep m (tOf R a) * GStep m (tOf R a) / (∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)))
    (∑ a ∈ (TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).filter (fun e => e m = 1),
        GStep m (tOf R a) * GStep m (tOf R a) / (∏ i : Fin 50, ((a i).totient : ℝ)))
  have hfin := blk3_num_self hMF (blk3_sqfH_ge_one hRp1) hD40
    (Finset.sum_nonneg fun _ _ => by positivity) (blk3_sqfH_mono hRmp) (blk3_Hp (show 1 ≤ R by omega) hD)
    hP2 hP2u hP5u hdiff hmo hcmp
  rw [hexp2, hD49]
  exact htri.trans hfin

/-- Bilinear Q2 diagonalization bounds (cross term and self term) with L1 phi2-vs-phi replacement. -/
theorem Q2_bilin_bounds_eta (M_F : ℝ) (hMF : 1 ≤ M_F)
    (hF_bd : ∀ t : Fin 50 → ℝ, 0 ≤ FStep t ∧ FStep t ≤ M_F)
    (hG_bd : ∀ (m : Fin 50) (t : Fin 50 → ℝ), 0 ≤ GStep m t ∧ GStep m t ≤ M_F) :
    ∃ (C2 : ℝ) (D0 : ℕ), 0 < C2 ∧ 20 ≤ D0 ∧
      ∀ (R D : ℕ), 2 ≤ R → D0 ≤ D → ∀ (m : Fin 50),
        |Q2bilin (Rplus R) (Rminus R) (TZPS.primorial D) m
            (lamWeight R (TZPS.primorial D)) (lamTildeUnit R (TZPS.primorial D) m) -
          ∑ a ∈ TminusM R (TZPS.primorial D) m,
            Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)) a *
              GStep m (tOf R a) / (∏ i : Fin 50, ((a i).totient : ℝ))| ≤
          (C2 / (D : ℝ)) * (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 50 ∧
        |Q2bilin (Rminus R) (Rminus R) (TZPS.primorial D) m
            (lamTildeUnit R (TZPS.primorial D) m) (lamTildeUnit R (TZPS.primorial D) m) -
          Dsqf49 R (TZPS.primorial D) m| ≤
          (C2 / (D : ℝ)) * (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 49 := by
  refine ⟨200000 * M_F ^ 2, 40000, by positivity, by norm_num, ?_⟩
  intro R D hR hD m
  exact ⟨blk3_Q2_cross hMF hF_bd hG_bd hR hD m, blk3_Q2_self hMF hG_bd hR hD m⟩

/-! ### GRH evaluation of the bilinear prime-weighted sum -/

private lemma blk3_grh_bilin {K R1 R2 D X v0 Sq : ℕ} {h : Fin K → ℕ}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin K, h i ≤ D)
    (hX3 : 3 ≤ X) (hhX : ∀ i : Fin K, h i ≤ X)
    (m : Fin K) (hv0_cop : Nat.Coprime (v0 + h m) (TZPS.primorial D))
    (hR12 : R1 * R2 ≤ Sq)
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (lam1 lam2 : (Fin K → ℕ) → ℝ) {B1 B2 : ℝ} (hB1_nn : 0 ≤ B1) (hB2_nn : 0 ≤ B2)
    (hB1 : ∀ d ∈ TZPS.TupleBox K R1 (TZPS.primorial D), |lam1 d| ≤ B1)
    (hB2 : ∀ e ∈ TZPS.TupleBox K R2 (TZPS.primorial D), |lam2 e| ≤ B2) :
    |(∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D),
        ArithmeticFunction.vonMangoldt (n + h m) *
          ((∑ d ∈ (TZPS.TupleBox K R1 (TZPS.primorial D)).filter (fun d => d m = 1),
              if ∀ i : Fin K, d i ∣ n + h i then lam1 d else 0) *
            (∑ e ∈ (TZPS.TupleBox K R2 (TZPS.primorial D)).filter (fun e => e m = 1),
              if ∀ i : Fin K, e i ∣ n + h i then lam2 e else 0))) -
      ((X : ℝ) / ((TZPS.primorial D).totient : ℝ)) *
        (∑ d ∈ (TZPS.TupleBox K R1 (TZPS.primorial D)).filter (fun d => d m = 1),
          ∑ e ∈ (TZPS.TupleBox K R2 (TZPS.primorial D)).filter (fun e => e m = 1),
            if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              lam1 d * lam2 e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0)| ≤
      ((TZPS.TupleBox K R1 (TZPS.primorial D)).card : ℝ) *
        ((TZPS.TupleBox K R2 (TZPS.primorial D)).card : ℝ) * (B1 * B2) *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) *
          (Real.log (6 * (TZPS.primorial D : ℝ) * (Sq : ℝ) * (X : ℝ))) ^ 2) := by
  set W := TZPS.primorial D
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hexp : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W),
        ArithmeticFunction.vonMangoldt (n + h m) *
          ((∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
              if ∀ i : Fin K, d i ∣ n + h i then lam1 d else 0) *
            (∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
              if ∀ i : Fin K, e i ∣ n + h i then lam2 e else 0))) =
      ∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
        ∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
          lam1 d * lam2 e *
            ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∧
              ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i), ArithmeticFunction.vonMangoldt (n + h m) := by
    have hpt : ∀ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W),
        ArithmeticFunction.vonMangoldt (n + h m) *
          ((∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
              if ∀ i : Fin K, d i ∣ n + h i then lam1 d else 0) *
            (∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
              if ∀ i : Fin K, e i ∣ n + h i then lam2 e else 0)) =
        ∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
          ∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
            if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i then
              lam1 d * lam2 e * ArithmeticFunction.vonMangoldt (n + h m)
            else 0 := fun n _ => by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hiff : ((∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i :=
        ⟨fun ⟨h1, h2⟩ i => Nat.lcm_dvd (h1 i) (h2 i),
         fun h => ⟨fun i => (Nat.dvd_lcm_left _ _).trans (h i), fun i => (Nat.dvd_lcm_right _ _).trans (h i)⟩⟩
      by_cases hd : ∀ i, d i ∣ n + h i
      · by_cases he : ∀ i, e i ∣ n + h i
        · rw [ite_eq_left hd, ite_eq_left he, ite_eq_left (hiff.mp ⟨hd, he⟩)]; ring
        · have hnl : ¬ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i := fun h => he (hiff.mpr h).2
          rw [ite_eq_right he, ite_eq_right hnl, mul_zero, mul_zero]
      · have hnl : ¬ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i := fun h => hd (hiff.mpr h).1
        rw [ite_eq_right hd, ite_eq_right hnl, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
    ext n; simp only [mem_filter]; tauto
  rw [hexp]
  have hQ2_mul : ((X : ℝ) / (W.totient : ℝ)) *
        (∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
          ∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
            if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              lam1 d * lam2 e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0) =
      ∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
        ∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
          ((X : ℝ) / (W.totient : ℝ)) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            lam1 d * lam2 e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hQ2_mul, ← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
      ∀ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
      |lam1 d * lam2 e * (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∧
          ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i), ArithmeticFunction.vonMangoldt (n + h m)) -
        (X : ℝ) / (W.totient : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam1 d * lam2 e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0)| ≤
      B1 * B2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) *
        (Real.log (6 * (W : ℝ) * (Sq : ℝ) * (X : ℝ))) ^ 2) := by
    intro d hd e he
    have hd_tb := (mem_filter.mp hd).1
    have hdm := (mem_filter.mp hd).2
    have he_tb := (mem_filter.mp he).1
    have hem := (mem_filter.mp he).2
    have hd' := TZPS.mem_SqfTupleBox_iff.mp (mem_filter.mp hd_tb).1
    have he' := TZPS.mem_SqfTupleBox_iff.mp (mem_filter.mp he_tb).1
    have hlam_bd : |lam1 d * lam2 e| ≤ B1 * B2 := by
      rw [abs_mul]; exact mul_le_mul (hB1 d hd_tb) (hB2 e he_tb) (abs_nonneg _) hB1_nn
    split_ifs with hcop
    · have hd_pair := TZPS.pairwise_coprime_of_squarefree_prod (mem_filter.mp hd_tb).2.1
      have he_pair := TZPS.pairwise_coprime_of_squarefree_prod (mem_filter.mp he_tb).2.1
      have hL_pos : ∀ i : Fin K, 1 ≤ Nat.lcm (d i) (e i) := fun i =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd' i).2.2.1.ne_zero (he' i).2.2.1.ne_zero)
      have hL_copW : ∀ i : Fin K, Nat.Coprime (Nat.lcm (d i) (e i)) W := fun i =>
        ((hd' i).2.2.2.mul_left (he' i).2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hL_pair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (Nat.lcm (d u) (e u)) (Nat.lcm (d v) (e v)) :=
        fun u v hne =>
          (((hd_pair u v hne).mul_right (hcop u v hne)).mul_left
            ((hcop v u hne.symm).symm.mul_right (he_pair u v hne))).coprime_dvd_left
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
            |>.coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      obtain ⟨a, ha_lt, ha⟩ := TZPS.crt_shifted_system hW_pos v0 h (fun i => Nat.lcm (d i) (e i))
        hL_pos hL_copW hL_pair
      set Q := W * ∏ i : Fin K, Nat.lcm (d i) (e i)
      have hQ_pos : 1 ≤ Q := Nat.mul_pos hW_pos (Finset.prod_pos fun i _ => hL_pos i)
      have ha_props := (ha a).mpr (Nat.mod_eq_of_lt ha_lt)
      have hLm : Nat.lcm (d m) (e m) = 1 := by rw [hdm, hem]; simp
      have ha_cop : Nat.Coprime (a + h m) Q :=
        TZPS.coprime_shift_of_crt hinj hbd m hLm hv0_cop hL_copW ha_props.1 ha_props.2
      have hfeq : (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∧
          ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i) =
          (Finset.Icc X (2 * X)).filter (fun n => n % Q = a) := by
        ext n; simp only [mem_filter, ha n]
      rw [hfeq]
      have hgrh_Q := TZPS.sum_vonMangoldt_Icc_mod_approx hC_grh hgrh hQ_pos ha_lt ha_cop hX3 (hhX m)
      have hQ_tot : (Q.totient : ℝ) = (W.totient : ℝ) * ∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ) := by
        have hcop_W : Nat.Coprime W (∏ i : Fin K, Nat.lcm (d i) (e i)) :=
          Nat.Coprime.prod_right fun i _ => (hL_copW i).symm
        have htot_prod : ∀ U : Finset (Fin K), (∏ i ∈ U, Nat.lcm (d i) (e i)).totient =
            ∏ i ∈ U, (Nat.lcm (d i) (e i)).totient := by
          intro U; induction U using Finset.induction_on with
          | empty => simp
          | insert i U hi ih =>
            rw [Finset.prod_insert hi, Finset.prod_insert hi,
                Nat.totient_mul (Nat.Coprime.prod_right fun j hj => hL_pair i j (fun h => hi (h ▸ hj))), ih]
        dsimp only [Q]
        rw [Nat.totient_mul hcop_W, htot_prod Finset.univ]; push_cast; rfl
      have hQ_le : Q ≤ W * Sq := by
        dsimp only [Q]
        refine Nat.mul_le_mul_left W ?_
        have h1 : (∏ i : Fin K, Nat.lcm (d i) (e i)) ≤ ∏ i : Fin K, (d i * e i) :=
          Finset.prod_le_prod fun i _ => Nat.le_of_dvd (Nat.mul_pos (hd' i).1 (he' i).1)
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        rw [Finset.prod_mul_distrib] at h1
        exact h1.trans ((Nat.mul_le_mul (mem_filter.mp hd_tb).2.2 (mem_filter.mp he_tb).2.2).trans hR12)
      have hlog_Q : Real.log (6 * (Q : ℝ) * (X : ℝ)) ≤ Real.log (6 * (W : ℝ) * (Sq : ℝ) * (X : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have hQR : (Q : ℝ) ≤ (W : ℝ) * (Sq : ℝ) := by exact_mod_cast hQ_le
        have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
        nlinarith
      have hlog_Q_nn : 0 ≤ Real.log (6 * (Q : ℝ) * (X : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
        have h2 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
        exact Real.log_nonneg (by nlinarith)
      have herr_le : 1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (Q : ℝ) * (X : ℝ))) ^ 2 ≤
          1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (Sq : ℝ) * (X : ℝ))) ^ 2 := by
        have hsq := pow_le_pow_left₀ hlog_Q_nn hlog_Q 2
        have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C_grh * Real.sqrt (3 * (X : ℝ)))
        linarith
      have hre : lam1 d * lam2 e * (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a),
            ArithmeticFunction.vonMangoldt (n + h m)) -
          (X : ℝ) / (W.totient : ℝ) * (lam1 d * lam2 e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))) =
          (lam1 d * lam2 e) * ((∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a),
            ArithmeticFunction.vonMangoldt (n + h m)) - (X : ℝ) / (Q.totient : ℝ)) := by
        rw [hQ_tot]; ring
      rw [hre, abs_mul]
      exact mul_le_mul hlam_bd (hgrh_Q.trans herr_le) (abs_nonneg _) (mul_nonneg hB1_nn hB2_nn)
    · rw [mul_zero, sub_zero]
      have hemp : (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∧
          ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro n _ ⟨_, hnd⟩
        apply hcop; intro u v hne
        exact TZPS.coprime_of_dvd_shifted hinj hbd hne ((Nat.dvd_lcm_left _ _).trans (hnd u))
          ((Nat.dvd_lcm_right _ _).trans (hnd v)) (hd' u).2.2.2
      rw [hemp, Finset.sum_empty, mul_zero, abs_zero]
      positivity
  have hsum1 : (∑ d ∈ (TZPS.TupleBox K R1 W).filter (fun d => d m = 1),
        |∑ e ∈ (TZPS.TupleBox K R2 W).filter (fun e => e m = 1),
          (lam1 d * lam2 e * (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∧
              ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i), ArithmeticFunction.vonMangoldt (n + h m)) -
            (X : ℝ) / (W.totient : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              lam1 d * lam2 e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0))|) ≤
      (((TZPS.TupleBox K R1 W).filter (fun d => d m = 1)).card : ℝ) *
        (((TZPS.TupleBox K R2 W).filter (fun e => e m = 1)).card : ℝ) *
        (B1 * B2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) *
          (Real.log (6 * (W : ℝ) * (Sq : ℝ) * (X : ℝ))) ^ 2)) := by
    have hstep := Finset.sum_le_sum fun d hd => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e he => hterm d hd e he)
    refine hstep.trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  refine hsum1.trans ?_
  have hc1 : (((TZPS.TupleBox K R1 W).filter (fun d => d m = 1)).card : ℝ) ≤ ((TZPS.TupleBox K R1 W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hc2 : (((TZPS.TupleBox K R2 W).filter (fun e => e m = 1)).card : ℝ) ≤ ((TZPS.TupleBox K R2 W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hE : 0 ≤ B1 * B2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) *
      (Real.log (6 * (W : ℝ) * (Sq : ℝ) * (X : ℝ))) ^ 2) := by positivity
  calc (((TZPS.TupleBox K R1 W).filter (fun d => d m = 1)).card : ℝ) *
        (((TZPS.TupleBox K R2 W).filter (fun e => e m = 1)).card : ℝ) *
        (B1 * B2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) *
          (Real.log (6 * (W : ℝ) * (Sq : ℝ) * (X : ℝ))) ^ 2))
      ≤ ((TZPS.TupleBox K R1 W).card : ℝ) * ((TZPS.TupleBox K R2 W).card : ℝ) *
        (B1 * B2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) *
          (Real.log (6 * (W : ℝ) * (Sq : ℝ) * (X : ℝ))) ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hE
    _ = _ := by ring

/-! ### Polylogarithmic bounds on the weights -/

private lemma blk3_sqfH_W_le {W u : ℕ} : TZPS.sqfHarmonic W u ≤ TZPS.sqfHarmonic 1 u := by
  unfold TZPS.sqfHarmonic
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hx1, hx2, -⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx1, hx2, Nat.coprime_one_right _⟩
  · intro _ _ _; positivity

private lemma blk3_lamT_bd {M_F : ℝ} (hMF : 1 ≤ M_F)
    (hG_bd : ∀ (m : Fin 50) (t : Fin 50 → ℝ), 0 ≤ GStep m t ∧ GStep m t ≤ M_F)
    {R D : ℕ} (hR : 2 ≤ R) (hD : 10 ≤ D) (m : Fin 50) (e : Fin 50 → ℕ) :
    |lamTildeUnit R (TZPS.primorial D) m e| ≤ M_F * (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 99 := by
  obtain ⟨hRm1, -, -, -, -⟩ := blk3_R_facts (show 1 ≤ R by omega)
  have hD2 : 2 ≤ D := by omega
  have hMF0 : 0 ≤ M_F := by linarith
  have hH1 : 1 ≤ blk3_H2 (TZPS.primorial D) (Rminus R) := by
    have h1 : (1 : ℕ) ∈ TZPS.CoordSqf (Rminus R) (TZPS.primorial D) :=
      TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hRm1, squarefree_one, Nat.coprime_one_left _⟩
    have h2 := Finset.single_le_sum (f := fun c => (1 : ℝ) / (TZPS.totient2 c : ℝ))
      (fun c _ => by positivity) h1
    calc (1 : ℝ) = (1 : ℝ) / (TZPS.totient2 1 : ℝ) := by simp [TZPS.totient2_one]
      _ ≤ blk3_H2 (TZPS.primorial D) (Rminus R) := h2
  have hH0 : 0 ≤ blk3_H2 (TZPS.primorial D) (Rminus R) := by linarith
  unfold lamTildeUnit lamTilde
  split_ifs with he
  swap
  · rw [abs_zero]; positivity
  have he_tb := (mem_filter.mp he).1
  have hem := (mem_filter.mp he).2
  have hec : ∀ i, e i ∈ TZPS.CoordSqf (Rminus R) (TZPS.primorial D) := fun i =>
    (Fintype.mem_piFinset.mp (mem_filter.mp he_tb).1) i
  have hpref : |∏ i : Fin 50, (ArithmeticFunction.moebius (e i) : ℝ) * ((e i).totient : ℝ)| ≤
      ∏ i : Fin 50, ((e i).totient : ℝ) := by
    rw [Finset.abs_prod]
    refine TZPS.prod_le_prod_nonneg (fun _ _ => abs_nonneg _) (fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((e i).totient : ℝ) by positivity)]
    have h1 : |(ArithmeticFunction.moebius (e i) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact mul_le_of_le_one_left (by positivity) h1
  have hsum : (∑ a ∈ (TminusM R (TZPS.primorial D) m).filter (fun a => ∀ i : Fin 50, e i ∣ a i),
      (1 : ℝ) / ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)) ≤
      (∏ i : Fin 50, (1 : ℝ) / (TZPS.totient2 (e i) : ℝ)) *
        (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 49 := by
    have hpt : ∀ a ∈ (TminusM R (TZPS.primorial D) m).filter (fun a => ∀ i : Fin 50, e i ∣ a i),
        (1 : ℝ) / ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ) =
        (∏ i : Fin 50, (1 : ℝ) / (TZPS.totient2 (e i) : ℝ)) *
          ∏ i : Fin 50, (1 : ℝ) / (TZPS.totient2 (a i / e i) : ℝ) := by
      intro a ha
      have haT := (mem_filter.mp ha).1
      have hea := (mem_filter.mp ha).2
      have hac : ∀ i, a i ∈ TZPS.CoordSqf (Rminus R) (TZPS.primorial D) := fun i =>
        (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp haT).1).1) i
      rw [blk3_one_div_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hai := TZPS.mem_CoordSqf_iff.mp (hac i)
      have hei := TZPS.mem_CoordSqf_iff.mp (hec i)
      have hmul := Nat.mul_div_cancel' (hea i)
      have hcop := TZPS.coprime_div_of_squarefree hai.2.2.1 (hea i)
      have he0 : e i ≠ 0 := by have := hei.1; omega
      have hq0 : a i / e i ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; have := hai.1; omega
      have ht : TZPS.totient2 (a i) = TZPS.totient2 (e i) * TZPS.totient2 (a i / e i) := by
        conv_lhs => rw [← hmul]
        exact TZPS.totient2_mul_coprime hcop he0 hq0
      rw [ht, Nat.cast_mul, div_mul_div_comm, one_mul]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => by positivity)
    have hinj : Set.InjOn (fun a : Fin 50 → ℕ => fun i => a i / e i)
        (((TminusM R (TZPS.primorial D) m).filter (fun a => ∀ i : Fin 50, e i ∣ a i)) :
          Set (Fin 50 → ℕ)) := by
      intro a1 ha1 a2 ha2 heq
      have h1 := (mem_filter.mp (Finset.mem_coe.mp ha1)).2
      have h2 := (mem_filter.mp (Finset.mem_coe.mp ha2)).2
      funext i
      have hi := congrFun heq i
      simp only at hi
      rw [← Nat.mul_div_cancel' (h1 i), ← Nat.mul_div_cancel' (h2 i), hi]
    have hsub : ((TminusM R (TZPS.primorial D) m).filter (fun a => ∀ i : Fin 50, e i ∣ a i)).image
        (fun a : Fin 50 → ℕ => fun i => a i / e i) ⊆
        Fintype.piFinset (fun i : Fin 50 => if i ≠ m then TZPS.CoordSqf (Rminus R) (TZPS.primorial D) else {1}) := by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
      have haT := (mem_filter.mp ha).1
      have hea := (mem_filter.mp ha).2
      have ham : a m = 1 := (mem_filter.mp haT).2
      have hac : ∀ i, a i ∈ TZPS.CoordSqf (Rminus R) (TZPS.primorial D) := fun i =>
        (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp haT).1).1) i
      rw [Fintype.mem_piFinset]; intro i
      by_cases him : i = m
      · subst him; simp [ham, hem]
      · rw [ite_eq_left him]
        exact blk3_coord_dvd (hac i) (Nat.div_dvd_of_dvd (hea i))
    calc (∑ a ∈ (TminusM R (TZPS.primorial D) m).filter (fun a => ∀ i : Fin 50, e i ∣ a i),
          ∏ i : Fin 50, (1 : ℝ) / (TZPS.totient2 (a i / e i) : ℝ))
        = ∑ c ∈ ((TminusM R (TZPS.primorial D) m).filter (fun a => ∀ i : Fin 50, e i ∣ a i)).image
            (fun a : Fin 50 → ℕ => fun i => a i / e i), ∏ i : Fin 50, (1 : ℝ) / (TZPS.totient2 (c i) : ℝ) :=
          (Finset.sum_image (f := fun c : Fin 50 → ℕ => ∏ i : Fin 50, (1 : ℝ) / (TZPS.totient2 (c i) : ℝ))
            hinj).symm
      _ ≤ ∑ c ∈ Fintype.piFinset (fun i : Fin 50 =>
            if i ≠ m then TZPS.CoordSqf (Rminus R) (TZPS.primorial D) else {1}),
            ∏ i : Fin 50, (1 : ℝ) / (TZPS.totient2 (c i) : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro c _ _; exact Finset.prod_nonneg fun _ _ => by positivity
      _ = (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 49 := blk3_box_sum_tot2 m
  have hinner : |∑ a ∈ (TminusM R (TZPS.primorial D) m).filter (fun a => ∀ i : Fin 50, e i ∣ a i),
      Ytilde R (TZPS.primorial D) m 1 a / ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)| ≤
      M_F * ((∏ i : Fin 50, (1 : ℝ) / (TZPS.totient2 (e i) : ℝ)) *
        (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 49) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ a ∈ (TminusM R (TZPS.primorial D) m).filter (fun a => ∀ i : Fin 50, e i ∣ a i),
        |Ytilde R (TZPS.primorial D) m 1 a / ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)| ≤
          M_F * ((1 : ℝ) / ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)) := by
      intro a ha
      have haT := (mem_filter.mp ha).1
      have hac : ∀ i, a i ∈ TZPS.CoordSqf (Rminus R) (TZPS.primorial D) := fun i =>
        (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp haT).1).1) i
      have hpos : (0 : ℝ) < ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ) :=
        Finset.prod_pos fun i _ => (blk3_coord_tot hD2 (hac i)).1
      rw [abs_div, abs_of_pos hpos, mul_one_div]
      apply div_le_div_of_nonneg_right _ hpos.le
      unfold Ytilde
      rw [ite_eq_left haT, one_mul, abs_of_nonneg (hG_bd m _).1]
      exact (hG_bd m _).2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hMF0
  have hratio : (∏ i : Fin 50, ((e i).totient : ℝ) * ((1 : ℝ) / (TZPS.totient2 (e i) : ℝ))) ≤
      (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 50 := by
    calc (∏ i : Fin 50, ((e i).totient : ℝ) * ((1 : ℝ) / (TZPS.totient2 (e i) : ℝ)))
        ≤ ∏ _i : Fin 50, blk3_H2 (TZPS.primorial D) (Rminus R) := by
          refine TZPS.prod_le_prod_nonneg (fun i _ => by positivity) (fun i _ => ?_)
          have hc := hec i
          have hc' := TZPS.mem_CoordSqf_iff.mp hc
          rw [mul_one_div, ← blk3_sum_inv_tot2 hc'.2.2.1 (blk3_odd hD2 hc)]
          show _ ≤ ∑ c ∈ TZPS.CoordSqf (Rminus R) (TZPS.primorial D), (1 : ℝ) / (TZPS.totient2 c : ℝ)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro b hb; exact blk3_coord_dvd hc (Nat.dvd_of_mem_divisors hb)
          · intro _ _ _; positivity
      _ = (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 50 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [abs_mul]
  calc |∏ i : Fin 50, (ArithmeticFunction.moebius (e i) : ℝ) * ((e i).totient : ℝ)| *
        |∑ a ∈ (TminusM R (TZPS.primorial D) m).filter (fun a => ∀ i : Fin 50, e i ∣ a i),
          Ytilde R (TZPS.primorial D) m 1 a / ∏ i : Fin 50, (TZPS.totient2 (a i) : ℝ)|
      ≤ (∏ i : Fin 50, ((e i).totient : ℝ)) * (M_F * ((∏ i : Fin 50, (1 : ℝ) / (TZPS.totient2 (e i) : ℝ)) *
          (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 49)) :=
        mul_le_mul hpref hinner (abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
    _ = M_F * (∏ i : Fin 50, ((e i).totient : ℝ) * ((1 : ℝ) / (TZPS.totient2 (e i) : ℝ))) *
          (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 49 := by
        rw [Finset.prod_mul_distrib]; ring
    _ ≤ M_F * (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 50 * (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 49 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hMF0) (pow_nonneg hH0 49)
    _ = M_F * (blk3_H2 (TZPS.primorial D) (Rminus R)) ^ 99 := by ring

private lemma blk3_lam_bdL {M_F : ℝ} (hMF : 1 ≤ M_F) (hF_bd : ∀ t : Fin 50 → ℝ, 0 ≤ FStep t ∧ FStep t ≤ M_F)
    {C0 : ℝ} (hC0 : 1 ≤ C0)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → TZPS.sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hdiv_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0)
    {R W : ℕ} (hR : 2 ≤ R) {L : ℝ} (hL : Real.log (Rplus R : ℝ) + C0 ≤ L) (d : Fin 50 → ℕ) :
    |lamWeight R W d| ≤ M_F * L ^ 100 := by
  obtain ⟨hRm1, hRmp, -, -, -⟩ := blk3_R_facts (show 1 ≤ R by omega)
  have hRp1 : 1 ≤ Rplus R := hRm1.trans hRmp
  have hMF0 : 0 < M_F := by linarith
  have hlogRp : 0 ≤ Real.log (Rplus R : ℝ) := Real.log_nonneg (by exact_mod_cast hRp1)
  have hpos : 0 ≤ Real.log (Rplus R : ℝ) + C0 := by linarith
  have h2 : (Real.log (Rplus R : ℝ) + C0) ^ (2 * 50) ≤ L ^ (2 * 50) := pow_le_pow_left₀ hpos hL _
  have hlin : TZPS.lambdaOfY 50 (Rplus R) W (fun r => yWeight R W r / M_F) d = lamWeight R W d / M_F := by
    unfold lamWeight TZPS.lambdaOfY
    split_ifs
    · rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    · simp
  have h1 := TZPS.abs_lambdaOfY_le (K := 50) (M := Rplus R) (W := W) hRp1
    (fun r => yWeight R W r / M_F) hC0 hsqf1 hdiv_tot
    (fun r => by
      rw [abs_div, abs_of_pos hMF0, div_le_one hMF0]
      exact blk3_y_bd hMF hF_bd r) d
  rw [hlin, abs_div, abs_of_pos hMF0, div_le_iff₀ hMF0] at h1
  calc |lamWeight R W d| ≤ (Real.log (Rplus R : ℝ) + C0) ^ (2 * 50) * M_F := h1
    _ ≤ L ^ (2 * 50) * M_F := mul_le_mul_of_nonneg_right h2 hMF0.le
    _ = M_F * L ^ 100 := mul_comm _ _

private lemma blk3_lamT_bdL {M_F : ℝ} (hMF : 1 ≤ M_F)
    (hG_bd : ∀ (m : Fin 50) (t : Fin 50 → ℝ), 0 ≤ GStep m t ∧ GStep m t ≤ M_F)
    {C0 : ℝ} (hsqf1 : ∀ u : ℕ, 1 ≤ u → TZPS.sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    {R D : ℕ} (hR : 2 ≤ R) (hD : 40000 ≤ D) (m : Fin 50) {L : ℝ}
    (hL : Real.log (Rminus R : ℝ) + C0 ≤ L) (e : Fin 50 → ℕ) :
    |lamTildeUnit R (TZPS.primorial D) m e| ≤ M_F * (2 * L) ^ 99 := by
  obtain ⟨hRm1, -, -, -, -⟩ := blk3_R_facts (show 1 ≤ R by omega)
  have hMF0 : 0 ≤ M_F := by linarith
  have hH0 : 0 ≤ blk3_H2 (TZPS.primorial D) (Rminus R) := Finset.sum_nonneg fun _ _ => by positivity
  have hHle : blk3_H2 (TZPS.primorial D) (Rminus R) ≤ 2 * L := by
    have h1 := blk3_H2_le (R := Rminus R) (show 10 ≤ D by omega)
    have h2 : TZPS.sqfHarmonic (TZPS.primorial D) (Rminus R) ≤ TZPS.sqfHarmonic 1 (Rminus R) := blk3_sqfH_W_le
    have h3 := hsqf1 (Rminus R) hRm1
    have hS0 : 0 ≤ TZPS.sqfHarmonic (TZPS.primorial D) (Rminus R) := Finset.sum_nonneg fun _ _ => by positivity
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have h8 : 8 / (D : ℝ) ≤ 1 := by
      rw [div_le_one hDpos]; exact_mod_cast (show 8 ≤ D by omega)
    have h4 := mul_le_mul_of_nonneg_right h8 hS0
    nlinarith
  have h1 := blk3_lamT_bd hMF hG_bd hR (show 10 ≤ D by omega) m e
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hHle 99) hMF0)

private lemma blk3_card_bdL {R' W : ℕ} (hR : 1 ≤ R') {L : ℝ} (hL : Real.log (R' : ℝ) + 1 ≤ L) :
    ((TZPS.TupleBox 50 R' W).card : ℝ) ≤ (R' : ℝ) * L ^ 50 := by
  have h0 : 0 ≤ Real.log (R' : ℝ) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (R' : ℝ) by exact_mod_cast hR); linarith
  have h1 := TZPS.card_TupleBox_le (K := 50) (W := W) hR
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hL 50) (Nat.cast_nonneg _))

private lemma blk3_x_bd {K R W : ℕ} (m : Fin K) (lam : (Fin K → ℕ) → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d, |lam d| ≤ B) (n : ℕ) (h : Fin K → ℕ) :
    |∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1),
      if ∀ i : Fin K, d i ∣ n + h i then lam d else 0| ≤ ((TZPS.TupleBox K R W).card : ℝ) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _d ∈ (TZPS.TupleBox K R W).filter (fun d => d m = 1), B := by
        refine Finset.sum_le_sum fun d _ => ?_
        split_ifs
        · exact hB d
        · rw [abs_zero]; exact hB0
    _ = (((TZPS.TupleBox K R W).filter (fun d => d m = 1)).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((TZPS.TupleBox K R W).card : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hB0

/-! ### Pointwise sieve inequalities and numeric assembly -/

private lemma blk3_pt_lower {Λ L x y α : ℝ} (hΛ0 : 0 ≤ Λ) (hΛL : Λ ≤ L) :
    Λ * (2 * α * x * y - α ^ 2 * y ^ 2) ≤ L * x ^ 2 := by
  have hq : 2 * α * x * y - α ^ 2 * y ^ 2 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - α * y)]
  calc Λ * (2 * α * x * y - α ^ 2 * y ^ 2) ≤ Λ * x ^ 2 := mul_le_mul_of_nonneg_left hq hΛ0
    _ ≤ L * x ^ 2 := mul_le_mul_of_nonneg_right hΛL (sq_nonneg _)

private lemma blk3_pt_upper {Λ x y α Bx By : ℝ} (hΛ0 : 0 ≤ Λ) (hα : 0 ≤ α) (hx : |x| ≤ Bx)
    (hy : |y| ≤ By) : Λ * (2 * α * x * y - α ^ 2 * y ^ 2) ≤ Λ * (2 * α * (Bx * By)) := by
  apply mul_le_mul_of_nonneg_left _ hΛ0
  have h1 : x * y ≤ Bx * By :=
    calc x * y ≤ |x * y| := le_abs_self _
      _ = |x| * |y| := abs_mul x y
      _ ≤ Bx * By := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h2 : 0 ≤ α ^ 2 * y ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 hα
  linarith

private lemma blk3_E_bd {C sx lg L : ℝ} (hC : 0 ≤ C) (hsx : 1 ≤ sx) (hlg0 : 0 ≤ lg) (hlg : lg ≤ L)
    (hL : 1 ≤ L) : 1 + 2 * C * sx * lg ^ 2 ≤ (1 + 2 * C) * sx * L ^ 2 := by
  have h1 : lg ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlg0 hlg 2
  have h2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have h3 : 1 ≤ sx * L ^ 2 := by
    have := mul_le_mul hsx h2 zero_le_one (by linarith); linarith
  have h4 : 2 * C * sx * lg ^ 2 ≤ 2 * C * sx * L ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

private lemma blk3_num_S2 {T Sp Snp Pc Ps Qc Qs Mn Dq c S50 S49 Xf α E1 E2 Enp Z : ℝ}
    (h1 : Sp ≤ T) (h2 : Sp + Snp = 2 * α * Pc - α ^ 2 * Ps) (h3 : Snp ≤ Enp)
    (h4 : |Pc - Xf * Qc| ≤ E1) (h5 : |Ps - Xf * Qs| ≤ E2)
    (h6 : |Qc - Mn| ≤ c * S50) (h7 : |Qs - Dq| ≤ c * S49)
    (hXf : 0 ≤ Xf) (hα : 0 ≤ α) (h9 : 2 * α * E1 + α ^ 2 * E2 + Enp ≤ Z) :
    Xf * (2 * α * Mn - α ^ 2 * Dq - c * (2 * α * S50 + α ^ 2 * S49)) - Z ≤ T := by
  rw [abs_le] at h4 h5 h6 h7
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  have h2α : 0 ≤ 2 * α := by linarith
  have k1 : Xf * (Mn - c * S50) ≤ Xf * Qc := mul_le_mul_of_nonneg_left (by linarith [h6.1]) hXf
  have k2 : Xf * Qs ≤ Xf * (Dq + c * S49) := mul_le_mul_of_nonneg_left (by linarith [h7.2]) hXf
  have k3 : 2 * α * (Xf * Qc - E1) ≤ 2 * α * Pc := mul_le_mul_of_nonneg_left (by linarith [h4.1]) h2α
  have k4 : α ^ 2 * Ps ≤ α ^ 2 * (Xf * Qs + E2) := mul_le_mul_of_nonneg_left (by linarith [h5.2]) hα2
  have k5 : 2 * α * (Xf * (Mn - c * S50)) ≤ 2 * α * (Xf * Qc) := mul_le_mul_of_nonneg_left k1 h2α
  have k6 : α ^ 2 * (Xf * Qs) ≤ α ^ 2 * (Xf * (Dq + c * S49)) := mul_le_mul_of_nonneg_left k2 hα2
  linarith [k3, k4, k5, k6, h1, h2, h3, h9]

private lemma blk3_num_err {cp cm Bp Bt E sx lg L MF C α Rp Rm R2 Cerr : ℝ}
    (hL : 1 ≤ L) (hMF : 1 ≤ MF) (hC : 0 ≤ C) (hα : 0 ≤ α) (hsx : 0 ≤ sx)
    (hcm0 : 0 ≤ cm) (hcp : cp ≤ Rp * L ^ 50) (hcm : cm ≤ Rm * L ^ 50)
    (hRp : 0 ≤ Rp) (hRm : 0 ≤ Rm) (hRpm : Rp * Rm ≤ R2) (hRmm : Rm * Rm ≤ R2)
    (hBp0 : 0 ≤ Bp) (hBt0 : 0 ≤ Bt) (hBp : Bp ≤ MF * L ^ 100) (hBt : Bt ≤ MF * (2 * L) ^ 99)
    (hE0 : 0 ≤ E) (hE : E ≤ (1 + 2 * C) * sx * L ^ 2) (hlg0 : 0 ≤ lg) (hlg : lg ≤ L)
    (hCerr : 10 * (1 + 2 * C) * MF ^ 2 * 2 ^ 198 ≤ Cerr) :
    2 * α * (cp * cm * (Bp * Bt) * E) + α ^ 2 * (cm * cm * (Bt * Bt) * E) +
      2 * α * ((cp * Bp) * (cm * Bt)) * (4 * sx * lg ^ 2) ≤
      Cerr * (1 + α) ^ 2 * R2 * sx * L ^ 420 := by
  have hL0 : 0 ≤ L := by linarith
  have hMF0 : 0 ≤ MF := by linarith
  have hR2 : 0 ≤ R2 := le_trans (mul_nonneg hRp hRm) hRpm
  have hL99 : L ^ 99 ≤ L ^ 100 := pow_le_pow_right₀ hL (by norm_num)
  have h299 : (1 : ℝ) ≤ 2 ^ 99 := one_le_pow₀ (by norm_num)
  have hLm0 : 0 ≤ MF * 2 ^ 99 * L ^ 100 := by positivity
  have hBp' : Bp ≤ MF * 2 ^ 99 * L ^ 100 := by
    have h1 : MF * L ^ 100 ≤ MF * 2 ^ 99 * L ^ 100 := by
      have := mul_le_mul_of_nonneg_left h299 (mul_nonneg hMF0 (pow_nonneg hL0 100))
      linarith
    linarith
  have hBt' : Bt ≤ MF * 2 ^ 99 * L ^ 100 := by
    have h1 : MF * (2 * L) ^ 99 ≤ MF * 2 ^ 99 * L ^ 100 := by
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left hL99 (show (0 : ℝ) ≤ MF * 2 ^ 99 by positivity)
      linarith
    linarith
  have hcc : cp * cm ≤ R2 * L ^ 100 := by
    calc cp * cm ≤ (Rp * L ^ 50) * (Rm * L ^ 50) := mul_le_mul hcp hcm hcm0 (by positivity)
      _ = (Rp * Rm) * L ^ 100 := by ring
      _ ≤ R2 * L ^ 100 := mul_le_mul_of_nonneg_right hRpm (by positivity)
  have hmm : cm * cm ≤ R2 * L ^ 100 := by
    calc cm * cm ≤ (Rm * L ^ 50) * (Rm * L ^ 50) := mul_le_mul hcm hcm hcm0 (by positivity)
      _ = (Rm * Rm) * L ^ 100 := by ring
      _ ≤ R2 * L ^ 100 := mul_le_mul_of_nonneg_right hRmm (by positivity)
  have hBB : Bp * Bt ≤ (MF * 2 ^ 99 * L ^ 100) * (MF * 2 ^ 99 * L ^ 100) := mul_le_mul hBp' hBt' hBt0 hLm0
  have hTT : Bt * Bt ≤ (MF * 2 ^ 99 * L ^ 100) * (MF * 2 ^ 99 * L ^ 100) := mul_le_mul hBt' hBt' hBt0 hLm0
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = R2 * L ^ 100 * ((MF * 2 ^ 99 * L ^ 100) * (MF * 2 ^ 99 * L ^ 100)) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have k1 : cp * cm * (Bp * Bt) ≤ G := by
    rw [hG]; exact mul_le_mul hcc hBB (mul_nonneg hBp0 hBt0) (by positivity)
  have k2 : cm * cm * (Bt * Bt) ≤ G := by
    rw [hG]; exact mul_le_mul hmm hTT (mul_nonneg hBt0 hBt0) (by positivity)
  have k3 : (cp * Bp) * (cm * Bt) ≤ G := by
    have : (cp * Bp) * (cm * Bt) = cp * cm * (Bp * Bt) := by ring
    rw [this]; exact k1
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 2 * C) * sx * L ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hlg2 : lg ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlg0 hlg 2
  have t1 : cp * cm * (Bp * Bt) * E ≤ G * Y := mul_le_mul k1 (hY ▸ hE) hE0 hG0
  have t2 : cm * cm * (Bt * Bt) * E ≤ G * Y := mul_le_mul k2 (hY ▸ hE) hE0 hG0
  have t3 : (cp * Bp) * (cm * Bt) * (4 * sx * lg ^ 2) ≤ G * (4 * Y) := by
    apply mul_le_mul k3 _ (by positivity) hG0
    have h1 : sx * lg ^ 2 ≤ sx * L ^ 2 := mul_le_mul_of_nonneg_left hlg2 hsx
    have h2 : sx * L ^ 2 ≤ (1 + 2 * C) * sx * L ^ 2 := by
      have : 0 ≤ 2 * C * (sx * L ^ 2) := by positivity
      linarith
    rw [hY]; linarith
  have u1 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 2 * α by positivity)
  have u2 := mul_le_mul_of_nonneg_left t2 (sq_nonneg α)
  have u3 := mul_le_mul_of_nonneg_left t3 (show 0 ≤ 2 * α by positivity)
  have hGY0 : 0 ≤ G * Y := mul_nonneg hG0 hY0
  have hsum : 2 * α * (cp * cm * (Bp * Bt) * E) + α ^ 2 * (cm * cm * (Bt * Bt) * E) +
      2 * α * ((cp * Bp) * (cm * Bt)) * (4 * sx * lg ^ 2) ≤ (10 * α + α ^ 2) * (G * Y) := by
    have e3 : 2 * α * ((cp * Bp) * (cm * Bt)) * (4 * sx * lg ^ 2) =
        2 * α * ((cp * Bp) * (cm * Bt) * (4 * sx * lg ^ 2)) := by ring
    rw [e3]
    linarith [u1, u2, u3]
  have hq : (10 * α + α ^ 2) * (G * Y) ≤ (1 + α) ^ 2 * (10 * (G * Y)) := by
    have h0 : 0 ≤ (10 + 10 * α + 9 * α ^ 2) * (G * Y) := mul_nonneg (by positivity) hGY0
    have key : (1 + α) ^ 2 * (10 * (G * Y)) - (10 * α + α ^ 2) * (G * Y) =
        (10 + 10 * α + 9 * α ^ 2) * (G * Y) := by ring
    rw [← sub_nonneg, key]; exact h0
  have hGY : 10 * (G * Y) = (10 * (1 + 2 * C) * MF ^ 2 * 2 ^ 198) * (R2 * sx * L ^ 302) := by
    rw [hG, hY]; ring
  have hL302 : L ^ 302 ≤ L ^ 420 := pow_le_pow_right₀ hL (by norm_num)
  have hfin : 10 * (G * Y) ≤ Cerr * (R2 * sx * L ^ 420) := by
    rw [hGY]
    exact mul_le_mul hCerr (mul_le_mul_of_nonneg_left hL302 (mul_nonneg hR2 hsx))
      (by positivity) (le_trans (by positivity) hCerr)
  calc 2 * α * (cp * cm * (Bp * Bt) * E) + α ^ 2 * (cm * cm * (Bt * Bt) * E) +
        2 * α * ((cp * Bp) * (cm * Bt)) * (4 * sx * lg ^ 2)
      ≤ (10 * α + α ^ 2) * (G * Y) := hsum
    _ ≤ (1 + α) ^ 2 * (10 * (G * Y)) := hq
    _ ≤ (1 + α) ^ 2 * (Cerr * (R2 * sx * L ^ 420)) := mul_le_mul_of_nonneg_left hfin (sq_nonneg _)
    _ = Cerr * (1 + α) ^ 2 * R2 * sx * L ^ 420 := by ring

private lemma blk3_prime_eq {R W X n : ℕ} {h : Fin 50 → ℕ} (m : Fin 50)
    (hRX : Rplus R < X) (hn : X ≤ n) (hnp : (n + h m).Prime) :
    (∑ d ∈ TZPS.SqfTupleBox 50 (Rplus R) W,
      if ∀ i : Fin 50, d i ∣ n + h i then lamWeight R W d else 0) =
    ∑ d ∈ (TZPS.TupleBox 50 (Rplus R) W).filter (fun d => d m = 1),
      if ∀ i : Fin 50, d i ∣ n + h i then lamWeight R W d else 0 := by
  symm
  refine Finset.sum_subset (fun d hd => (mem_filter.mp (mem_filter.mp hd).1).1) fun d hd hnd => ?_
  by_cases htb : d ∈ TZPS.TupleBox 50 (Rplus R) W
  · have hdm_ne : d m ≠ 1 := fun h1 => hnd (mem_filter.mpr ⟨htb, h1⟩)
    have hdm_le : d m ≤ Rplus R := (TZPS.mem_SqfTupleBox_iff.mp hd m).2.1
    have hnot_dvd : ¬ (d m ∣ n + h m) := fun hdvd => by
      rcases (Nat.dvd_prime hnp).mp hdvd with h1 | h2
      · exact hdm_ne h1
      · omega
    have hnot_all : ¬ ∀ i : Fin 50, d i ∣ n + h i := fun hall => hnot_dvd (hall m)
    rw [ite_eq_right hnot_all]
  · have h0 : lamWeight R W d = 0 :=
      TZPS.lambdaOfY_eq_zero_of_not_TupleBox _ (fun r hr => blk3_y_supp r hr) htb
    rw [h0]; simp

private def blk3_xs (R W : ℕ) (m : Fin 50) (h : Fin 50 → ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ (TZPS.TupleBox 50 (Rplus R) W).filter (fun d => d m = 1),
    if ∀ i : Fin 50, d i ∣ n + h i then lamWeight R W d else 0

private def blk3_xt (R W : ℕ) (m : Fin 50) (h : Fin 50 → ℕ) (n : ℕ) : ℝ :=
  ∑ e ∈ (TZPS.TupleBox 50 (Rminus R) W).filter (fun e => e m = 1),
    if ∀ i : Fin 50, e i ∣ n + h i then lamTildeUnit R W m e else 0

/-! ### Complete GRH lower bound for the prime-weighted sum -/

private lemma blk3_S2_core {M_F : ℝ} (hMF : 1 ≤ M_F)
    (hF_bd : ∀ t : Fin 50 → ℝ, 0 ≤ FStep t ∧ FStep t ≤ M_F)
    (hG_bd : ∀ (m : Fin 50) (t : Fin 50 → ℝ), 0 ≤ GStep m t ∧ GStep m t ≤ M_F)
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {C0 : ℝ} (hC0 : 1 ≤ C0)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → TZPS.sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hdiv_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0)
    {Cerr : ℝ} (hCerr1 : 10 * (1 + 2 * C_grh) * M_F ^ 2 * 2 ^ 198 ≤ Cerr) (hCerr2 : C0 ≤ Cerr)
    {D X R v0 : ℕ} {h : Fin 50 → ℕ} {α : ℝ}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin 50, h i ≤ D)
    (hD : 40000 ≤ D) (hX : 3 ≤ X) (hR : 2 ≤ R) (hRX : Rplus R < X)
    (hhX : ∀ i : Fin 50, h i ≤ X)
    (hv0 : ∀ i : Fin 50, Nat.Coprime (v0 + h i) (TZPS.primorial D))
    (hα : 0 ≤ α) (m : Fin 50) :
    ((X : ℝ) / ((TZPS.primorial D).totient : ℝ)) *
        (2 * α * (∑ a ∈ TminusM R (TZPS.primorial D) m,
            Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)) a *
              GStep m (tOf R a) / (∏ i : Fin 50, ((a i).totient : ℝ))) -
          α ^ 2 * Dsqf49 R (TZPS.primorial D) m -
          (200000 * M_F ^ 2 / (D : ℝ)) *
            (2 * α * (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 50 +
              α ^ 2 * (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 49)) -
      Cerr * (1 + α) ^ 2 * ((R : ℝ) ^ 2) * Real.sqrt (3 * (X : ℝ)) *
        (Real.log (6 * (TZPS.primorial D : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) + Cerr) ^ 420 ≤
      Real.log (3 * (X : ℝ)) *
        ∑ n ∈ ((Finset.Icc X (2 * X)).filter
            (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter
            (fun n => (n + h m).Prime),
          (∑ d ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
            if ∀ i : Fin 50, d i ∣ n + h i then lamWeight R (TZPS.primorial D) d else 0) ^ 2 := by
  obtain ⟨hRm1, hRmp, hRpm, hRmm, hRp2⟩ := blk3_R_facts (show 1 ≤ R by omega)
  have hRp1 : 1 ≤ Rplus R := hRm1.trans hRmp
  have hW1 : 1 ≤ TZPS.primorial D := TZPS.primorial_pos D
  have hMF0 : 0 < M_F := by linarith
  have hC00 : 0 < C0 := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (6 * (TZPS.primorial D : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) + Cerr :=
    ⟨_, rfl⟩
  rw [← hL]
  have hWR : (1 : ℝ) ≤ (TZPS.primorial D : ℝ) := by exact_mod_cast hW1
  have hRR : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hXR : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have h6WX : (1 : ℝ) ≤ 6 * (TZPS.primorial D : ℝ) * (X : ℝ) := by
    have := mul_le_mul hWR hXR (by norm_num) (by positivity)
    linarith
  have hR2le : (R : ℝ) ^ 2 ≤ 6 * (TZPS.primorial D : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ) := by
    have := mul_le_mul_of_nonneg_left h6WX (sq_nonneg (R : ℝ))
    linarith
  have hR21 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hRR
  have hlogbig0 : 0 ≤ Real.log (6 * (TZPS.primorial D : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hRpR : (Rplus R : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hRp2
  have hRmR : (Rminus R : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast (hRmp.trans hRp2)
  have hRp1R : (1 : ℝ) ≤ (Rplus R : ℝ) := by exact_mod_cast hRp1
  have hRm1R : (1 : ℝ) ≤ (Rminus R : ℝ) := by exact_mod_cast hRm1
  have hlogRp : Real.log (Rplus R : ℝ) ≤ Real.log (6 * (TZPS.primorial D : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) :=
    Real.log_le_log (by linarith) (hRpR.trans hR2le)
  have hlogRm : Real.log (Rminus R : ℝ) ≤ Real.log (6 * (TZPS.primorial D : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) :=
    Real.log_le_log (by linarith) (hRmR.trans hR2le)
  have h3X : 3 * (X : ℝ) ≤ 6 * (TZPS.primorial D : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ) := by
    have h1 : (3 : ℝ) ≤ 6 * (TZPS.primorial D : ℝ) * ((R : ℝ) ^ 2) := by
      have := mul_le_mul hWR hR21 (by norm_num) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (X : ℝ) by positivity)
    linarith
  have hlog3X : Real.log (3 * (X : ℝ)) ≤ Real.log (6 * (TZPS.primorial D : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) :=
    Real.log_le_log (by positivity) h3X
  have hlog3X0 : 0 ≤ Real.log (3 * (X : ℝ)) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hL0 : 0 < L := by linarith
  have hLp : Real.log (Rplus R : ℝ) + C0 ≤ L := by rw [hL]; linarith
  have hLp1 : Real.log (Rplus R : ℝ) + 1 ≤ L := by linarith
  have hLm : Real.log (Rminus R : ℝ) + C0 ≤ L := by rw [hL]; linarith
  have hLm1 : Real.log (Rminus R : ℝ) + 1 ≤ L := by linarith
  have hlgL : Real.log (3 * (X : ℝ)) ≤ L := by rw [hL]; linarith
  have hRsq : ((R ^ 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 := by push_cast; ring
  have hlogE : Real.log (6 * (TZPS.primorial D : ℝ) * ((R ^ 2 : ℕ) : ℝ) * (X : ℝ)) ≤ L := by
    rw [hRsq, hL]; linarith
  have hlogE0 : 0 ≤ Real.log (6 * (TZPS.primorial D : ℝ) * ((R ^ 2 : ℕ) : ℝ) * (X : ℝ)) := by
    rw [hRsq]; exact hlogbig0
  have hsx1 : (1 : ℝ) ≤ Real.sqrt (3 * (X : ℝ)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hlam : ∀ d, |lamWeight R (TZPS.primorial D) d| ≤ M_F * L ^ 100 :=
    fun d => blk3_lam_bdL hMF hF_bd hC0 hsqf1 hdiv_tot hR hLp d
  have hlamT : ∀ e, |lamTildeUnit R (TZPS.primorial D) m e| ≤ M_F * (2 * L) ^ 99 :=
    fun e => blk3_lamT_bdL hMF hG_bd hsqf1 hR hD m hLm e
  have hcp := blk3_card_bdL (W := TZPS.primorial D) hRp1 hLp1
  have hcm := blk3_card_bdL (W := TZPS.primorial D) hRm1 hLm1
  have hBp0 : 0 ≤ M_F * L ^ 100 := by positivity
  have hBt0 : 0 ≤ M_F * (2 * L) ^ 99 := by positivity
  have hxs : ∀ n, |blk3_xs R (TZPS.primorial D) m h n| ≤
      ((TZPS.TupleBox 50 (Rplus R) (TZPS.primorial D)).card : ℝ) * (M_F * L ^ 100) :=
    fun n => blk3_x_bd m _ hBp0 hlam n h
  have hxt : ∀ n, |blk3_xt R (TZPS.primorial D) m h n| ≤
      ((TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).card : ℝ) * (M_F * (2 * L) ^ 99) :=
    fun n => blk3_x_bd m _ hBt0 hlamT n h
  have hΛle : ∀ n, X ≤ n ∧ n ≤ 2 * X →
      ArithmeticFunction.vonMangoldt (n + h m) ≤ Real.log (3 * (X : ℝ)) := by
    intro n hn
    have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n + h m)
    have h2 : Real.log ((n + h m : ℕ) : ℝ) ≤ Real.log (3 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n + h m by omega))
        (by exact_mod_cast (show n + h m ≤ 3 * X by have := hhX m; omega))
    exact h1.trans h2
  have hT : (∑ n ∈ ((Finset.Icc X (2 * X)).filter
        (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => (n + h m).Prime),
        (∑ d ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
          if ∀ i : Fin 50, d i ∣ n + h i then lamWeight R (TZPS.primorial D) d else 0) ^ 2) =
      ∑ n ∈ ((Finset.Icc X (2 * X)).filter
        (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => (n + h m).Prime),
        (blk3_xs R (TZPS.primorial D) m h n) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [blk3_prime_eq m hRX (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1 (mem_filter.mp hn).2]
    rfl
  have h1 : (∑ n ∈ ((Finset.Icc X (2 * X)).filter
        (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => (n + h m).Prime),
        ArithmeticFunction.vonMangoldt (n + h m) *
          (2 * α * blk3_xs R (TZPS.primorial D) m h n * blk3_xt R (TZPS.primorial D) m h n -
            α ^ 2 * blk3_xt R (TZPS.primorial D) m h n ^ 2)) ≤
      Real.log (3 * (X : ℝ)) *
        ∑ n ∈ ((Finset.Icc X (2 * X)).filter
            (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => (n + h m).Prime),
          (∑ d ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
            if ∀ i : Fin 50, d i ∣ n + h i then lamWeight R (TZPS.primorial D) d else 0) ^ 2 := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
    exact blk3_pt_lower ArithmeticFunction.vonMangoldt_nonneg (hΛle n hnI)
  have h2 : (∑ n ∈ ((Finset.Icc X (2 * X)).filter
        (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => (n + h m).Prime),
        ArithmeticFunction.vonMangoldt (n + h m) *
          (2 * α * blk3_xs R (TZPS.primorial D) m h n * blk3_xt R (TZPS.primorial D) m h n -
            α ^ 2 * blk3_xt R (TZPS.primorial D) m h n ^ 2)) +
      (∑ n ∈ ((Finset.Icc X (2 * X)).filter
        (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => ¬ (n + h m).Prime),
        ArithmeticFunction.vonMangoldt (n + h m) *
          (2 * α * blk3_xs R (TZPS.primorial D) m h n * blk3_xt R (TZPS.primorial D) m h n -
            α ^ 2 * blk3_xt R (TZPS.primorial D) m h n ^ 2)) =
      2 * α * (∑ n ∈ (Finset.Icc X (2 * X)).filter
          (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D),
          ArithmeticFunction.vonMangoldt (n + h m) *
            (blk3_xs R (TZPS.primorial D) m h n * blk3_xt R (TZPS.primorial D) m h n)) -
        α ^ 2 * (∑ n ∈ (Finset.Icc X (2 * X)).filter
          (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D),
          ArithmeticFunction.vonMangoldt (n + h m) *
            (blk3_xt R (TZPS.primorial D) m h n * blk3_xt R (TZPS.primorial D) m h n)) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hnp : (∑ n ∈ ((Finset.Icc X (2 * X)).filter
        (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => ¬ (n + h m).Prime),
        ArithmeticFunction.vonMangoldt (n + h m)) ≤
      4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 := by
    have hsub : ((Finset.Icc X (2 * X)).filter
        (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => ¬ (n + h m).Prime) ⊆
        (Finset.Icc X (2 * X)).filter (fun n => ¬ (n + h m).Prime) := fun n hn =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
    refine le_trans ?_ (TZPS.sum_vonMangoldt_nonprime_le hX (hhX m))
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
  have h3 : (∑ n ∈ ((Finset.Icc X (2 * X)).filter
        (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => ¬ (n + h m).Prime),
        ArithmeticFunction.vonMangoldt (n + h m) *
          (2 * α * blk3_xs R (TZPS.primorial D) m h n * blk3_xt R (TZPS.primorial D) m h n -
            α ^ 2 * blk3_xt R (TZPS.primorial D) m h n ^ 2)) ≤
      2 * α * ((((TZPS.TupleBox 50 (Rplus R) (TZPS.primorial D)).card : ℝ) * (M_F * L ^ 100)) *
        (((TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).card : ℝ) * (M_F * (2 * L) ^ 99))) *
        (4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) := by
    calc _ ≤ ∑ n ∈ ((Finset.Icc X (2 * X)).filter
          (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => ¬ (n + h m).Prime),
          ArithmeticFunction.vonMangoldt (n + h m) *
            (2 * α * ((((TZPS.TupleBox 50 (Rplus R) (TZPS.primorial D)).card : ℝ) * (M_F * L ^ 100)) *
              (((TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).card : ℝ) * (M_F * (2 * L) ^ 99)))) :=
          Finset.sum_le_sum fun n _ =>
            blk3_pt_upper ArithmeticFunction.vonMangoldt_nonneg hα (hxs n) (hxt n)
      _ = 2 * α * ((((TZPS.TupleBox 50 (Rplus R) (TZPS.primorial D)).card : ℝ) * (M_F * L ^ 100)) *
            (((TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).card : ℝ) * (M_F * (2 * L) ^ 99))) *
          ∑ n ∈ ((Finset.Icc X (2 * X)).filter
            (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter (fun n => ¬ (n + h m).Prime),
            ArithmeticFunction.vonMangoldt (n + h m) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnp (by positivity)
  have hG1 : |(∑ n ∈ (Finset.Icc X (2 * X)).filter
        (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D),
        ArithmeticFunction.vonMangoldt (n + h m) *
          (blk3_xs R (TZPS.primorial D) m h n * blk3_xt R (TZPS.primorial D) m h n)) -
      ((X : ℝ) / ((TZPS.primorial D).totient : ℝ)) *
        Q2bilin (Rplus R) (Rminus R) (TZPS.primorial D) m
          (lamWeight R (TZPS.primorial D)) (lamTildeUnit R (TZPS.primorial D) m)| ≤
      ((TZPS.TupleBox 50 (Rplus R) (TZPS.primorial D)).card : ℝ) *
        ((TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).card : ℝ) *
        ((M_F * L ^ 100) * (M_F * (2 * L) ^ 99)) *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) *
          (Real.log (6 * (TZPS.primorial D : ℝ) * ((R ^ 2 : ℕ) : ℝ) * (X : ℝ))) ^ 2) :=
    blk3_grh_bilin hinj hbd hX hhX m (hv0 m) hRpm hC_grh hgrh (lamWeight R (TZPS.primorial D))
      (lamTildeUnit R (TZPS.primorial D) m) hBp0 hBt0 (fun d _ => hlam d) (fun e _ => hlamT e)
  have hG2 : |(∑ n ∈ (Finset.Icc X (2 * X)).filter
        (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D),
        ArithmeticFunction.vonMangoldt (n + h m) *
          (blk3_xt R (TZPS.primorial D) m h n * blk3_xt R (TZPS.primorial D) m h n)) -
      ((X : ℝ) / ((TZPS.primorial D).totient : ℝ)) *
        Q2bilin (Rminus R) (Rminus R) (TZPS.primorial D) m
          (lamTildeUnit R (TZPS.primorial D) m) (lamTildeUnit R (TZPS.primorial D) m)| ≤
      ((TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).card : ℝ) *
        ((TZPS.TupleBox 50 (Rminus R) (TZPS.primorial D)).card : ℝ) *
        ((M_F * (2 * L) ^ 99) * (M_F * (2 * L) ^ 99)) *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) *
          (Real.log (6 * (TZPS.primorial D : ℝ) * ((R ^ 2 : ℕ) : ℝ) * (X : ℝ))) ^ 2) :=
    blk3_grh_bilin hinj hbd hX hhX m (hv0 m) hRmm hC_grh hgrh (lamTildeUnit R (TZPS.primorial D) m)
      (lamTildeUnit R (TZPS.primorial D) m) hBt0 hBt0 (fun e _ => hlamT e) (fun e _ => hlamT e)
  have hQ1 := blk3_Q2_cross hMF hF_bd hG_bd hR hD m
  have hQ2 := blk3_Q2_self hMF hG_bd hR hD m
  have hXf : 0 ≤ (X : ℝ) / ((TZPS.primorial D).totient : ℝ) := by positivity
  have hE0 : 0 ≤ 1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) *
      (Real.log (6 * (TZPS.primorial D : ℝ) * ((R ^ 2 : ℕ) : ℝ) * (X : ℝ))) ^ 2 := by positivity
  have hE := blk3_E_bd hC_grh.le hsx1 hlogE0 hlogE hL1 (C := C_grh)
  have hRpmR : (Rplus R : ℝ) * (Rminus R : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hRpm
  have hRmmR : (Rminus R : ℝ) * (Rminus R : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hRmm
  have herr := blk3_num_err hL1 hMF hC_grh.le hα (Real.sqrt_nonneg _)
    (Nat.cast_nonneg _) hcp hcm (Nat.cast_nonneg _) (Nat.cast_nonneg _) hRpmR hRmmR hBp0 hBt0
    le_rfl le_rfl hE0 hE hlog3X0 hlgL hCerr1
  exact blk3_num_S2 h1 h2 h3 hG1 hG2 hQ1 hQ2 hXf hα herr

/-- Complete GRH lower bound on log(3*X) * S2^(m) via x_m^2 >= 2*alpha*x_m*xTilde_m - alpha^2*xTilde_m^2. -/
theorem S2_lower_bound_eta (M_F : ℝ) (hMF : 1 ≤ M_F)
    (hF_bd : ∀ t : Fin 50 → ℝ, 0 ≤ FStep t ∧ FStep t ≤ M_F)
    (hG_bd : ∀ (m : Fin 50) (t : Fin 50 → ℝ), 0 ≤ GStep m t ∧ GStep m t ≤ M_F)
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ∃ (C2 C_err : ℝ) (D0 : ℕ), 0 < C2 ∧ 0 < C_err ∧ 20 ≤ D0 ∧
      ∀ {D X R v0 : ℕ} {h : Fin 50 → ℕ} {α : ℝ},
        Function.Injective h →
        (∀ i : Fin 50, h i ≤ D) →
        D0 ≤ D → 3 ≤ X → 2 ≤ R → Rplus R < X →
        (∀ i : Fin 50, h i ≤ X) →
        (∀ i : Fin 50, Nat.Coprime (v0 + h i) (TZPS.primorial D)) →
        0 ≤ α →
        ∀ (m : Fin 50),
          ((X : ℝ) / ((TZPS.primorial D).totient : ℝ)) *
            (2 * α * (∑ a ∈ TminusM R (TZPS.primorial D) m,
                Yminus R (TZPS.primorial D) m (yWeight R (TZPS.primorial D)) a *
                  GStep m (tOf R a) / (∏ i : Fin 50, ((a i).totient : ℝ))) -
              α ^ 2 * Dsqf49 R (TZPS.primorial D) m -
              (C2 / (D : ℝ)) *
                (2 * α * (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 50 +
                  α ^ 2 * (TZPS.sqfHarmonic (TZPS.primorial D) (Rplus R)) ^ 49)) -
          C_err * (1 + α) ^ 2 * ((R : ℝ) ^ 2) * Real.sqrt (3 * (X : ℝ)) *
            (Real.log (6 * (TZPS.primorial D : ℝ) * ((R : ℝ) ^ 2) * (X : ℝ)) + C_err) ^ 420 ≤
          Real.log (3 * (X : ℝ)) *
            ∑ n ∈ ((Finset.Icc X (2 * X)).filter
                (fun n => n % TZPS.primorial D = v0 % TZPS.primorial D)).filter
                (fun n => (n + h m).Prime),
              (∑ d ∈ TZPS.SqfTupleBox 50 (Rplus R) (TZPS.primorial D),
                if ∀ i : Fin 50, d i ∣ n + h i then lamWeight R (TZPS.primorial D) d else 0) ^ 2 := by
  obtain ⟨C0, hC0, hsqf1, hdiv_tot⟩ := TZPS.exists_sqf_div_totient_bound
  have hMF0 : 0 < M_F := by linarith
  have hC00 : 0 < C0 := by linarith
  refine ⟨200000 * M_F ^ 2, 10 * (1 + 2 * C_grh) * M_F ^ 2 * 2 ^ 198 + C0, 40000,
    by positivity, by positivity, by norm_num, ?_⟩
  intro D X R v0 h α hinj hbd hD hX hR hRX hhX hv0 hα m
  have hc1 : 0 ≤ 10 * (1 + 2 * C_grh) * M_F ^ 2 * 2 ^ 198 := by positivity
  exact blk3_S2_core hMF hF_bd hG_bd hC_grh hgrh hC0 hsqf1 hdiv_tot (le_add_of_nonneg_right hC00.le)
    (le_add_of_nonneg_left hc1) hinj hbd hD hX hR hRX hhX hv0 hα m

end
end Polymath246
