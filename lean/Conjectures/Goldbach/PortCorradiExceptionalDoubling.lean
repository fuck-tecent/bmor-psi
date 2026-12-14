import Mathlib

-- Independent proof of exceptional_card_double, Goldbach-Proofs/binary-goldbach-chowla
-- 631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e, KcTargetThm15TwoLiouvilleAllN.
open Finset

private lemma corradiLogDouble {H : ℕ} (hH : 4 ≤ H) :
    0 < Real.log (H : ℝ) ∧ Real.log (H : ℝ) ≤ Real.log ((2*H : ℕ) : ℝ) ∧
    Real.log ((2*H : ℕ) : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have h : 2 ≤ (H : ℝ) := by exact_mod_cast (show 2 ≤ H by omega)
  push_cast
  rw [Real.log_mul (by norm_num) (by linarith)]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by norm_num) h
  exact ⟨h2.trans_le hl, by linarith, by linarith⟩

private lemma corradiFloor {x y : ℝ} (h : y ≤ x + 1) :
    ⌊y⌋₊ ≤ ⌊x⌋₊ + 1 := by
  have hl := Nat.lt_floor_add_one x
  by_cases hy : 0 ≤ y
  · have hz := (Nat.floor_lt (n := ⌊x⌋₊ + 2) hy).mpr (by push_cast; linarith)
    omega
  · rw [Nat.floor_of_nonpos (le_of_not_ge hy)]
    omega

theorem Conjectures.Goldbach.PortCorradiExceptionalDoubling : (by
  classical
  exact
    let scale : ℕ → ℝ := fun H => Real.log (H : ℝ)^((1/2 : ℝ)/8)
    let bands : ℕ → ℕ := fun H =>
      Nat.floor (((1/2 : ℝ)-(1/2 : ℝ)/4)*Real.log (Real.log (H : ℝ))/Real.log 2)
    let hits : ℕ → ℕ → ℕ → Prop := fun H j n =>
      ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ)^j*scale H) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2*((2 : ℝ)^j*scale H)) ∧ p ∣ n
    let typical : ℕ → ℕ → ℕ → Prop := fun H k n =>
      3*k ≤ ((Finset.range (bands H)).filter (fun j => hits H j n)).card
    let bad : ℕ → ℕ → Finset ℕ := fun H k =>
      (Finset.Ioo 0 H).filter (fun n => ¬ typical H k n ∧ ¬ typical H k (H-n))
    ∀ H : ℕ, 4 ≤ H → ∀ k : ℕ, (bad H k).card ≤ (bad (2*H) (2*k+2)).card) := by
  classical
  intro scale bands hits typical bad H hH k
  obtain ⟨hp, hlo, hhi⟩ := corradiLogDouble hH
  have hs : scale H ≤ scale (2*H) := Real.rpow_le_rpow hp.le hlo (by norm_num)
  have hs' : scale (2*H) ≤ 2 * scale H := by
    unfold scale
    refine (Real.rpow_le_rpow (hp.le.trans hlo) hhi (by norm_num : 0 ≤ (1/2:ℝ)/8)).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1/2:ℝ)/8 ≤ 1)).trans (by rw [Real.rpow_one])
  have hb : bands (2*H) ≤ bands H + 1 := by
    apply corradiFloor
    have he := Real.log_le_log (hp.trans_le hlo) hhi
    rw [Real.log_mul (by norm_num) hp.ne'] at he
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
    linarith
  have lift (n : ℕ) (hn : ¬ typical H k n) : ¬ typical (2*H) (2*k+2) (2*n) := by
    let s := (range (bands H)).filter (fun j => hits H j n)
    let t := (range (bands (2*H))).filter (fun j => hits (2*H) j (2*n))
    have sub : t ⊆ (s ∪ s.image Nat.pred) ∪ {bands H - 1, bands H} := by
      intro j hj
      obtain ⟨hj, p, hprime, hnp, hl, hu, hd⟩ := mem_filter.mp hj
      have hj' := mem_range.mp hj
      by_cases h : j + 1 < bands H
      · have hnp' : ¬ p ∣ H := fun h => hnp (dvd_mul_of_dvd_right h 2)
        have hd' := (hprime.dvd_mul.mp hd).resolve_left (fun h => hnp (dvd_mul_of_dvd_left h H))
        apply mem_union_left
        by_cases hu' : (p : ℝ) ≤ Real.exp (2*((2:ℝ)^j*scale H))
        · refine mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), p, hprime, hnp',
            lt_of_le_of_lt ?_ hl, hu', hd'⟩)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (by positivity))
        · refine mem_union_right _ (mem_image.mpr ⟨j+1, mem_filter.mpr
            ⟨mem_range.mpr h, p, hprime, hnp', ?_, hu.trans ?_, hd'⟩, rfl⟩)
          · rw [pow_succ, mul_assoc, mul_left_comm]
            exact lt_of_not_ge hu'
          · apply Real.exp_le_exp.mpr
            rw [pow_succ, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' (by positivity)) (by norm_num)
      · apply mem_union_right
        simp only [mem_insert, mem_singleton]
        omega
    have hpair : ({bands H - 1, bands H} : Finset ℕ).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    have hc : t.card ≤ s.card + s.card + 2 := (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) hpair))
    change ¬ 3*k ≤ s.card at hn
    change ¬ 3*(2*k+2) ≤ t.card
    omega
  refine card_le_card_of_injOn (fun n => 2*n) ?_ ?_
  · intro n hn
    obtain ⟨hne, h1, h2⟩ := mem_filter.mp hn
    have hh := mem_Ioo.mp hne
    exact mem_filter.mpr ⟨mem_Ioo.mpr (show 0 < 2*n ∧ 2*n < 2*H by omega), lift n h1, by
      rw [← Nat.mul_sub_left_distrib]
      exact lift _ h2⟩
  · intro x _ y _ he
    change 2*x = 2*y at he
    omega

