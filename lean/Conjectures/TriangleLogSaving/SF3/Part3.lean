import Conjectures.TriangleLogSaving.SF3.Part2

open Finset MeasureTheory Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

lemma sf3_near_t_le (u R1 R2 m_pow θ : ℝ) (K1 K2 T0 : ℕ) (S1 S2 : Finset ℕ)
    (hu : 0 < u) (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (hm : 1 ≤ m_pow) (hθ : 0 ≤ θ)
    (hK1 : (K1 : ℝ) ≤ m_pow * R1 ^ 2 / u) (hK2 : (K2 : ℝ) ≤ 8 * m_pow * R2 ^ 2 / u)
    (hS1 : ∀ r ∈ S1, R1 ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R1)
    (hS2 : ∀ r ∈ S2, R2 ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R2) :
    ∑ t ∈ Icc 1 T0, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
      ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
        0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
        |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
      (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) ≤
    100000 * u * R1 * R2 * θ / m_pow + 1024 * (T0 : ℝ) := by
  have hkt (t k1 k2 : ℕ) (ht : t ∈ Icc 1 T0) (hk1 : k1 ∈ Icc 1 K1) (hk2 : k2 ∈ Icc 1 K2) :
      ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
        0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
        |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) ≤
      32 * R1 ^ 2 * R2 ^ 2 * θ / ((t : ℝ) ^ 2 * Real.sqrt ((k1 : ℝ) * (k2 : ℝ))) + 1 := by
    let S_f := (S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
      0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
      |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)
    have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
    have hk1_pos : 0 < k1 := (mem_Icc.mp hk1).1
    have hk2_pos : 0 < k2 := (mem_Icc.mp hk2).1
    let φ : ℕ × ℕ → ℝ := fun rs => ((rs.1 / t : ℕ) : ℝ) / ((rs.2 / t : ℕ) : ℝ)
    have hinj : Set.InjOn φ (S_f : Set (ℕ × ℕ)) := by
      intro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 heq
      obtain ⟨h1p, hg1, _, _⟩ := mem_filter.mp h1
      obtain ⟨h2p, hg2, _, _⟩ := mem_filter.mp h2
      have hr1_pos : 0 < r1 := by
        have : (1 : ℝ) ≤ r1 := hR1.trans (hS1 r1 (mem_product.mp h1p).1).1
        exact_mod_cast this
      have hs1_pos : 0 < s1 := by
        have : (1 : ℝ) ≤ s1 := hR2.trans (hS2 s1 (mem_product.mp h1p).2).1
        exact_mod_cast this
      have hr2_pos : 0 < r2 := by
        have : (1 : ℝ) ≤ r2 := hR1.trans (hS1 r2 (mem_product.mp h2p).1).1
        exact_mod_cast this
      have hs2_pos : 0 < s2 := by
        have : (1 : ℝ) ≤ s2 := hR2.trans (hS2 s2 (mem_product.mp h2p).2).1
        exact_mod_cast this
      have hc1 : (r1 / t).Coprime (s1 / t) := by
        rw [← hg1]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s1 hr1_pos)
      have hc2 : (r2 / t).Coprime (s2 / t) := by
        rw [← hg2]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s2 hr2_pos)
      have hq1_pos : 0 < s1 / t := Nat.div_pos (Nat.le_of_dvd hs1_pos (hg1 ▸ Nat.gcd_dvd_right _ _)) ht1
      have hq2_pos : 0 < s2 / t := Nat.div_pos (Nat.le_of_dvd hs2_pos (hg2 ▸ Nat.gcd_dvd_right _ _)) ht1
      have hmul_r : ((r1 / t : ℕ) : ℝ) * ((s2 / t : ℕ) : ℝ) =
          ((r2 / t : ℕ) : ℝ) * ((s1 / t : ℕ) : ℝ) := by
        dsimp [φ] at heq
        rwa [div_eq_div_iff (by positivity) (by positivity)] at heq
      have hmul_n : (r1 / t) * (s2 / t) = (r2 / t) * (s1 / t) := by exact_mod_cast hmul_r
      have hq12 : s1 / t ∣ s2 / t := hc1.symm.dvd_of_dvd_mul_left ⟨r2 / t, hmul_n.trans (mul_comm _ _)⟩
      have hq21 : s2 / t ∣ s1 / t := hc2.symm.dvd_of_dvd_mul_left ⟨r1 / t, hmul_n.symm.trans (mul_comm _ _)⟩
      have hq_eq : s1 / t = s2 / t := Nat.dvd_antisymm hq12 hq21
      have hp_eq : r1 / t = r2 / t := Nat.eq_of_mul_eq_mul_right hq2_pos (hq_eq ▸ hmul_n)
      exact Prod.ext
        ((Nat.div_mul_cancel (hg1 ▸ Nat.gcd_dvd_left _ _)).symm.trans
          ((congrArg (· * t) hp_eq).trans (Nat.div_mul_cancel (hg2 ▸ Nat.gcd_dvd_left _ _))))
        ((Nat.div_mul_cancel (hg1 ▸ Nat.gcd_dvd_right _ _)).symm.trans
          ((congrArg (· * t) hq_eq).trans (Nat.div_mul_cancel (hg2 ▸ Nat.gcd_dvd_right _ _))))
    rw [← card_image_of_injOn hinj]
    let L_0 := Real.sqrt ((k1 : ℝ) / (k2 : ℝ)) - 4 * R1 ^ 2 * θ / Real.sqrt ((k1 : ℝ) * (k2 : ℝ))
    let W_0 := 8 * R1 ^ 2 * θ / Real.sqrt ((k1 : ℝ) * (k2 : ℝ))
    let D_0 := (t : ℝ) ^ 2 / (4 * R2 ^ 2)
    have hW_0 : 0 ≤ W_0 := by positivity
    have hD_0 : 0 < D_0 := by positivity
    refine (sf3_spacing_card (S_f.image φ) L_0 W_0 D_0 hW_0 hD_0 ?_ ?_).trans_eq ?_
    · intro x hx
      obtain ⟨⟨r, s⟩, hrs, rfl⟩ := mem_image.mp hx
      obtain ⟨hp, hg, _, hdist⟩ := mem_filter.mp hrs
      have hs0 : 0 < s := by
        have : (1 : ℝ) ≤ s := hR2.trans (hS2 s (mem_product.mp hp).2).1
        exact_mod_cast this
      have hdr : t ∣ r := hg ▸ Nat.gcd_dvd_left r s
      have hds : t ∣ s := hg ▸ Nat.gcd_dvd_right r s
      have htr : ((r / t : ℕ) : ℝ) * t = r := by exact_mod_cast Nat.div_mul_cancel hdr
      have hts : ((s / t : ℕ) : ℝ) * t = s := by exact_mod_cast Nat.div_mul_cancel hds
      have hq_pos : (0 : ℝ) < ((s / t : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hs0 hds) ht1
      have hφ_eq : φ (r, s) = (r : ℝ) / (s : ℝ) := by
        dsimp [φ]; rw [← htr, ← hts]; field_simp
      have hr_hi : (r : ℝ) < 2 * R1 := (hS1 r (mem_product.mp hp).1).2
      have hr_lo : R1 ≤ (r : ℝ) := (hS1 r (mem_product.mp hp).1).1
      have hs_lo : R2 ≤ (s : ℝ) := (hS2 s (mem_product.mp hp).2).1
      have hsq_dist : |(r : ℝ) ^ 2 / (s : ℝ) ^ 2 - (k1 : ℝ) / (k2 : ℝ)| ≤ 4 * R1 ^ 2 * θ / (k2 : ℝ) := by
        have h1 : (r : ℝ) ^ 2 / (s : ℝ) ^ 2 - (k1 : ℝ) / (k2 : ℝ) =
            -((r : ℝ) ^ 2 / (k2 : ℝ)) * ((k1 : ℝ) / (r : ℝ) ^ 2 - (k2 : ℝ) / (s : ℝ) ^ 2) := by
          have hr0 : (r : ℝ) ≠ 0 := by linarith
          have hs0' : (s : ℝ) ≠ 0 := by linarith
          have hk20 : (k2 : ℝ) ≠ 0 := by positivity
          field_simp; ring
        rw [h1, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ 2 / (k2 : ℝ))]
        calc
          ((r : ℝ) ^ 2 / (k2 : ℝ)) * |(k1 : ℝ) / (r : ℝ) ^ 2 - (k2 : ℝ) / (s : ℝ) ^ 2|
            ≤ ((2 * R1) ^ 2 / (k2 : ℝ)) * θ :=
              mul_le_mul (div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hr_hi.le) (by positivity))
                hdist (abs_nonneg _) (by positivity)
          _ = 4 * R1 ^ 2 * θ / (k2 : ℝ) := by ring
      have hrt_diff : |φ (r, s) - Real.sqrt ((k1 : ℝ) / (k2 : ℝ))| ≤
          4 * R1 ^ 2 * θ / Real.sqrt ((k1 : ℝ) * (k2 : ℝ)) := by
        rw [hφ_eq]
        have hk_pos : 0 < Real.sqrt ((k1 : ℝ) / (k2 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        have hsum_pos : 0 < (r : ℝ) / (s : ℝ) + Real.sqrt ((k1 : ℝ) / (k2 : ℝ)) := by positivity
        have hfac : ((r : ℝ) / (s : ℝ) - Real.sqrt ((k1 : ℝ) / (k2 : ℝ))) *
            ((r : ℝ) / (s : ℝ) + Real.sqrt ((k1 : ℝ) / (k2 : ℝ))) =
            (r : ℝ) ^ 2 / (s : ℝ) ^ 2 - (k1 : ℝ) / (k2 : ℝ) := by
          ring_nf; rw [Real.sq_sqrt (by positivity)]
        have h1 : |(r : ℝ) / (s : ℝ) - Real.sqrt ((k1 : ℝ) / (k2 : ℝ))| =
            |(r : ℝ) ^ 2 / (s : ℝ) ^ 2 - (k1 : ℝ) / (k2 : ℝ)| /
              ((r : ℝ) / (s : ℝ) + Real.sqrt ((k1 : ℝ) / (k2 : ℝ))) := by
          rw [← hfac, abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']
        rw [h1]
        calc
          |(r : ℝ) ^ 2 / (s : ℝ) ^ 2 - (k1 : ℝ) / (k2 : ℝ)| /
              ((r : ℝ) / (s : ℝ) + Real.sqrt ((k1 : ℝ) / (k2 : ℝ)))
            ≤ (4 * R1 ^ 2 * θ / (k2 : ℝ)) / Real.sqrt ((k1 : ℝ) / (k2 : ℝ)) :=
              div_le_div₀ (by positivity) hsq_dist hk_pos
                (by linarith [show (0 : ℝ) ≤ (r : ℝ) / s by positivity])
          _ = 4 * R1 ^ 2 * θ / Real.sqrt ((k1 : ℝ) * (k2 : ℝ)) := by
              rw [div_div, Real.sqrt_div (by positivity)]
              have hsqk : (k2 : ℝ) / Real.sqrt (k2 : ℝ) = Real.sqrt (k2 : ℝ) := by
                rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne', Real.mul_self_sqrt (by positivity)]
              rw [show (k2 : ℝ) * (Real.sqrt (k1 : ℝ) / Real.sqrt (k2 : ℝ)) =
                  Real.sqrt (k1 : ℝ) * ((k2 : ℝ) / Real.sqrt (k2 : ℝ)) by ring, hsqk,
                ← Real.sqrt_mul (by positivity)]
      have hmem := abs_sub_le_iff.mp hrt_diff
      have hw2 : W_0 = 2 * (4 * R1 ^ 2 * θ / Real.sqrt ((k1 : ℝ) * (k2 : ℝ))) := by
        dsimp [W_0]; ring
      exact ⟨by dsimp [L_0]; linarith, by dsimp [L_0]; linarith⟩
    · intro x hx y hy hxy
      obtain ⟨⟨r1, s1⟩, h1, rfl⟩ := mem_image.mp hx
      obtain ⟨⟨r2, s2⟩, h2, rfl⟩ := mem_image.mp hy
      obtain ⟨hp1, hg1, _, _⟩ := mem_filter.mp h1
      obtain ⟨hp2, hg2, _, _⟩ := mem_filter.mp h2
      have hs1_pos : 0 < s1 := by
        have : (1 : ℝ) ≤ s1 := hR2.trans (hS2 s1 (mem_product.mp hp1).2).1
        exact_mod_cast this
      have hs2_pos : 0 < s2 := by
        have : (1 : ℝ) ≤ s2 := hR2.trans (hS2 s2 (mem_product.mp hp2).2).1
        exact_mod_cast this
      have hds1 : t ∣ s1 := hg1 ▸ Nat.gcd_dvd_right r1 s1
      have hds2 : t ∣ s2 := hg2 ▸ Nat.gcd_dvd_right r2 s2
      have hq1_pos : (0 : ℝ) < ((s1 / t : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hs1_pos hds1) ht1
      have hq2_pos : (0 : ℝ) < ((s2 / t : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hs2_pos hds2) ht1
      have hq1_le : ((s1 / t : ℕ) : ℝ) ≤ 2 * R2 / (t : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hts : ((s1 / t : ℕ) : ℝ) * t = s1 := by exact_mod_cast Nat.div_mul_cancel hds1
        rw [hts]; exact (hS2 s1 (mem_product.mp hp1).2).2.le
      have hq2_le : ((s2 / t : ℕ) : ℝ) ≤ 2 * R2 / (t : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hts : ((s2 / t : ℕ) : ℝ) * t = s2 := by exact_mod_cast Nat.div_mul_cancel hds2
        rw [hts]; exact (hS2 s2 (mem_product.mp hp2).2).2.le
      let p1 := r1 / t; let q1 := s1 / t; let p2 := r2 / t; let q2 := s2 / t
      have hdiff : φ (r1, s1) - φ (r2, s2) =
          ((((p1 : ℤ) * (q2 : ℤ) - (p2 : ℤ) * (q1 : ℤ) : ℤ)) : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := by
        change (p1 : ℝ) / (q1 : ℝ) - (p2 : ℝ) / (q2 : ℝ) = _
        rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          Int.cast_natCast, Int.cast_natCast]
        have hq1_ne : (q1 : ℝ) ≠ 0 := hq1_pos.ne'
        have hq2_ne : (q2 : ℝ) ≠ 0 := hq2_pos.ne'
        field_simp [hq1_ne, hq2_ne]
      have hnz : (p1 : ℤ) * (q2 : ℤ) - (p2 : ℤ) * (q1 : ℤ) ≠ 0 := by
        intro h0; apply hxy; rw [← sub_eq_zero, hdiff]
        have h1' : ((((p1 : ℤ) * (q2 : ℤ) - (p2 : ℤ) * (q1 : ℤ) : ℤ)) : ℝ) = 0 := by exact_mod_cast h0
        rw [h1', zero_div]
      have hnum : (1 : ℝ) ≤ |((((p1 : ℤ) * (q2 : ℤ) - (p2 : ℤ) * (q1 : ℤ) : ℤ)) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hnz
      dsimp only [D_0]
      rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (q1 : ℝ) * (q2 : ℝ))]
      have hden : (q1 : ℝ) * (q2 : ℝ) ≤ 4 * R2 ^ 2 / (t : ℝ) ^ 2 := by
        have := mul_le_mul hq1_le hq2_le hq2_pos.le (by positivity)
        linarith [show (2 * R2 / (t : ℝ)) * (2 * R2 / (t : ℝ)) = 4 * R2 ^ 2 / (t : ℝ) ^ 2 by ring]
      calc
        (t : ℝ) ^ 2 / (4 * R2 ^ 2)
          = 1 / (4 * R2 ^ 2 / (t : ℝ) ^ 2) := by field_simp
        _ ≤ 1 / ((q1 : ℝ) * (q2 : ℝ)) := one_div_le_one_div_of_le (by positivity) hden
        _ ≤ |((((p1 : ℤ) * (q2 : ℤ) - (p2 : ℤ) * (q1 : ℤ) : ℤ)) : ℝ)| / ((q1 : ℝ) * (q2 : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
    · unfold W_0 D_0; field_simp; ring
  have hw_nn : 0 ≤ 128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) := by positivity
  calc
    ∑ t ∈ Icc 1 T0, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
        ((((S1 ×ˢ S2).filter _).card : ℕ) : ℝ) * (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2))
      ≤ ∑ t ∈ Icc 1 T0, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
          (32 * R1 ^ 2 * R2 ^ 2 * θ / ((t : ℝ) ^ 2 * Real.sqrt ((k1 : ℝ) * (k2 : ℝ))) + 1) *
          (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) := by
        refine sum_le_sum fun t ht => sum_le_sum fun k1 hk1 => sum_le_sum fun k2 hk2 => ?_
        exact mul_le_mul_of_nonneg_right (hkt t k1 k2 ht hk1 hk2) hw_nn
    _ = (∑ t ∈ Icc 1 T0, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
          4096 * u ^ 2 * θ / (m_pow ^ 2 * (t : ℝ) ^ 2 * Real.sqrt ((k1 : ℝ) * (k2 : ℝ)))) +
        (∑ _t ∈ Icc 1 T0, ∑ _k1 ∈ Icc 1 K1, ∑ _k2 ∈ Icc 1 K2,
          128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) := by
        simp_rw [add_mul, sum_add_distrib]
        congr 1
        · refine sum_congr rfl fun t ht => sum_congr rfl fun k1 hk1 => sum_congr rfl fun k2 hk2 => ?_
          have hR10 : R1 ≠ 0 := by linarith
          have hR20 : R2 ≠ 0 := by linarith
          field_simp; ring
        · simp_rw [one_mul]
    _ ≤ 100000 * u * R1 * R2 * θ / m_pow + 1024 * (T0 : ℝ) := by
        refine add_le_add ?_ ?_
        · have hk_sum : ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2, (1 : ℝ) / Real.sqrt ((k1 : ℝ) * (k2 : ℝ)) ≤
              12 * m_pow * R1 * R2 / u := by
            have hfac : ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2, (1 : ℝ) / Real.sqrt ((k1 : ℝ) * (k2 : ℝ)) =
                (∑ k1 ∈ Icc 1 K1, (1 : ℝ) / Real.sqrt (k1 : ℝ)) *
                (∑ k2 ∈ Icc 1 K2, (1 : ℝ) / Real.sqrt (k2 : ℝ)) := by
              rw [sum_mul_sum]; refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
              rw [Real.sqrt_mul (Nat.cast_nonneg k1)]; ring
            rw [hfac]
            have h1 := (sf3_inv_sqrt_sum_le K1).trans
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK1) (by norm_num))
            have h2 := (sf3_inv_sqrt_sum_le K2).trans
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK2) (by norm_num))
            have hnn2 : 0 ≤ ∑ k2 ∈ Icc 1 K2, (1 : ℝ) / Real.sqrt (k2 : ℝ) :=
              sum_nonneg fun _ _ => by positivity
            have hprod := mul_le_mul h1 h2 hnn2 (by positivity)
            refine hprod.trans ?_
            have hsq1 : Real.sqrt (m_pow * R1 ^ 2 / u) * Real.sqrt (8 * m_pow * R2 ^ 2 / u) =
                Real.sqrt 8 * (m_pow * R1 * R2 / u) := by
              rw [← Real.sqrt_mul (by positivity)]
              have heq : m_pow * R1 ^ 2 / u * (8 * m_pow * R2 ^ 2 / u) =
                  8 * (m_pow * R1 * R2 / u) ^ 2 := by ring
              rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
            rw [show (2 * Real.sqrt (m_pow * R1 ^ 2 / u)) * (2 * Real.sqrt (8 * m_pow * R2 ^ 2 / u)) =
                4 * (Real.sqrt (m_pow * R1 ^ 2 / u) * Real.sqrt (8 * m_pow * R2 ^ 2 / u)) by ring,
              hsq1]
            have hs8 : Real.sqrt 8 ≤ 3 := by
              rw [Real.sqrt_le_iff]; norm_num
            have hX : 0 ≤ m_pow * R1 * R2 / u := by positivity
            exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs8 hX) (by norm_num)).trans_eq (by ring)
          have ht_sum : ∑ t ∈ Icc 1 T0, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 2 := by
            by_cases h0 : T0 = 0
            · simp [h0]
            have h1 : 1 ≤ T0 := Nat.pos_of_ne_zero h0
            have hsp : Icc 1 T0 = insert 1 (Ioc 1 T0) := by
              ext k; simp only [mem_insert, mem_Icc, mem_Ioc]; omega
            rw [hsp, sum_insert (by simp)]
            have := sf3_inv_sq_sum_le 1 T0 le_rfl h1
            rw [Nat.cast_one, div_one] at this; linarith
          calc
            ∑ t ∈ Icc 1 T0, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
                4096 * u ^ 2 * θ / (m_pow ^ 2 * (t : ℝ) ^ 2 * Real.sqrt ((k1 : ℝ) * (k2 : ℝ)))
              = (4096 * u ^ 2 * θ / m_pow ^ 2) *
                  ((∑ t ∈ Icc 1 T0, (1 : ℝ) / (t : ℝ) ^ 2) *
                    (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2, (1 : ℝ) / Real.sqrt ((k1 : ℝ) * (k2 : ℝ)))) := by
                rw [sum_mul, mul_sum]; refine sum_congr rfl fun t _ => ?_
                rw [mul_sum, mul_sum]; refine sum_congr rfl fun k1 _ => ?_
                rw [mul_sum, mul_sum]; refine sum_congr rfl fun k2 _ => by ring
            _ ≤ (4096 * u ^ 2 * θ / m_pow ^ 2) * (2 * (12 * m_pow * R1 * R2 / u)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul ht_sum hk_sum (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by norm_num)
            _ = 98304 * u * R1 * R2 * θ / m_pow := by field_simp; ring
            _ ≤ 100000 * u * R1 * R2 * θ / m_pow := by gcongr; norm_num
        · rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [add_tsub_cancel_right]
          simp_rw [sum_const, Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right]
          calc
            (T0 : ℝ) * ((K1 : ℝ) * ((K2 : ℝ) * (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2))))
              ≤ (T0 : ℝ) * ((m_pow * R1 ^ 2 / u) * ((8 * m_pow * R2 ^ 2 / u) *
                  (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)))) := by
                gcongr
            _ = 1024 * (T0 : ℝ) := by field_simp; ring

lemma sf3_near_t_mid (u R1 R2 m_pow θ : ℝ) (K1 K2 T0 T1 : ℕ) (S1 S2 : Finset ℕ)
    (hu : 0 < u) (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (hm : 1 ≤ m_pow) (hθ : 0 < θ)
    (hθ_bd : 4 * R2 ^ 2 * θ ≤ 1 / 2)
    (hT0 : 1 ≤ T0) (hT01 : T0 ≤ T1) (hT1_u : u ≤ m_pow * (T1 : ℝ) ^ 2)
    (hK1 : (K1 : ℝ) ≤ m_pow * R1 ^ 2 / u)
    (hS1 : ∀ r ∈ S1, R1 ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R1)
    (hS2 : ∀ r ∈ S2, R2 ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R2) :
    ∑ t ∈ Ioc T0 T1, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
      ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
        0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
        |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
      (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) ≤
    32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (m_pow * (T0 : ℝ) ^ 3) := by
  classical
  have ht_term (t : ℕ) (ht : t ∈ Ioc T0 T1) :
      (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
        ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
          0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
          |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) ≤
      256 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 3 * R2 ^ 3 * θ / (u * (t : ℝ) ^ 4) := by
    have ht1 : 1 ≤ t := (lt_of_le_of_lt hT0 (mem_Ioc.mp ht).1).le
    have ht_le : t ≤ T1 := (mem_Ioc.mp ht).2
    let P_hi := ⌊2 * R1 / (t : ℝ)⌋₊
    let Q_hi := ⌊2 * R2 / (t : ℝ)⌋₊
    have hsplit_pq :
        (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
          ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
            0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) ≤
        ∑ p ∈ (Icc 1 P_hi).filter (fun p : ℕ => R1 / (t : ℝ) ≤ (p : ℝ)),
          ∑ q ∈ (Icc 1 Q_hi).filter (fun q => p.Coprime q),
            ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
              if (t * p) ∈ S1 ∧ (t * q) ∈ S2 ∧
                0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
                |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ
              then (1 : ℝ) else 0 := by
      simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      conv_lhs => enter [2, k1]; rw [sum_comm]
      rw [sum_comm]
      have hsub_pq : (S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t) ⊆
          (((((Icc 1 P_hi).filter (fun p : ℕ => R1 / (t : ℝ) ≤ (p : ℝ))) ×ˢ
            Icc 1 Q_hi).filter (fun pq => pq.1.Coprime pq.2)).image (fun pq => (t * pq.1, t * pq.2))) := by
        intro ⟨r1, r2⟩ hrs
        obtain ⟨hp, hg⟩ := mem_filter.mp hrs
        have hr1 := hS1 r1 (mem_product.mp hp).1
        have hr2 := hS2 r2 (mem_product.mp hp).2
        have hr1_pos : 0 < r1 := by have : (1 : ℝ) ≤ r1 := hR1.trans hr1.1; exact_mod_cast this
        have hr2_pos : 0 < r2 := by have : (1 : ℝ) ≤ r2 := hR2.trans hr2.1; exact_mod_cast this
        have hd1 : t ∣ r1 := hg ▸ Nat.gcd_dvd_left _ _
        have hd2 : t ∣ r2 := hg ▸ Nat.gcd_dvd_right _ _
        have hp_le : r1 / t ≤ P_hi := by
          rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
          have h1 : ((r1 / t : ℕ) : ℝ) * (t : ℝ) = (r1 : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd1
          rw [h1]; exact hr1.2.le
        have hq_le : r2 / t ≤ Q_hi := by
          rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
          have h1 : ((r2 / t : ℕ) : ℝ) * (t : ℝ) = (r2 : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd2
          rw [h1]; exact hr2.2.le
        have hp_ge : R1 / (t : ℝ) ≤ ((r1 / t : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : ((r1 / t : ℕ) : ℝ) * (t : ℝ) = (r1 : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd1
          rw [h1]; exact hr1.1
        have hcop : (r1 / t).Coprime (r2 / t) := by
          rw [← hg]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left r2 hr1_pos)
        refine mem_image.mpr ⟨(r1 / t, r2 / t), mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
          ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1_pos hd1) ht1, hp_le⟩, hp_ge⟩,
          mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr2_pos hd2) ht1, hq_le⟩⟩, hcop⟩, ?_⟩
        exact Prod.ext (Nat.mul_div_cancel' hd1) (Nat.mul_div_cancel' hd2)
      have hinj_pq : Set.InjOn (fun pq : ℕ × ℕ => (t * pq.1, t * pq.2))
          (((((Icc 1 P_hi).filter (fun p : ℕ => R1 / (t : ℝ) ≤ (p : ℝ))) ×ˢ Icc 1 Q_hi).filter
            (fun pq => pq.1.Coprime pq.2)) : Set (ℕ × ℕ)) := by
        intro ⟨p1, q1⟩ _ ⟨p2, q2⟩ _ h
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left ht1 (congrArg Prod.fst h))
          (Nat.eq_of_mul_eq_mul_left ht1 (congrArg Prod.snd h))
      have hrew : (∑ rs ∈ S1 ×ˢ S2, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
            if rs.1.gcd rs.2 = t ∧ 0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ then (1 : ℝ) else 0) =
          ∑ rs ∈ (S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t), ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
            if rs.1 ∈ S1 ∧ rs.2 ∈ S2 ∧ 0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ then (1 : ℝ) else 0 := by
        rw [sum_filter]
        refine sum_congr rfl fun rs hrs => ?_
        have h12 := mem_product.mp hrs
        by_cases hg : rs.1.gcd rs.2 = t
        · rw [if_pos hg]
          refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
          simp [hg, h12.1, h12.2]
        · rw [if_neg hg]
          simp [hg]
      rw [hrew]
      refine le_trans (sum_le_sum_of_subset_of_nonneg hsub_pq fun _ _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity) ?_
      rw [sum_image hinj_pq, sum_filter, sum_product]
      refine le_of_eq (sum_congr rfl fun p _ => ?_)
      rw [sum_filter]
    have hpq_bd (p q : ℕ) (hp : p ∈ (Icc 1 P_hi).filter (fun p : ℕ => R1 / (t : ℝ) ≤ (p : ℝ)))
        (hq : q ∈ (Icc 1 Q_hi).filter (fun q => p.Coprime q)) :
        (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
          if (t * p) ∈ S1 ∧ (t * q) ∈ S2 ∧
            0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
            |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ
          then (1 : ℝ) else 0) ≤
        40 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 * R2 ^ 2 * θ / (u * (t : ℝ) ^ 2) := by
      have hp_mem := mem_filter.mp hp
      have hq_mem := mem_filter.mp hq
      have hp_pos : 0 < p := (mem_Icc.mp hp_mem.1).1
      have hq_pos : 0 < q := (mem_Icc.mp hq_mem.1).1
      have hcop : p.Coprime q := hq_mem.2
      have hp_le_r : (p : ℝ) ≤ 2 * R1 / (t : ℝ) :=
        (Nat.cast_le.mpr (mem_Icc.mp hp_mem.1).2).trans (Nat.floor_le (by positivity))
      by_cases hmem_rs : (t * p) ∈ S1 ∧ (t * q) ∈ S2
      swap
      · have hzero : ∀ k1 k2 : ℕ, ¬ ((t * p) ∈ S1 ∧ (t * q) ∈ S2 ∧
            0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
            |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ) :=
          fun _ _ h => hmem_rs ⟨h.1, h.2.1⟩
        simp only [hzero, ↓reduceIte, sum_const_zero]
        positivity
      have htq_lt : ((t * q : ℕ) : ℝ) ^ 2 < 4 * R2 ^ 2 := by
        have := (hS2 (t * q) hmem_rs.2).2
        nlinarith [show (0 : ℝ) ≤ ((t * q : ℕ) : ℝ) from Nat.cast_nonneg _]
      have hk2_le (k1 : ℕ) :
          (∑ k2 ∈ Icc 1 K2,
            if (t * p) ∈ S1 ∧ (t * q) ∈ S2 ∧
              0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
              |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ
            then (1 : ℝ) else 0) ≤
          if ∃ k2 ∈ Icc 1 K2,
            0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
            |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ
          then (1 : ℝ) else 0 := by
        by_cases hex : ∃ k2 ∈ Icc 1 K2,
            0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
            |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ
        · rw [if_pos hex]
          obtain ⟨k2_0, hk2_0, _, hle0⟩ := hex
          have huniq : ∀ k2 ∈ Icc 1 K2,
              (0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
               |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ) → k2 = k2_0 := by
            intro k2 hk2 ⟨_, hle⟩
            have hq0 : (q : ℝ) ≠ 0 := by positivity
            have hp0 : (p : ℝ) ≠ 0 := by positivity
            have ht0 : (t : ℝ) ≠ 0 := by positivity
            have h1 : |(k1 : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (k2 : ℝ)| < 1 / 2 := by
              have heq : (k1 : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (k2 : ℝ) =
                  ((t * q : ℕ) : ℝ) ^ 2 * ((k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2) := by
                push_cast; field_simp
              rw [heq, abs_mul, abs_of_pos (by positivity : 0 < ((t * q : ℕ) : ℝ) ^ 2)]
              have := (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt (mul_lt_mul_of_pos_right htq_lt hθ)
              linarith
            have h0 : |(k1 : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (k2_0 : ℝ)| < 1 / 2 := by
              have heq : (k1 : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (k2_0 : ℝ) =
                  ((t * q : ℕ) : ℝ) ^ 2 * ((k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2_0 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2) := by
                push_cast; field_simp
              rw [heq, abs_mul, abs_of_pos (by positivity : 0 < ((t * q : ℕ) : ℝ) ^ 2)]
              have := (mul_le_mul_of_nonneg_left hle0 (by positivity)).trans_lt (mul_lt_mul_of_pos_right htq_lt hθ)
              linarith
            have hd : |(k2 : ℝ) - (k2_0 : ℝ)| < 1 := by
              have := abs_sub_le (k2 : ℝ) ((k1 : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2) (k2_0 : ℝ)
              rw [abs_sub_comm (k2 : ℝ) ((k1 : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2)] at this; linarith
            have hz : |(k2 : ℤ) - (k2_0 : ℤ)| < 1 := by exact_mod_cast hd
            have h0z : (k2 : ℤ) - (k2_0 : ℤ) = 0 := by
              rcases le_or_gt 0 ((k2 : ℤ) - (k2_0 : ℤ)) with h | h
              · rw [abs_of_nonneg h] at hz; omega
              · rw [abs_of_neg h] at hz; omega
            exact_mod_cast sub_eq_zero.mp h0z
          calc
            _ ≤ ∑ k2 ∈ Icc 1 K2, if k2 = k2_0 then (1 : ℝ) else 0 := by
                refine sum_le_sum fun k2 hk2 => ?_
                split_ifs with ha hb
                · rfl
                · exact (hb (huniq k2 hk2 ha.2.2)).elim
                · norm_num
                · rfl
            _ = 1 := by rw [sum_ite_eq' (Icc 1 K2) k2_0 (fun _ => (1 : ℝ)), if_pos hk2_0]
        · rw [if_neg hex, sum_eq_zero]
          intro k2 hk2; split_ifs with ha
          · exact (hex ⟨k2, hk2, ha.2.2⟩).elim
          · rfl
      let N_blk := K1 / p ^ 2 + 1
      let W_mod := 4 * R2 ^ 2 * θ
      let S_mod := (Icc 1 (p ^ 2)).filter (fun k' : ℕ =>
        ∃ j : ℤ, (k' : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 ≠ (j : ℝ) ∧
          |(k' : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (j : ℝ)| < W_mod)
      have hmod_bd : (S_mod.card : ℝ) ≤ 8 * (p : ℝ) ^ 2 * R2 ^ 2 * θ := by
        have := sf3_coprime_mod_count p q hp_pos hcop W_mod (by positivity)
        dsimp [W_mod] at this
        linarith
      have hblk_cov : (∑ k1 ∈ Icc 1 K1,
          if ∃ k2 ∈ Icc 1 K2,
            0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
            |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ
          then (1 : ℝ) else 0) ≤ (N_blk : ℝ) * (S_mod.card : ℝ) := by
        let blk (m : ℕ) : Finset ℕ := S_mod.image (fun k' => m * p ^ 2 + k')
        let P_k1 : ℕ → Prop := fun k1 => ∃ k2 ∈ Icc 1 K2,
            0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
            |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ
        letI : DecidablePred P_k1 := Classical.decPred P_k1
        let S_k1 : Finset ℕ := (Icc 1 K1).filter P_k1
        have hcov : S_k1 ⊆ (range N_blk).biUnion blk := by
          intro k1 hk1
          have hk1_f := mem_filter.mp hk1
          have hk1_mem : k1 ∈ Icc 1 K1 := hk1_f.1
          obtain ⟨k2, _, hpos, hle⟩ := hk1_f.2
          have hk1_pos : 1 ≤ k1 := (mem_Icc.mp hk1_mem).1
          have hk1_le : k1 ≤ K1 := (mem_Icc.mp hk1_mem).2
          have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
          let m := (k1 - 1) / p ^ 2
          let k' := (k1 - 1) % p ^ 2 + 1
          have hm_lt : m < N_blk := by
            dsimp [m, N_blk]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
          have hk'_mem : k' ∈ Icc 1 (p ^ 2) :=
            mem_Icc.mpr ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt (Nat.mod_lt _ hp2_pos)⟩
          have hk1_eq : m * p ^ 2 + k' = k1 := by
            dsimp [m, k']
            have := Nat.div_add_mod' (k1 - 1) (p ^ 2)
            omega
          have hk'_mod : k' ∈ S_mod := by
            refine mem_filter.mpr ⟨hk'_mem, (k2 : ℤ) - (m * q ^ 2 : ℕ), ?_, ?_⟩
            · intro heq
              apply hpos.ne'
              have hq0 : (q : ℝ) ≠ 0 := by positivity
              have hp0 : (p : ℝ) ≠ 0 := by positivity
              have ht0 : (t : ℝ) ≠ 0 := by positivity
              have heq1 : (k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2 =
                  ((k' : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (((k2 : ℤ) - (m * q ^ 2 : ℕ) : ℤ) : ℝ)) /
                    ((t : ℝ) ^ 2 * (q : ℝ) ^ 2) := by
                rw [← hk1_eq]; push_cast; field_simp; ring
              rw [heq1, sub_eq_zero.mpr heq, zero_div, abs_zero]
            · have heq1 : (k' : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (((k2 : ℤ) - (m * q ^ 2 : ℕ) : ℤ) : ℝ) =
                  ((t * q : ℕ) : ℝ) ^ 2 * ((k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2) := by
                rw [← hk1_eq]; push_cast; field_simp; ring
              rw [heq1, abs_mul, abs_of_pos (by positivity : 0 < ((t * q : ℕ) : ℝ) ^ 2)]
              exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt (mul_lt_mul_of_pos_right htq_lt hθ)
          exact mem_biUnion.mpr ⟨m, mem_range.mpr hm_lt, mem_image.mpr ⟨k', hk'_mod, hk1_eq⟩⟩
        have hsum_eq : (∑ k1 ∈ Icc 1 K1,
            if ∃ k2 ∈ Icc 1 K2,
              0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
              |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ
            then (1 : ℝ) else 0) = (S_k1.card : ℝ) := by
          have hs1 : (S_k1.card : ℝ) = ∑ _k1 ∈ S_k1, (1 : ℝ) := by simp
          rw [hs1, Finset.sum_filter]
        rw [hsum_eq]
        have hc1 : (S_k1.card : ℝ) ≤ (((range N_blk).biUnion blk).card : ℝ) := by
          exact_mod_cast card_le_card hcov
        have hc2 : (((range N_blk).biUnion blk).card : ℝ) ≤ ∑ _m ∈ range N_blk, (S_mod.card : ℝ) := by
          exact_mod_cast (card_biUnion_le.trans (sum_le_sum fun m _ => card_image_le))
        rw [sum_const, card_range, nsmul_eq_mul] at hc2
        exact hc1.trans hc2
      have hsum_k12 : (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
          if (t * p) ∈ S1 ∧ (t * q) ∈ S2 ∧
            0 < |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ∧
            |(k1 : ℝ) / ((t * p : ℕ) : ℝ) ^ 2 - (k2 : ℝ) / ((t * q : ℕ) : ℝ) ^ 2| ≤ θ
          then (1 : ℝ) else 0) ≤ (N_blk : ℝ) * (8 * (p : ℝ) ^ 2 * R2 ^ 2 * θ) :=
        (sum_le_sum fun k1 _ => hk2_le k1).trans
          (hblk_cov.trans (mul_le_mul_of_nonneg_left hmod_bd (Nat.cast_nonneg _)))
      refine hsum_k12.trans ?_
      have hN_le : (N_blk : ℝ) * (p : ℝ) ^ 2 ≤ 5 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 / (u * (t : ℝ) ^ 2) := by
        have hN_eq : (N_blk : ℝ) * (p : ℝ) ^ 2 ≤ (K1 : ℝ) + (p : ℝ) ^ 2 := by
          dsimp [N_blk]
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          gcongr
          exact_mod_cast Nat.div_mul_le_self K1 (p ^ 2)
        have hK1' : (K1 : ℝ) ≤ m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 / (u * (t : ℝ) ^ 2) := by
          refine hK1.trans ?_
          rw [div_le_div_iff₀ hu (by positivity)]
          have htT1 : (t : ℝ) ^ 2 ≤ (T1 : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left ht_le 2
          calc
            m_pow * R1 ^ 2 * (u * (t : ℝ) ^ 2) = (m_pow * R1 ^ 2 * u) * (t : ℝ) ^ 2 := by ring
            _ ≤ (m_pow * R1 ^ 2 * u) * (T1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left htT1 (by positivity)
            _ = m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 * u := by ring
        have hp2_le : (p : ℝ) ^ 2 ≤ 4 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 / (u * (t : ℝ) ^ 2) := by
          have hp2_r : (p : ℝ) ^ 2 ≤ 4 * R1 ^ 2 / (t : ℝ) ^ 2 := by
            have := sq_le_sq' (by linarith) hp_le_r
            linarith [show (2 * R1 / (t : ℝ)) ^ 2 = 4 * R1 ^ 2 / (t : ℝ) ^ 2 by ring]
          refine hp2_r.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc
            4 * R1 ^ 2 * (u * (t : ℝ) ^ 2) = (4 * R1 ^ 2 * (t : ℝ) ^ 2) * u := by ring
            _ ≤ (4 * R1 ^ 2 * (t : ℝ) ^ 2) * (m_pow * (T1 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hT1_u (by positivity)
            _ = 4 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 * (t : ℝ) ^ 2 := by ring
        calc
          (N_blk : ℝ) * (p : ℝ) ^ 2 ≤ (K1 : ℝ) + (p : ℝ) ^ 2 := hN_eq
          _ ≤ m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 / (u * (t : ℝ) ^ 2) +
              4 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 / (u * (t : ℝ) ^ 2) := add_le_add hK1' hp2_le
          _ = 5 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 / (u * (t : ℝ) ^ 2) := by ring
      calc
        (N_blk : ℝ) * (8 * (p : ℝ) ^ 2 * R2 ^ 2 * θ)
          = ((N_blk : ℝ) * (p : ℝ) ^ 2) * (8 * R2 ^ 2 * θ) := by ring
        _ ≤ (5 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 / (u * (t : ℝ) ^ 2)) * (8 * R2 ^ 2 * θ) :=
            mul_le_mul_of_nonneg_right hN_le (by positivity)
        _ = 40 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 * R2 ^ 2 * θ / (u * (t : ℝ) ^ 2) := by ring
    refine hsplit_pq.trans ?_
    calc
      _ ≤ ∑ p ∈ (Icc 1 P_hi).filter (fun p : ℕ => R1 / (t : ℝ) ≤ (p : ℝ)),
            ∑ q ∈ (Icc 1 Q_hi).filter (fun q => p.Coprime q),
              (40 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 * R2 ^ 2 * θ / (u * (t : ℝ) ^ 2)) :=
          sum_le_sum fun p hp => sum_le_sum fun q hq => hpq_bd p q hp hq
      _ ≤ (P_hi : ℝ) * (Q_hi : ℝ) * (40 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 * R2 ^ 2 * θ / (u * (t : ℝ) ^ 2)) := by
          simp_rw [sum_const, nsmul_eq_mul]
          have hP : (((Icc 1 P_hi).filter (fun p : ℕ => R1 / (t : ℝ) ≤ (p : ℝ))).card : ℝ) ≤ (P_hi : ℝ) := by
            exact_mod_cast (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
          have hQ (p : ℕ) : (((Icc 1 Q_hi).filter (fun q => p.Coprime q)).card : ℝ) ≤ (Q_hi : ℝ) := by
            exact_mod_cast (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
          have hsumQ : ∑ p ∈ (Icc 1 P_hi).filter (fun p : ℕ => R1 / (t : ℝ) ≤ (p : ℝ)),
              ((((Icc 1 Q_hi).filter (fun q => p.Coprime q)).card : ℝ) *
                (40 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 * R2 ^ 2 * θ / (u * (t : ℝ) ^ 2))) ≤
              ∑ _p ∈ (Icc 1 P_hi).filter (fun p : ℕ => R1 / (t : ℝ) ≤ (p : ℝ)),
                ((Q_hi : ℝ) * (40 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 * R2 ^ 2 * θ / (u * (t : ℝ) ^ 2))) :=
            sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hQ p) (by positivity)
          refine hsumQ.trans ?_
          rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg _)) (by positivity)
      _ ≤ (2 * R1 / (t : ℝ)) * (2 * R2 / (t : ℝ)) *
            (40 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 2 * R2 ^ 2 * θ / (u * (t : ℝ) ^ 2)) := by
          have hP' : (P_hi : ℝ) ≤ 2 * R1 / (t : ℝ) := Nat.floor_le (by positivity)
          have hQ' : (Q_hi : ℝ) ≤ 2 * R2 / (t : ℝ) := Nat.floor_le (by positivity)
          gcongr
      _ = 160 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 3 * R2 ^ 3 * θ / (u * (t : ℝ) ^ 4) := by ring
      _ ≤ 256 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 3 * R2 ^ 3 * θ / (u * (t : ℝ) ^ 4) := by gcongr; norm_num
  have hw_nn : 0 ≤ 128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) := by positivity
  calc
    ∑ t ∈ Ioc T0 T1, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
        ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
          0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
          |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
        (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2))
      = ∑ t ∈ Ioc T0 T1, (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
          ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
            0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) *
          (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) := by
        refine sum_congr rfl fun t _ => ?_; rw [sum_mul]; refine sum_congr rfl fun k1 _ => (sum_mul _ _ _).symm
    _ ≤ ∑ t ∈ Ioc T0 T1,
          (256 * m_pow * (T1 : ℝ) ^ 2 * R1 ^ 3 * R2 ^ 3 * θ / (u * (t : ℝ) ^ 4)) *
          (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) :=
        sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (ht_term t ht) hw_nn
    _ = (32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / m_pow) *
          ∑ t ∈ Ioc T0 T1, (1 : ℝ) / (t : ℝ) ^ 4 := by
        rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
        have hm0 : m_pow ≠ 0 := by linarith
        have hu0 : u ≠ 0 := by linarith
        have hR10 : R1 ≠ 0 := by linarith
        have hR20 : R2 ≠ 0 := by linarith
        field_simp; ring
    _ ≤ (32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / m_pow) * (1 / (T0 : ℝ) ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          ∑ t ∈ Ioc T0 T1, (1 : ℝ) / (t : ℝ) ^ 4
            ≤ ∑ t ∈ Ioc T0 T1, (1 / (T0 : ℝ) ^ 2) * ((1 : ℝ) / (t : ℝ) ^ 2) := by
              refine sum_le_sum fun t ht => ?_
              have ht0 : (T0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (mem_Ioc.mp ht).1.le
              rw [show (1 : ℝ) / (t : ℝ) ^ 4 = (1 / (t : ℝ) ^ 2) * ((1 : ℝ) / (t : ℝ) ^ 2) by ring]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact one_div_le_one_div_of_le (by positivity) (by gcongr)
          _ = (1 / (T0 : ℝ) ^ 2) * ∑ t ∈ Ioc T0 T1, (1 : ℝ) / (t : ℝ) ^ 2 := (mul_sum _ _ _).symm
          _ ≤ (1 / (T0 : ℝ) ^ 2) * (1 / (T0 : ℝ)) :=
              mul_le_mul_of_nonneg_left (sf3_inv_sq_sum_le T0 T1 hT0 hT01) (by positivity)
          _ = 1 / (T0 : ℝ) ^ 3 := by ring
    _ = 32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (m_pow * (T0 : ℝ) ^ 3) := by ring

lemma sf3_near_t_hi (u R1 R2 m_pow θ : ℝ) (K1 K2 T1 T2 : ℕ) (S1 S2 : Finset ℕ)
    (hu : 0 < u) (hR1 : 1 ≤ R1) (hR12 : R1 ≤ R2) (hm : 1 ≤ m_pow) (hθ : 0 < θ)
    (hθ_bd : 4 * R2 ^ 2 * θ ≤ 1 / 2)
    (hT1 : 1 ≤ T1) (hT12 : T1 ≤ T2)
    (hK1 : (K1 : ℝ) ≤ m_pow * R1 ^ 2 / u)
    (hS1 : ∀ r ∈ S1, R1 ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R1)
    (hS2 : ∀ r ∈ S2, R2 ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R2) :
    ∑ t ∈ Ioc T1 T2, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
      ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
        0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
        |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
      (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) ≤
    512 * u / (m_pow * (T1 : ℝ)) := by
  have hR2 : 1 ≤ R2 := hR1.trans hR12
  have ht_term (t : ℕ) (ht : t ∈ Ioc T1 T2) :
      (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
        ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
          0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
          |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) ≤
      4 * m_pow * R1 ^ 3 * R2 / (u * (t : ℝ) ^ 2) := by
    have ht1 : 1 ≤ t := (lt_of_le_of_lt hT1 (mem_Ioc.mp ht).1).le
    let P_hi := ⌊2 * R1 / (t : ℝ)⌋₊
    let Q_hi := ⌊2 * R2 / (t : ℝ)⌋₊
    have hcard_eq : (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
        ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
          0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
          |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) =
        ∑ r1 ∈ S1, ∑ r2 ∈ S2, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
          (if r1.gcd r2 = t ∧ 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ then (1 : ℝ) else 0) := by
      simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_product]
      conv_lhs => enter [2, k1]; rw [sum_comm]
      rw [sum_comm]
      conv_lhs => enter [2, r1, 2, k1]; rw [sum_comm]
      conv_lhs => enter [2, r1]; rw [sum_comm]
    rw [hcard_eq]
    have hk2_le (r1 r2 k1 : ℕ) (hr1 : r1 ∈ S1) (hr2 : r2 ∈ S2) :
        (∑ k2 ∈ Icc 1 K2,
          if r1.gcd r2 = t ∧ 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ then (1 : ℝ) else 0) ≤
        if r1.gcd r2 = t then (1 : ℝ) else 0 := by
      by_cases hg : r1.gcd r2 = t
      · rw [if_pos hg]
        by_cases hex : ∃ k2 ∈ Icc 1 K2,
            0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
        · obtain ⟨k2_0, hk2_0, _, hle0⟩ := hex
          have huniq : ∀ k2 ∈ Icc 1 K2,
              (r1.gcd r2 = t ∧ 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
                |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ) → k2 = k2_0 := by
            intro k2 hk2 ⟨_, _, hle⟩
            have hr2_lt : (r2 : ℝ) ^ 2 < 4 * R2 ^ 2 := by
              have := (hS2 r2 hr2).2; nlinarith [show (0 : ℝ) ≤ r2 from Nat.cast_nonneg r2]
            have hdiff1 : |(k1 : ℝ) * (r2 : ℝ) ^ 2 / (r1 : ℝ) ^ 2 - (k2 : ℝ)| < 1 / 2 := by
              have hr10 : (r1 : ℝ) ≠ 0 := by linarith [(hS1 r1 hr1).1]
              have hr20 : (r2 : ℝ) ≠ 0 := by linarith [(hS2 r2 hr2).1]
              have heq : (k1 : ℝ) * (r2 : ℝ) ^ 2 / (r1 : ℝ) ^ 2 - (k2 : ℝ) =
                  (r2 : ℝ) ^ 2 * ((k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2) := by
                field_simp
              rw [heq, abs_mul, abs_of_pos (by positivity : 0 < (r2 : ℝ) ^ 2)]
              have := (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt (mul_lt_mul_of_pos_right hr2_lt hθ)
              linarith
            have hdiff0 : |(k1 : ℝ) * (r2 : ℝ) ^ 2 / (r1 : ℝ) ^ 2 - (k2_0 : ℝ)| < 1 / 2 := by
              have hr10 : (r1 : ℝ) ≠ 0 := by linarith [(hS1 r1 hr1).1]
              have hr20 : (r2 : ℝ) ≠ 0 := by linarith [(hS2 r2 hr2).1]
              have heq : (k1 : ℝ) * (r2 : ℝ) ^ 2 / (r1 : ℝ) ^ 2 - (k2_0 : ℝ) =
                  (r2 : ℝ) ^ 2 * ((k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2_0 : ℝ) / (r2 : ℝ) ^ 2) := by
                field_simp
              rw [heq, abs_mul, abs_of_pos (by positivity : 0 < (r2 : ℝ) ^ 2)]
              have := (mul_le_mul_of_nonneg_left hle0 (by positivity)).trans_lt (mul_lt_mul_of_pos_right hr2_lt hθ)
              linarith
            have hdiff : |(k2 : ℝ) - (k2_0 : ℝ)| < 1 := by
              have := abs_sub_le (k2 : ℝ) ((k1 : ℝ) * (r2 : ℝ) ^ 2 / (r1 : ℝ) ^ 2) (k2_0 : ℝ)
              rw [abs_sub_comm (k2 : ℝ) ((k1 : ℝ) * (r2 : ℝ) ^ 2 / (r1 : ℝ) ^ 2)] at this
              linarith
            have hz : |(k2 : ℤ) - (k2_0 : ℤ)| < 1 := by exact_mod_cast hdiff
            have h0 : (k2 : ℤ) - (k2_0 : ℤ) = 0 := by
              rcases le_or_gt 0 ((k2 : ℤ) - (k2_0 : ℤ)) with h | h
              · rw [abs_of_nonneg h] at hz; omega
              · rw [abs_of_neg h] at hz; omega
            exact_mod_cast sub_eq_zero.mp h0
          calc
            _ ≤ ∑ k2 ∈ Icc 1 K2, if k2 = k2_0 then (1 : ℝ) else 0 := by
                refine sum_le_sum fun k2 hk2 => ?_
                split_ifs with ha hb
                · rfl
                · exact (hb (huniq k2 hk2 ha)).elim
                · norm_num
                · rfl
            _ = 1 := by rw [sum_ite_eq' (Icc 1 K2) k2_0 (fun _ => (1 : ℝ)), if_pos hk2_0]
        · rw [sum_eq_zero]
          · norm_num
          · intro k2 hk2; split_ifs with ha
            · exact (hex ⟨k2, hk2, ha.2⟩).elim
            · rfl
      · rw [if_neg hg, sum_eq_zero]
        intro k2 _; simp [hg]
    let S_t := (S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t)
    have hS_t_card : (S_t.card : ℝ) ≤ 4 * R1 * R2 / (t : ℝ) ^ 2 := by
      have hinj_rs : Set.InjOn (fun rs : ℕ × ℕ => (rs.1 / t, rs.2 / t)) (S_t : Set (ℕ × ℕ)) := by
        intro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 heq
        have hg1 : r1.gcd s1 = t := (mem_filter.mp h1).2
        have hg2 : r2.gcd s2 = t := (mem_filter.mp h2).2
        exact Prod.ext
          ((Nat.div_mul_cancel (hg1 ▸ Nat.gcd_dvd_left _ _)).symm.trans
            ((congrArg (· * t) (congrArg Prod.fst heq)).trans
              (Nat.div_mul_cancel (hg2 ▸ Nat.gcd_dvd_left _ _))))
          ((Nat.div_mul_cancel (hg1 ▸ Nat.gcd_dvd_right _ _)).symm.trans
            ((congrArg (· * t) (congrArg Prod.snd heq)).trans
              (Nat.div_mul_cancel (hg2 ▸ Nat.gcd_dvd_right _ _))))
      have himg_sub : S_t.image (fun rs => (rs.1 / t, rs.2 / t)) ⊆ Icc 1 P_hi ×ˢ Icc 1 Q_hi := by
        intro ⟨p, q⟩ hpq
        obtain ⟨⟨r1, r2⟩, hrs, heq⟩ := mem_image.mp hpq
        have hp_eq : p = r1 / t := (congrArg Prod.fst heq).symm
        have hq_eq : q = r2 / t := (congrArg Prod.snd heq).symm
        subst hp_eq hq_eq
        obtain ⟨hp, hg⟩ := mem_filter.mp hrs
        have hr1 := hS1 r1 (mem_product.mp hp).1
        have hr2 := hS2 r2 (mem_product.mp hp).2
        have hr1_pos : 0 < r1 := by have : (1 : ℝ) ≤ r1 := hR1.trans hr1.1; exact_mod_cast this
        have hr2_pos : 0 < r2 := by have : (1 : ℝ) ≤ r2 := hR2.trans hr2.1; exact_mod_cast this
        have hd1 : t ∣ r1 := hg ▸ Nat.gcd_dvd_left _ _
        have hd2 : t ∣ r2 := hg ▸ Nat.gcd_dvd_right _ _
        have hp_le : r1 / t ≤ P_hi := by
          rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
          have h1 : ((r1 / t : ℕ) : ℝ) * (t : ℝ) = (r1 : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd1
          rw [h1]; exact hr1.2.le
        have hq_le : r2 / t ≤ Q_hi := by
          rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
          have h1 : ((r2 / t : ℕ) : ℝ) * (t : ℝ) = (r2 : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd2
          rw [h1]; exact hr2.2.le
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1_pos hd1) ht1, hp_le⟩,
          mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr2_pos hd2) ht1, hq_le⟩⟩
      calc
        (S_t.card : ℝ)
          = ((S_t.image (fun rs => (rs.1 / t, rs.2 / t))).card : ℝ) := by
            rw [card_image_of_injOn hinj_rs]
        _ ≤ ((Icc 1 P_hi ×ˢ Icc 1 Q_hi).card : ℝ) := by exact_mod_cast card_le_card himg_sub
        _ = (P_hi : ℝ) * (Q_hi : ℝ) := by rw [card_product, Nat.card_Icc, Nat.card_Icc]; push_cast; simp
        _ ≤ (2 * R1 / (t : ℝ)) * (2 * R2 / (t : ℝ)) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
        _ = 4 * R1 * R2 / (t : ℝ) ^ 2 := by ring
    calc
      ∑ r1 ∈ S1, ∑ r2 ∈ S2, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2, _
        ≤ ∑ r1 ∈ S1, ∑ r2 ∈ S2, ∑ _k1 ∈ Icc 1 K1, (if r1.gcd r2 = t then (1 : ℝ) else 0) :=
          sum_le_sum fun r1 hr1 => sum_le_sum fun r2 hr2 => sum_le_sum fun k1 _ => hk2_le r1 r2 k1 hr1 hr2
      _ = (K1 : ℝ) * (S_t.card : ℝ) := by
          simp_rw [sum_const, Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right]
          rw [← sum_product', card_filter, Nat.cast_sum, ← mul_sum]
          push_cast; rfl
      _ ≤ (m_pow * R1 ^ 2 / u) * (4 * R1 * R2 / (t : ℝ) ^ 2) :=
          mul_le_mul hK1 hS_t_card (Nat.cast_nonneg _) (by positivity)
      _ = 4 * m_pow * R1 ^ 3 * R2 / (u * (t : ℝ) ^ 2) := by ring
  have hw_nn : 0 ≤ 128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) := by positivity
  calc
    ∑ t ∈ Ioc T1 T2, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
        ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
          0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
          |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
        (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2))
      = ∑ t ∈ Ioc T1 T2, (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
          ((((S1 ×ˢ S2).filter (fun rs => rs.1.gcd rs.2 = t ∧
            0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) *
          (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) := by
        refine sum_congr rfl fun t _ => ?_; rw [sum_mul]; refine sum_congr rfl fun k1 _ => (sum_mul _ _ _).symm
    _ ≤ ∑ t ∈ Ioc T1 T2, (4 * m_pow * R1 ^ 3 * R2 / (u * (t : ℝ) ^ 2)) *
          (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) :=
        sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (ht_term t ht) hw_nn
    _ = (512 * u * (R1 / R2) / m_pow) * ∑ t ∈ Ioc T1 T2, (1 : ℝ) / (t : ℝ) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
        have hm0 : m_pow ≠ 0 := by linarith
        have hu0 : u ≠ 0 := by linarith
        have hR10 : R1 ≠ 0 := by linarith
        have hR20 : R2 ≠ 0 := by linarith
        field_simp; ring
    _ ≤ (512 * u * 1 / m_pow) * (1 / (T1 : ℝ)) := by
        refine mul_le_mul ?_ (sf3_inv_sq_sum_le T1 T2 hT1 hT12) (sum_nonneg fun _ _ => by positivity) (by positivity)
        have : R1 / R2 ≤ 1 := (div_le_one (by linarith)).mpr hR12
        gcongr
    _ = 512 * u / (m_pow * (T1 : ℝ)) := by ring

private lemma sf3_sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    calc
      ∑ x ∈ t a ∪ s.biUnion t, f x
        = ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t \ t a, f x := by
          rw [← sum_union disjoint_sdiff_self_right, union_sdiff_self_eq_union]
      _ ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x :=
          (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x _ _ => hf x)))
      _ ≤ ∑ x ∈ t a, f x + ∑ b ∈ s, ∑ x ∈ t b, f x := add_le_add le_rfl ih

lemma sf3_geom_half_sum_le (n : ℕ) :
    ∑ m ∈ range n, (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : ∀ m : ℕ, (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) = (1 / 2 : ℝ) * (1 / ((2 ^ m : ℕ) : ℝ)) := by
      intro m; rw [pow_succ]; push_cast; ring
    have hshift : ∑ m ∈ range (k + 1), (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) =
        1 + (1 / 2 : ℝ) * ∑ m ∈ range k, (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
      rw [sum_range_succ']
      simp only [pow_zero, Nat.cast_one, div_one, hpow, ← mul_sum]
      ring
    rw [hshift]
    linarith

set_option maxHeartbeats 4000000 in
lemma sf3_near_bound (u θ : ℝ) (A U K T0 T1 : ℕ)
    (hu : 1 ≤ u) (hA : 1 ≤ A) (hAU : A ≤ U) (hθ : 0 < θ)
    (hθ_u : θ ≤ 1 / (16 * u)) (hθ_Z : 4 * (U : ℝ) ^ 2 * θ ≤ 1 / 2)
    (hA_u : 2 * u ≤ ((A : ℝ) / 2) ^ 2)
    (hT0 : 1 ≤ T0) (hT01 : T0 ≤ T1) (hT1_u : u ≤ (T1 : ℝ) ^ 2) :
    ∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
      (if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
          |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
       then ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) ≤
    2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
      (200000 * u * (U : ℝ) ^ 2 * θ + 65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
       1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) := by
  have hT1 : 1 ≤ T1 := hT0.trans hT01
  have hu0 : 0 < u := by linarith
  let J := Nat.log 2 U + 1
  let B_dyad (j : ℕ) : Finset ℕ := (Ioc A U).filter (fun r => 2 ^ j ≤ r ∧ r < 2 ^ (j + 1))
  have hcov_r : ∀ r ∈ Ioc A U, ∃ j ∈ range J, r ∈ B_dyad j := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1
    refine ⟨Nat.log 2 r, mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Ioc.mp hr).2)), ?_⟩
    exact mem_filter.mpr ⟨hr, Nat.pow_log_le_self 2 hr0.ne', Nat.lt_pow_succ_log_self Nat.one_lt_two r⟩
  let G (j1 j2 : ℕ) : ℝ :=
    ∑ r1 ∈ B_dyad j1, ∑ r2 ∈ B_dyad j2, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
      if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
          |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
      then ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0
  have hG_symm (j1 j2 : ℕ) : G j1 j2 = G j2 j1 := by
    dsimp [G]
    rw [sum_comm]
    refine sum_congr rfl fun r2 _ => sum_congr rfl fun r1 _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k2 _ => sum_congr rfl fun k1 _ => ?_
    rw [abs_sub_comm ((k1 : ℝ) / (r1 : ℝ) ^ 2), mul_comm ‖sf3_cpos u (r1 ^ 2) k1‖]
  have hG_bd (j1 j2 : ℕ) (hj1 : j1 ∈ range J) (hj2 : j2 ∈ range J) (h12 : j1 ≤ j2) :
      G j1 j2 ≤
      200000 * u * (U : ℝ) ^ 2 * θ + 65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
      1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2) := by
    by_cases hne1 : (B_dyad j1).Nonempty
    swap
    · dsimp [G]; rw [Finset.not_nonempty_iff_eq_empty.mp hne1]; simp; positivity
    by_cases hne2 : (B_dyad j2).Nonempty
    swap
    · dsimp [G]; rw [Finset.not_nonempty_iff_eq_empty.mp hne2]; simp; positivity
    let R1 : ℝ := (2 ^ j1 : ℝ)
    let R2 : ℝ := (2 ^ j2 : ℝ)
    have hR1 : 1 ≤ R1 := by
      dsimp [R1]; have : (1 : ℕ) ≤ 2 ^ j1 := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this
    have hR2 : 1 ≤ R2 := by
      dsimp [R2]; have : (1 : ℕ) ≤ 2 ^ j2 := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this
    have hR12 : R1 ≤ R2 := by
      dsimp [R1, R2]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) h12
    have hR1_lo : (A : ℝ) / 2 < R1 := by
      obtain ⟨r0, hr0⟩ := hne1
      obtain ⟨hr0_mem, _, hr0_lt⟩ := mem_filter.mp hr0
      have hr0A : (A : ℝ) < r0 := by exact_mod_cast (mem_Ioc.mp hr0_mem).1
      have hr0_lt' : (r0 : ℝ) < 2 * R1 := by
        rw [show 2 * R1 = ((2 ^ (j1 + 1) : ℕ) : ℝ) by dsimp [R1]; rw [pow_succ']; push_cast; ring]
        exact_mod_cast hr0_lt
      linarith
    have hR1_U : R1 ≤ (U : ℝ) := by
      obtain ⟨r0, hr0⟩ := hne1
      obtain ⟨hr0_mem, hr0_ge, _⟩ := mem_filter.mp hr0
      have h1 : 2 ^ j1 ≤ U := hr0_ge.trans (mem_Ioc.mp hr0_mem).2
      dsimp [R1]; exact_mod_cast h1
    have hR2_U : R2 ≤ (U : ℝ) := by
      obtain ⟨r0, hr0⟩ := hne2
      obtain ⟨hr0_mem, hr0_ge, _⟩ := mem_filter.mp hr0
      have h1 : 2 ^ j2 ≤ U := hr0_ge.trans (mem_Ioc.mp hr0_mem).2
      dsimp [R2]; exact_mod_cast h1
    have hR1_sq_u : 2 * u ≤ R1 ^ 2 := by
      refine hA_u.trans ?_
      have : (A : ℝ) / 2 ≤ R1 := hR1_lo.le
      gcongr
    have hθ_bd : 4 * R2 ^ 2 * θ ≤ 1 / 2 := by
      refine le_trans ?_ hθ_Z
      gcongr
    have hS1 : ∀ r ∈ B_dyad j1, R1 ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R1 := by
      intro r hr
      obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hr
      refine ⟨by dsimp [R1]; exact_mod_cast hlo, ?_⟩
      rw [show 2 * R1 = ((2 ^ (j1 + 1) : ℕ) : ℝ) by dsimp [R1]; rw [pow_succ']; push_cast; ring]
      exact_mod_cast hhi
    have hS2 : ∀ r ∈ B_dyad j2, R2 ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R2 := by
      intro r hr
      obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hr
      refine ⟨by dsimp [R2]; exact_mod_cast hlo, ?_⟩
      rw [show 2 * R2 = ((2 ^ (j2 + 1) : ℕ) : ℝ) by dsimp [R2]; rw [pow_succ']; push_cast; ring]
      exact_mod_cast hhi
    let K0 : ℕ := ⌊R1 ^ 2 / u⌋₊
    have hK0_ge : R1 ^ 2 / (2 * u) ≤ (K0 : ℝ) := by
      have h2 : 2 ≤ R1 ^ 2 / u := by rw [le_div_iff₀ hu0]; exact hR1_sq_u
      have hgt : R1 ^ 2 / u - 1 < (K0 : ℝ) := Nat.sub_one_lt_floor _
      have hhalf : R1 ^ 2 / (2 * u) = (R1 ^ 2 / u) / 2 := by ring
      linarith
    have hK0_le : (K0 : ℝ) ≤ R1 ^ 2 / u := Nat.floor_le (by positivity)
    have hK0_pos : 1 ≤ K0 := by
      rw [Nat.le_floor_iff (by positivity), Nat.cast_one, le_div_iff₀ hu0]; linarith
    let lo (m : ℕ) : ℕ := if m = 0 then 0 else 2 ^ (m - 1) * K0
    let hi (m : ℕ) : ℕ := 2 ^ m * K0
    have hcov_k1 : ∀ k1 ∈ Icc 1 K, ∃ m ∈ range (Nat.log 2 K + 2), k1 ∈ Ioc (lo m) (hi m) := by
      intro k1 hk1
      have hk1_pos := (mem_Icc.mp hk1).1
      have hk1_K := (mem_Icc.mp hk1).2
      by_cases hk0 : k1 ≤ K0
      · exact ⟨0, mem_range.mpr (by omega), mem_Ioc.mpr ⟨by simp [lo]; omega, by simpa [hi] using hk0⟩⟩
      · have hk_gt : K0 < k1 := not_le.mp hk0
        let q1 := (k1 - 1) / K0
        have hq1_pos : 1 ≤ q1 := Nat.div_pos (by omega) hK0_pos
        let L := Nat.log 2 q1
        have hL_le : L ≤ Nat.log 2 K := Nat.log_mono_right ((Nat.div_le_self _ _).trans (by omega))
        refine ⟨L + 1, mem_range.mpr (by omega), mem_Ioc.mpr ⟨?_, ?_⟩⟩
        · have hlo : lo (L + 1) = 2 ^ L * K0 := by simp [lo]
          rw [hlo]
          have h1 : 2 ^ L ≤ q1 := Nat.pow_log_le_self 2 (by omega)
          have h2 : 2 ^ L * K0 ≤ q1 * K0 := Nat.mul_le_mul_right K0 h1
          have h3 : q1 * K0 ≤ k1 - 1 := Nat.div_mul_le_self (k1 - 1) K0
          omega
        · dsimp [hi]
          have h1 : q1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two q1
          have h2 : k1 - 1 < (q1 + 1) * K0 := by
            have := Nat.lt_div_mul_add hK0_pos (a := k1 - 1)
            dsimp [q1]; linarith
          have h3 : q1 + 1 ≤ 2 ^ (L + 1) := h1
          have h4 : (q1 + 1) * K0 ≤ 2 ^ (L + 1) * K0 := Nat.mul_le_mul_right K0 h3
          omega
    have hm_bound (m : ℕ) (hm : m ∈ range (Nat.log 2 K + 2)) :
        (∑ r1 ∈ B_dyad j1, ∑ r2 ∈ B_dyad j2, ∑ k1 ∈ Ioc (lo m) (hi m), ∑ k2 ∈ Icc 1 K,
          if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
          then ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) ≤
        (100000 * u * R1 * R2 * θ + 32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (T0 : ℝ) ^ 3 +
         512 * u / (T1 : ℝ)) / ((2 ^ m : ℕ) : ℝ) + 1024 * (T0 : ℝ) := by
      let m_pow : ℝ := ((2 ^ m : ℕ) : ℝ)
      have hm_pow : 1 ≤ m_pow := by
        dsimp [m_pow]; exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
      let K1 := hi m
      let K2 := ⌊8 * m_pow * R2 ^ 2 / u⌋₊
      have hK1_le : (K1 : ℝ) ≤ m_pow * R1 ^ 2 / u := by
        dsimp [K1, hi, m_pow]
        rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hK0_le (by positivity)
      have hK2_le : (K2 : ℝ) ≤ 8 * m_pow * R2 ^ 2 / u := Nat.floor_le (by positivity)
      have hterm_le : ∀ r1 ∈ B_dyad j1, ∀ r2 ∈ B_dyad j2, ∀ k1 ∈ Ioc (lo m) (hi m), ∀ k2 ∈ Icc 1 K,
          0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
          |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ →
          k1 ∈ Icc 1 K1 ∧ k2 ∈ Icc 1 K2 ∧
          ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ ≤
            128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) := by
        intro r1 hr1 r2 hr2 k1 hk1 k2 hk2 ⟨_, hdist⟩
        have hr1_b := hS1 r1 hr1
        have hr2_b := hS2 r2 hr2
        have hr1_pos : 0 < r1 := by have : (1 : ℝ) ≤ r1 := hR1.trans hr1_b.1; exact_mod_cast this
        have hr2_pos : 0 < r2 := by have : (1 : ℝ) ≤ r2 := hR2.trans hr2_b.1; exact_mod_cast this
        have hk1_pos : 1 ≤ k1 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hk1).1)
        have hk2_pos : 1 ≤ k2 := (mem_Icc.mp hk2).1
        have hk1_mem : k1 ∈ Icc 1 K1 := mem_Icc.mpr ⟨hk1_pos, (mem_Ioc.mp hk1).2⟩
        have hk1_ub : (k1 : ℝ) / (r1 : ℝ) ^ 2 ≤ m_pow / u := by
          have hk1r : (k1 : ℝ) ≤ m_pow * R1 ^ 2 / u :=
            (Nat.cast_le.mpr (mem_Ioc.mp hk1).2).trans hK1_le
          have hr1_sq : R1 ^ 2 ≤ (r1 : ℝ) ^ 2 := by gcongr; exact hr1_b.1
          rw [div_le_div_iff₀ (by positivity) hu0]
          calc
            (k1 : ℝ) * u ≤ (m_pow * R1 ^ 2 / u) * u := mul_le_mul_of_nonneg_right hk1r hu0.le
            _ = m_pow * R1 ^ 2 := div_mul_cancel₀ _ hu0.ne'
            _ ≤ m_pow * (r1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hr1_sq (by positivity)
        have hk2_ub : (k2 : ℝ) / (r2 : ℝ) ^ 2 ≤ 2 * m_pow / u := by
          have h1 := (abs_sub_le_iff.mp hdist).2
          have h2 : θ ≤ m_pow / u := hθ_u.trans (by
            rw [div_le_div_iff₀ (by positivity) hu0]; nlinarith)
          have h3 : 2 * m_pow / u = m_pow / u + m_pow / u := by ring
          linarith
        have hk2_le_K2 : k2 ≤ K2 := by
          rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hu0]
          have hr2_sq : (r2 : ℝ) ^ 2 ≤ 4 * R2 ^ 2 := by
            have := hr2_b.2.le; nlinarith [show (0 : ℝ) ≤ r2 from Nat.cast_nonneg r2]
          have hk2r : (k2 : ℝ) * u ≤ 2 * m_pow * (r2 : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) hu0] at hk2_ub; exact hk2_ub
          calc
            (k2 : ℝ) * u ≤ 2 * m_pow * (r2 : ℝ) ^ 2 := hk2r
            _ ≤ 2 * m_pow * (4 * R2 ^ 2) := mul_le_mul_of_nonneg_left hr2_sq (by positivity)
            _ = 8 * m_pow * R2 ^ 2 := by ring
        refine ⟨hk1_mem, mem_Icc.mpr ⟨hk2_pos, hk2_le_K2⟩, ?_⟩
        by_cases hm0 : m = 0
        · have hm1 : m_pow = 1 := by simp [m_pow, hm0]
          have hc1 : ‖sf3_cpos u (r1 ^ 2) k1‖ ≤ 4 * u / (m_pow * R1 ^ 2) := by
            refine (sf3_cpos_norm_le_u hu0.le (pow_pos hr1_pos 2) hk1_pos).trans ?_
            rw [hm1, one_mul, Nat.cast_pow]
            have hsq : R1 ^ 2 ≤ (r1 : ℝ) ^ 2 := by gcongr; exact hr1_b.1
            have h1 := div_le_div_of_nonneg_left hu0.le (by positivity) hsq
            calc u / (r1 : ℝ) ^ 2 ≤ u / R1 ^ 2 := h1
              _ ≤ 4 * (u / R1 ^ 2) := le_mul_of_one_le_left (by positivity) (by norm_num)
              _ = 4 * u / R1 ^ 2 := by ring
          have hc2 : ‖sf3_cpos u (r2 ^ 2) k2‖ ≤ 32 * u / (m_pow * R2 ^ 2) := by
            refine (sf3_cpos_norm_le_u hu0.le (pow_pos hr2_pos 2) hk2_pos).trans ?_
            rw [hm1, one_mul, Nat.cast_pow]
            have hsq : R2 ^ 2 ≤ (r2 : ℝ) ^ 2 := by gcongr; exact hr2_b.1
            have h1 := div_le_div_of_nonneg_left hu0.le (by positivity) hsq
            calc u / (r2 : ℝ) ^ 2 ≤ u / R2 ^ 2 := h1
              _ ≤ 32 * (u / R2 ^ 2) := le_mul_of_one_le_left (by positivity) (by norm_num)
              _ = 32 * u / R2 ^ 2 := by ring
          calc
            ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖
              ≤ (4 * u / (m_pow * R1 ^ 2)) * (32 * u / (m_pow * R2 ^ 2)) :=
                mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)
            _ = 128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) := by ring
        · have hm_ge : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hk1_gt : ((2 ^ (m - 1) * K0 : ℕ) : ℝ) < (k1 : ℝ) := by
            have := (mem_Ioc.mp hk1).1
            dsimp [lo] at this; rw [if_neg hm0] at this; exact_mod_cast this
          have hm_half : m_pow / 2 = ((2 ^ (m - 1) : ℕ) : ℝ) := by
            dsimp [m_pow]; conv_lhs => rw [← Nat.sub_add_cancel hm_ge, pow_succ]
            push_cast; ring
          have hk1_lb : m_pow * R1 ^ 2 / (4 * u) ≤ (k1 : ℝ) := by
            have : ((2 ^ (m - 1) : ℕ) : ℝ) * (R1 ^ 2 / (2 * u)) ≤ (k1 : ℝ) := by
              have h1 : ((2 ^ (m - 1) : ℕ) : ℝ) * (R1 ^ 2 / (2 * u)) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (K0 : ℝ) :=
                mul_le_mul_of_nonneg_left hK0_ge (by positivity)
              have h2 : ((2 ^ (m - 1) : ℕ) : ℝ) * (K0 : ℝ) = ((2 ^ (m - 1) * K0 : ℕ) : ℝ) := by push_cast; rfl
              linarith
            rw [← hm_half] at this
            linarith [show (m_pow / 2) * (R1 ^ 2 / (2 * u)) = m_pow * R1 ^ 2 / (4 * u) by ring]
          have hk1_freq : m_pow / (16 * u) ≤ (k1 : ℝ) / (r1 : ℝ) ^ 2 := by
            have hr1_sq : (r1 : ℝ) ^ 2 ≤ 4 * R1 ^ 2 := by
              have := hr1_b.2.le; nlinarith [show (0 : ℝ) ≤ r1 from Nat.cast_nonneg r1]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc
              m_pow * (r1 : ℝ) ^ 2 ≤ m_pow * (4 * R1 ^ 2) := mul_le_mul_of_nonneg_left hr1_sq (by positivity)
              _ = 16 * u * (m_pow * R1 ^ 2 / (4 * u)) := by have := hu0.ne'; field_simp; ring
              _ ≤ 16 * u * (k1 : ℝ) := mul_le_mul_of_nonneg_left hk1_lb (by positivity)
              _ = (k1 : ℝ) * (16 * u) := by ring
          have hm2 : 2 ≤ m_pow := by
            dsimp [m_pow]
            exact_mod_cast (show 2 ^ 1 ≤ 2 ^ m from Nat.pow_le_pow_right (by norm_num) hm_ge)
          have hk2_freq : m_pow / (32 * u) ≤ (k2 : ℝ) / (r2 : ℝ) ^ 2 := by
            have h1 := (abs_sub_le_iff.mp hdist).1
            have h2 : (k1 : ℝ) / (r1 : ℝ) ^ 2 - θ ≤ (k2 : ℝ) / (r2 : ℝ) ^ 2 := by linarith
            have h3 : θ ≤ m_pow / (32 * u) := by
              refine hθ_u.trans ?_
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith [show m_pow / (16 * u) = 2 * (m_pow / (32 * u)) by ring]
          have hk2_lb : m_pow * R2 ^ 2 / (32 * u) ≤ (k2 : ℝ) := by
            have hr2_sq : R2 ^ 2 ≤ (r2 : ℝ) ^ 2 := by gcongr; exact hr2_b.1
            rw [div_le_div_iff₀ (by positivity) (by positivity)] at hk2_freq
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          have hc1 : ‖sf3_cpos u (r1 ^ 2) k1‖ ≤ 4 * u / (m_pow * R1 ^ 2) := by
            refine (sf3_cpos_norm_le_inv hu0.le (pow_pos hr1_pos 2) hk1_pos).trans ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc
              1 * (m_pow * R1 ^ 2) = 4 * u * (m_pow * R1 ^ 2 / (4 * u)) := by field_simp
              _ ≤ 4 * u * (k1 : ℝ) := mul_le_mul_of_nonneg_left hk1_lb (by positivity)
          have hc2 : ‖sf3_cpos u (r2 ^ 2) k2‖ ≤ 32 * u / (m_pow * R2 ^ 2) := by
            refine (sf3_cpos_norm_le_inv hu0.le (pow_pos hr2_pos 2) hk2_pos).trans ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc
              1 * (m_pow * R2 ^ 2) = 32 * u * (m_pow * R2 ^ 2 / (32 * u)) := by field_simp
              _ ≤ 32 * u * (k2 : ℝ) := mul_le_mul_of_nonneg_left hk2_lb (by positivity)
          calc
            ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖
              ≤ (4 * u / (m_pow * R1 ^ 2)) * (32 * u / (m_pow * R2 ^ 2)) :=
                mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)
            _ = 128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) := by ring
      -- Bound by weight * indicator over K1, K2 and split t into 3 regimes
      let T2 := max T1 ⌊2 * R1⌋₊
      have hT12 : T1 ≤ T2 := le_max_left _ _
      have hsplit_t (k1 k2 : ℕ) :
          ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs =>
            0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) ≤
          (∑ t ∈ Icc 1 T0, ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs => rs.1.gcd rs.2 = t ∧
            0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) +
          (∑ t ∈ Ioc T0 T1, ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs => rs.1.gcd rs.2 = t ∧
            0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) +
          (∑ t ∈ Ioc T1 T2, ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs => rs.1.gcd rs.2 = t ∧
            0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) := by
        have hgcd_mem : ∀ rs ∈ (B_dyad j1 ×ˢ B_dyad j2).filter (fun rs =>
            0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ),
            rs.1.gcd rs.2 ∈ Icc 1 T2 := by
          intro ⟨r1, r2⟩ hrs
          have hr1_m := (mem_product.mp (mem_filter.mp hrs).1).1
          have hr1_b := hS1 r1 hr1_m
          have hr1_pos : 0 < r1 := by have : (1 : ℝ) ≤ r1 := hR1.trans hr1_b.1; exact_mod_cast this
          have hg1 : 1 ≤ r1.gcd r2 := Nat.gcd_pos_of_pos_left r2 hr1_pos
          have hg2 : r1.gcd r2 ≤ T2 := by
            refine (Nat.le_of_dvd hr1_pos (Nat.gcd_dvd_left r1 r2)).trans ?_
            exact (Nat.le_floor hr1_b.2.le).trans (le_max_right _ _)
          exact mem_Icc.mpr ⟨hg1, hg2⟩
        have hsplit1 : Icc 1 T2 = Icc 1 T0 ∪ Ioc T0 T1 ∪ Ioc T1 T2 := by
          ext t; simp only [mem_union, mem_Icc, mem_Ioc]; omega
        have hd1 : Disjoint (Icc 1 T0) (Ioc T0 T1) := by
          rw [disjoint_left]; intro t h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
        have hd2 : Disjoint (Icc 1 T0 ∪ Ioc T0 T1) (Ioc T1 T2) := by
          rw [disjoint_left]; intro t h1 h2; simp only [mem_union, mem_Icc, mem_Ioc] at h1 h2; omega
        have hpart_nat : ((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs : ℕ × ℕ =>
            0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card ≤
            ∑ t ∈ Icc 1 T2, ((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs => rs.1.gcd rs.2 = t ∧
              0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card := by
          simp_rw [card_filter]
          rw [sum_comm]
          refine sum_le_sum fun rs hrs => ?_
          by_cases hrs_p : 0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ
          · rw [if_pos hrs_p]
            have hmem_t : rs.1.gcd rs.2 ∈ Icc 1 T2 := hgcd_mem rs (mem_filter.mpr ⟨hrs, hrs_p⟩)
            refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hmem_t)
            simp [hrs_p]
          · rw [if_neg hrs_p]
            exact Nat.zero_le _
        rw [hsplit1, sum_union hd2, sum_union hd1] at hpart_nat
        exact_mod_cast hpart_nat
      have hW_step : (∑ r1 ∈ B_dyad j1, ∑ r2 ∈ B_dyad j2, ∑ k1 ∈ Ioc (lo m) (hi m), ∑ k2 ∈ Icc 1 K,
          if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
          then ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) ≤
          ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
            ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs =>
              0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
            (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) := by
        have h1 : ∀ r1 ∈ B_dyad j1, ∀ r2 ∈ B_dyad j2, ∀ k1 ∈ Ioc (lo m) (hi m), ∀ k2 ∈ Icc 1 K,
            (if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
                |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
             then ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) ≤
            if k1 ∈ Icc 1 K1 ∧ k2 ∈ Icc 1 K2 ∧
              0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
            then 128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) else 0 := by
          intro r1 hr1 r2 hr2 k1 hk1 k2 hk2
          split_ifs with hA_c hB_c
          · exact (hterm_le r1 hr1 r2 hr2 k1 hk1 k2 hk2 hA_c).2.2
          · exfalso; apply hB_c
            have := hterm_le r1 hr1 r2 hr2 k1 hk1 k2 hk2 hA_c
            exact ⟨this.1, this.2.1, hA_c⟩
          · positivity
          · rfl
        calc
          _ ≤ ∑ r1 ∈ B_dyad j1, ∑ r2 ∈ B_dyad j2, ∑ k1 ∈ Ioc (lo m) (hi m), ∑ k2 ∈ Icc 1 K,
                (if k1 ∈ Icc 1 K1 ∧ k2 ∈ Icc 1 K2 ∧
                  0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
                  |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
                then 128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) else 0) :=
              sum_le_sum fun r1 hr1 => sum_le_sum fun r2 hr2 =>
                sum_le_sum fun k1 hk1 => sum_le_sum fun k2 hk2 => h1 r1 hr1 r2 hr2 k1 hk1 k2 hk2
          _ ≤ ∑ r1 ∈ B_dyad j1, ∑ r2 ∈ B_dyad j2, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
                (if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
                  |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
                then 128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) else 0) := by
              refine sum_le_sum fun r1 _ => sum_le_sum fun r2 _ => ?_
              have hsub1 : (Ioc (lo m) (hi m)).filter (· ∈ Icc 1 K1) ⊆ Icc 1 K1 := fun _ hx => (mem_filter.mp hx).2
              have hsub2 (k1 : ℕ) : (Icc 1 K).filter (· ∈ Icc 1 K2) ⊆ Icc 1 K2 := fun _ hx => (mem_filter.mp hx).2
              have hk1_sum : ∑ k1 ∈ Ioc (lo m) (hi m), ∑ k2 ∈ Icc 1 K,
                  (if k1 ∈ Icc 1 K1 ∧ k2 ∈ Icc 1 K2 ∧
                    0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
                    |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
                  then 128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) else 0) =
                  ∑ k1 ∈ (Ioc (lo m) (hi m)).filter (· ∈ Icc 1 K1),
                    ∑ k2 ∈ (Icc 1 K).filter (· ∈ Icc 1 K2),
                      (if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
                        |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
                      then 128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2) else 0) := by
                simp_rw [sum_filter]
                refine sum_congr rfl fun k1 _ => ?_
                by_cases hk1_m : k1 ∈ Icc 1 K1
                · rw [if_pos hk1_m]
                  refine sum_congr rfl fun k2 _ => ?_
                  split_ifs <;> simp_all
                · rw [if_neg hk1_m, sum_eq_zero]
                  intro k2 _; rw [if_neg (fun h => hk1_m h.1)]
              rw [hk1_sum]
              refine sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => sum_nonneg fun _ _ => by
                split_ifs <;> positivity) |>.trans ?_
              refine sum_le_sum fun k1 _ => sum_le_sum_of_subset_of_nonneg (hsub2 k1) (fun _ _ _ => by
                split_ifs <;> positivity)
          _ = ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
                ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs =>
                  0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
                  |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
                (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) := by
              conv_lhs => enter [2, r1]; rw [sum_comm]
              rw [sum_comm]
              conv_lhs => enter [2, k1, 2, r1]; rw [sum_comm]
              conv_lhs => enter [2, k1]; rw [sum_comm]
              refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
              conv_rhs => rw [card_filter, Nat.cast_sum, sum_mul, sum_product]
              refine sum_congr rfl fun r1 _ => sum_congr rfl fun r2 _ => by split_ifs <;> ring
      refine hW_step.trans ?_
      have hsplit_all : (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
          ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs : ℕ × ℕ =>
            0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
          (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2))) ≤
          (∑ t ∈ Icc 1 T0, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
            ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs : ℕ × ℕ => rs.1.gcd rs.2 = t ∧
              0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
            (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2))) +
          (∑ t ∈ Ioc T0 T1, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
            ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs : ℕ × ℕ => rs.1.gcd rs.2 = t ∧
              0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
            (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2))) +
          (∑ t ∈ Ioc T1 T2, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
            ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs : ℕ × ℕ => rs.1.gcd rs.2 = t ∧
              0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
            (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2))) := by
        have h1 (k1 k2 : ℕ) :
            ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs : ℕ × ℕ =>
              0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ) *
              (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) ≤
            ((∑ t ∈ Icc 1 T0, ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs : ℕ × ℕ => rs.1.gcd rs.2 = t ∧
                0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
                |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) +
              (∑ t ∈ Ioc T0 T1, ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs : ℕ × ℕ => rs.1.gcd rs.2 = t ∧
                0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
                |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ)) +
              (∑ t ∈ Ioc T1 T2, ((((B_dyad j1 ×ˢ B_dyad j2).filter (fun rs : ℕ × ℕ => rs.1.gcd rs.2 = t ∧
                0 < |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ∧
                |(k1 : ℝ) / (rs.1 : ℝ) ^ 2 - (k2 : ℝ) / (rs.2 : ℝ) ^ 2| ≤ θ)).card : ℕ) : ℝ))) *
              (128 * u ^ 2 / (m_pow ^ 2 * R1 ^ 2 * R2 ^ 2)) :=
          mul_le_mul_of_nonneg_right (hsplit_t k1 k2) (by positivity)
        have hrearr (f1 f2 f3 : ℕ → ℕ → ℕ → ℝ) (w : ℝ) :
            (∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2,
              ((∑ t ∈ Icc 1 T0, f1 t k1 k2) + (∑ t ∈ Ioc T0 T1, f2 t k1 k2) + (∑ t ∈ Ioc T1 T2, f3 t k1 k2)) * w) =
            (∑ t ∈ Icc 1 T0, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2, f1 t k1 k2 * w) +
            (∑ t ∈ Ioc T0 T1, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2, f2 t k1 k2 * w) +
            (∑ t ∈ Ioc T1 T2, ∑ k1 ∈ Icc 1 K1, ∑ k2 ∈ Icc 1 K2, f3 t k1 k2 * w) := by
          simp_rw [add_mul, sum_add_distrib, sum_mul]
          congr 1
          · congr 1
            · rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
            · rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
          · rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
        exact (sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => h1 k1 k2).trans_eq (hrearr _ _ _ _)
      refine hsplit_all.trans ?_
      have hb1 := sf3_near_t_le u R1 R2 m_pow θ K1 K2 T0 (B_dyad j1) (B_dyad j2)
        hu0 hR1 hR2 hm_pow hθ.le hK1_le hK2_le hS1 hS2
      have hb2 := sf3_near_t_mid u R1 R2 m_pow θ K1 K2 T0 T1 (B_dyad j1) (B_dyad j2)
        hu0 hR1 hR2 hm_pow hθ hθ_bd hT0 hT01
        (hT1_u.trans (le_mul_of_one_le_left (sq_nonneg _) hm_pow)) hK1_le hS1 hS2
      have hb3 := sf3_near_t_hi u R1 R2 m_pow θ K1 K2 T1 T2 (B_dyad j1) (B_dyad j2)
        hu0 hR1 hR12 hm_pow hθ hθ_bd hT1 hT12 hK1_le hS1 hS2
      have hdiv_eq : 100000 * u * R1 * R2 * θ / m_pow + 1024 * (T0 : ℝ) +
          32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (m_pow * (T0 : ℝ) ^ 3) +
          512 * u / (m_pow * (T1 : ℝ)) =
          (100000 * u * R1 * R2 * θ + 32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (T0 : ℝ) ^ 3 +
            512 * u / (T1 : ℝ)) / ((2 ^ m : ℕ) : ℝ) + 1024 * (T0 : ℝ) := by
        dsimp [m_pow]; ring
      linarith [hb1, hb2, hb3, hdiv_eq]
    calc
      G j1 j2
        ≤ ∑ m ∈ range (Nat.log 2 K + 2),
            (∑ r1 ∈ B_dyad j1, ∑ r2 ∈ B_dyad j2, ∑ k1 ∈ Ioc (lo m) (hi m), ∑ k2 ∈ Icc 1 K,
              if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
                  |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
              then ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) := by
            dsimp [G]
            conv_rhs => rw [sum_comm]
            conv_rhs => enter [2, r1]; rw [sum_comm]
            refine sum_le_sum fun r1 _ => sum_le_sum fun r2 _ => ?_
            calc
              (∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
                  if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
                      |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
                  then ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0)
                ≤ ∑ k1 ∈ (range (Nat.log 2 K + 2)).biUnion (fun m => Ioc (lo m) (hi m)), ∑ k2 ∈ Icc 1 K,
                    if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
                        |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
                    then ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0 :=
                  sum_le_sum_of_subset_of_nonneg
                    (fun k1 hk1 => let ⟨m, hm1, hm2⟩ := hcov_k1 k1 hk1; mem_biUnion.mpr ⟨m, hm1, hm2⟩)
                    (fun _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
              _ ≤ ∑ m ∈ range (Nat.log 2 K + 2), ∑ k1 ∈ Ioc (lo m) (hi m), ∑ k2 ∈ Icc 1 K,
                    if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
                        |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
                    then ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0 :=
                  sf3_sum_biUnion_le_of_nonneg _ _ _ (fun _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
      _ ≤ ∑ m ∈ range (Nat.log 2 K + 2),
            ((100000 * u * R1 * R2 * θ + 32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (T0 : ℝ) ^ 3 +
              512 * u / (T1 : ℝ)) / ((2 ^ m : ℕ) : ℝ) + 1024 * (T0 : ℝ)) :=
          sum_le_sum fun m hm => hm_bound m hm
      _ ≤ 2 * (100000 * u * R1 * R2 * θ + 32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (T0 : ℝ) ^ 3 +
              512 * u / (T1 : ℝ)) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
          have hgeom : ∑ m ∈ range (Nat.log 2 K + 2),
              (100000 * u * R1 * R2 * θ + 32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (T0 : ℝ) ^ 3 +
                512 * u / (T1 : ℝ)) / ((2 ^ m : ℕ) : ℝ) ≤
              2 * (100000 * u * R1 * R2 * θ + 32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (T0 : ℝ) ^ 3 +
                512 * u / (T1 : ℝ)) := by
            have hdiv_m : ∀ m : ℕ,
                (100000 * u * R1 * R2 * θ + 32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (T0 : ℝ) ^ 3 +
                  512 * u / (T1 : ℝ)) / ((2 ^ m : ℕ) : ℝ) =
                (100000 * u * R1 * R2 * θ + 32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (T0 : ℝ) ^ 3 +
                  512 * u / (T1 : ℝ)) * ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) := fun _ => div_eq_mul_one_div _ _
            simp_rw [hdiv_m, ← mul_sum]
            exact (mul_le_mul_of_nonneg_left (sf3_geom_half_sum_le (Nat.log 2 K + 2)) (by positivity)).trans_eq
              (mul_comm _ 2)
          linarith
      _ ≤ 200000 * u * (U : ℝ) ^ 2 * θ + 65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
          1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2) := by
          have hRR : R1 * R2 ≤ (U : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul hR1_U hR2_U (by positivity) (by positivity)
          have hA1 : 200000 * u * (R1 * R2) * θ ≤ 200000 * u * (U : ℝ) ^ 2 * θ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRR (by positivity)) hθ.le
          have hA2 : 65536 * u * (T1 : ℝ) ^ 2 * (R1 * R2) * θ / (T0 : ℝ) ^ 3 ≤
              65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRR (by positivity)) hθ.le)
              (by positivity)
          have hA3 : 2 * (100000 * u * R1 * R2 * θ + 32768 * u * (T1 : ℝ) ^ 2 * R1 * R2 * θ / (T0 : ℝ) ^ 3 +
              512 * u / (T1 : ℝ)) =
              200000 * u * (R1 * R2) * θ + 65536 * u * (T1 : ℝ) ^ 2 * (R1 * R2) * θ / (T0 : ℝ) ^ 3 +
              1024 * u / (T1 : ℝ) := by ring
          linarith [hA1, hA2, hA3]
  let F_r (r1 r2 : ℕ) : ℝ := ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
    if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
        |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ
    then ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0
  have hF_nn (r1 r2 : ℕ) : 0 ≤ F_r r1 r2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hcov_r2 (r1 : ℕ) : ∑ r2 ∈ Ioc A U, F_r r1 r2 ≤ ∑ j2 ∈ range J, ∑ r2 ∈ B_dyad j2, F_r r1 r2 := by
    calc
      ∑ r2 ∈ Ioc A U, F_r r1 r2
        ≤ ∑ r2 ∈ (range J).biUnion B_dyad, F_r r1 r2 :=
          sum_le_sum_of_subset_of_nonneg
            (fun r hr => let ⟨j, hj1, hj2⟩ := hcov_r r hr; mem_biUnion.mpr ⟨j, hj1, hj2⟩)
            (fun _ _ _ => hF_nn _ _)
      _ ≤ ∑ j2 ∈ range J, ∑ r2 ∈ B_dyad j2, F_r r1 r2 :=
          sf3_sum_biUnion_le_of_nonneg _ _ _ (fun _ => hF_nn _ _)
  have hcover_all : ∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, F_r r1 r2 ≤
      ∑ j1 ∈ range J, ∑ j2 ∈ range J, G j1 j2 := by
    calc
      ∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, F_r r1 r2
        ≤ ∑ r1 ∈ Ioc A U, ∑ j2 ∈ range J, ∑ r2 ∈ B_dyad j2, F_r r1 r2 :=
          sum_le_sum fun r1 _ => hcov_r2 r1
      _ ≤ ∑ r1 ∈ (range J).biUnion B_dyad, ∑ j2 ∈ range J, ∑ r2 ∈ B_dyad j2, F_r r1 r2 :=
          sum_le_sum_of_subset_of_nonneg
            (fun r hr => let ⟨j, hj1, hj2⟩ := hcov_r r hr; mem_biUnion.mpr ⟨j, hj1, hj2⟩)
            (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hF_nn _ _)
      _ ≤ ∑ j1 ∈ range J, ∑ r1 ∈ B_dyad j1, ∑ j2 ∈ range J, ∑ r2 ∈ B_dyad j2, F_r r1 r2 :=
          sf3_sum_biUnion_le_of_nonneg _ _ _ (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hF_nn _ _)
      _ = ∑ j1 ∈ range J, ∑ j2 ∈ range J, G j1 j2 := by
          refine sum_congr rfl fun j1 _ => ?_
          rw [sum_comm]
  refine hcover_all.trans ?_
  have hsymm_sum : ∑ j1 ∈ range J, ∑ j2 ∈ range J, G j1 j2 ≤
      2 * ∑ j2 ∈ range J, ∑ j1 ∈ range (j2 + 1), G j1 j2 := by
    have h1 : ∀ j1 ∈ range J, ∀ j2 ∈ range J, G j1 j2 ≤
        (if j1 ≤ j2 then G j1 j2 else 0) + (if j2 ≤ j1 then G j2 j1 else 0) := by
      intro j1 _ j2 _
      by_cases h12 : j1 ≤ j2
      · rw [if_pos h12]
        have hnn : 0 ≤ (if j2 ≤ j1 then G j2 j1 else 0) := by
          split_ifs
          · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hF_nn _ _
          · norm_num
        linarith
      · have h21 : j2 ≤ j1 := (not_le.mp h12).le
        rw [if_neg h12, if_pos h21, zero_add, hG_symm]
    calc
      ∑ j1 ∈ range J, ∑ j2 ∈ range J, G j1 j2
        ≤ ∑ j1 ∈ range J, ∑ j2 ∈ range J, ((if j1 ≤ j2 then G j1 j2 else 0) + (if j2 ≤ j1 then G j2 j1 else 0)) :=
          sum_le_sum fun j1 hj1 => sum_le_sum fun j2 hj2 => h1 j1 hj1 j2 hj2
      _ = (∑ j1 ∈ range J, ∑ j2 ∈ range J, if j1 ≤ j2 then G j1 j2 else 0) +
          (∑ j1 ∈ range J, ∑ j2 ∈ range J, if j2 ≤ j1 then G j2 j1 else 0) := by
          simp_rw [sum_add_distrib]
      _ = 2 * ∑ j2 ∈ range J, ∑ j1 ∈ range (j2 + 1), G j1 j2 := by
          have ha : (∑ j1 ∈ range J, ∑ j2 ∈ range J, if j1 ≤ j2 then G j1 j2 else 0) =
              ∑ j2 ∈ range J, ∑ j1 ∈ range (j2 + 1), G j1 j2 := by
            rw [sum_comm]
            refine sum_congr rfl fun j2 hj2 => ?_
            have hj2_lt : j2 < J := mem_range.mp hj2
            rw [← sum_filter]
            refine sum_congr ?_ (fun _ _ => rfl)
            ext j1; simp only [mem_filter, mem_range]; omega
          have hb : (∑ j1 ∈ range J, ∑ j2 ∈ range J, if j2 ≤ j1 then G j2 j1 else 0) =
              ∑ j2 ∈ range J, ∑ j1 ∈ range (j2 + 1), G j1 j2 := by
            refine sum_congr rfl fun j2 hj2 => ?_
            have hj2_lt : j2 < J := mem_range.mp hj2
            rw [← sum_filter]
            refine sum_congr ?_ (fun _ _ => rfl)
            ext j1; simp only [mem_filter, mem_range]; omega
          rw [ha, hb]; ring
  refine hsymm_sum.trans ?_
  calc
    2 * ∑ j2 ∈ range J, ∑ j1 ∈ range (j2 + 1), G j1 j2
      ≤ 2 * ∑ j2 ∈ range J, ∑ _j1 ∈ range (j2 + 1),
          (200000 * u * (U : ℝ) ^ 2 * θ + 65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
            1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j2 hj2 => sum_le_sum fun j1 hj1 => ?_) (by norm_num)
        have hj2_lt : j2 < J := mem_range.mp hj2
        have hj1_le : j1 ≤ j2 := Nat.lt_succ_iff.mp (mem_range.mp hj1)
        exact hG_bd j1 j2 (mem_range.mpr (lt_of_le_of_lt hj1_le hj2_lt)) hj2 hj1_le
    _ ≤ 2 * ∑ _j2 ∈ range J, ∑ _j1 ∈ range J,
          (200000 * u * (U : ℝ) ^ 2 * θ + 65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
            1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j2 hj2 => ?_) (by norm_num)
        have hj2_lt : j2 < J := mem_range.mp hj2
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = 2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
          (200000 * u * (U : ℝ) ^ 2 * θ + 65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
            1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) := by
        simp_rw [sum_const, card_range, nsmul_eq_mul]
        dsimp [J]
        push_cast
        ring


end
