import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBoundaryBounds
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIISharpDispersion

/-!
# Module 8T: Master Primitive 3D Type II Bilinear Bound (Heath-Brown Sections 11-13)

Combines the short-box partition, boundary pair counts (`CubicTypeIIBoundaryBounds`),
and Mobius band dispersion (`CubicTypeIIBandClosure`) into `typeII_prim_bilinear_master_le`.
-/

namespace HeathBrown2001

open scoped Classical

noncomputable section


/-! ## Section 3: Master Primitive Type II Bilinear Bound -/

private lemma gcd3_le_vec3InfNorm_of_ne_zero {v : Vec3Z} (hv : v ≠ (0, 0, 0)) :
    gcd3 v ≤ vec3InfNorm v := by
  unfold gcd3 vec3InfNorm
  by_cases h1 : v.1.natAbs ≠ 0
  · exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero h1) (Nat.gcd_dvd_left _ _)) (le_max_left _ _)
  · by_cases h2 : v.2.1.natAbs ≠ 0
    · exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero h2)
        (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h3 : v.2.2.natAbs ≠ 0 := by
        intro h3
        apply hv
        rcases v with ⟨v1, v2, v3⟩
        simp only [Prod.mk.injEq]
        push Not at h1 h2
        exact ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2, Int.natAbs_eq_zero.mp h3⟩
      exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero h3)
        (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
        (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Short-box weight expression `Wbox` for `typeII_prim_bilinear_master_le`. -/
private def t2ShortBoxWeight (G h Q0 D1 D2 : ℕ) (DeltaBox : ℝ) (V : Finset Vec3Z)
    (f : Vec3Z → ℂ) (idx : (ℕ × ℕ) × ℕ) : ℝ :=
  (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2 +
  t2SharpLSFactorNoTau h Q0 D1 D2 * ∑ b ∈ t2ShortBox3 G h idx V, ‖f b‖ ^ 2

private lemma t2ShortBoxWeight_nonneg (G h Q0 D1 D2 : ℕ) (hQ0 : 1 ≤ Q0) (hD2 : 1 ≤ D2)
    (DeltaBox : ℝ) (V : Finset Vec3Z) (f : Vec3Z → ℂ) (idx : (ℕ × ℕ) × ℕ) :
    0 ≤ t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx := by
  unfold t2ShortBoxWeight
  have hlogQ : 0 ≤ Real.log (Q0 : ℝ) + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q0 : ℝ) by exact_mod_cast hQ0)]
  have hLS : 0 ≤ t2SharpLSFactorNoTau h Q0 D1 D2 := t2SharpLSFactorNoTau_nonneg h Q0 D1 D2 hQ0 hD2
  have hL2 : 0 ≤ ∑ b ∈ t2ShortBox3 G h idx V, ‖f b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  positivity

/-- Per-pair short-box band decomposition into Boundary (near-collinear + thin-annulus)
    and Interior (Mobius dispersion + `D2 < gcd3` tail), without `tauMax`. -/
private lemma t2ShortBox3_pair_band_bound (V : Finset Vec3Z)
    {B G Q0 D1 D2 h : ℕ}
    (hB : 1 ≤ B)
    (hV_prim : ∀ b ∈ V, isPrimitive3 b) (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (hQ0 : 1 ≤ Q0) (hD1 : 1 ≤ D1) (hQ0D1 : Q0 ≤ D1) (hD12 : D1 ≤ D2)
    (f : Vec3Z → ℂ)
    {tauMaxV DeltaBox : ℝ}
    (_htauV : 0 ≤ tauMaxV) (htauV_le : ∀ m ∈ Finset.Icc 1 (2 * G ^ 2), (m.divisors.card : ℝ) ≤ tauMaxV)
    (hDelta : 0 ≤ DeltaBox)
    (idx1 idx2 : (ℕ × ℕ) × ℕ)
    (hdisc1 : ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ (t2ShortBox3 G h idx1 V).filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ DeltaBox)
    (hdisc2 : ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ (t2ShortBox3 G h idx2 V).filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ DeltaBox) :
    ‖∑ b1 ∈ t2ShortBox3 G h idx1 V, ∑ b2 ∈ (t2ShortBox3 G h idx2 V).filter (fun b2 =>
        cross3 b1 b2 ≠ (0, 0, 0) ∧
        vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
        D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
      f b1 * starRingEnd ℂ (f b2)‖ ≤
    (∑ b1 ∈ t2ShortBox3 G h idx1 V, ∑ b2 ∈ (t2ShortBox3 G h idx2 V).filter (fun b2 =>
        cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
        vec3InfNorm (cross3 b1 b2) ≤ 8 * G * h),
      ‖f b1‖ * ‖f b2‖) +
    (∑ b1 ∈ t2ShortBox3 G h idx1 V, ∑ b2 ∈ (t2ShortBox3 G h idx2 V).filter (fun b2 =>
        cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
        vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
        B * gcd3 (cross3 b1 b2) ≤ vec3InfNorm (cross3 b1 b2) + 8 * G * h),
      ‖f b1‖ * ‖f b2‖) +
    tauMaxV ^ 2 *
      (∑ b1 ∈ t2ShortBox3 G h idx1 V, ∑ b2 ∈ (t2ShortBox3 G h idx2 V).filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)),
        ‖f b1‖ * ‖f b2‖) +
    (4 / (D1 : ℝ)) * ‖∑ b1 ∈ t2ShortBox3 G h idx1 V, f b1‖ *
      ‖∑ b2 ∈ t2ShortBox3 G h idx2 V, f b2‖ +
    Real.sqrt (t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx1) *
      Real.sqrt (t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx2) := by
  set E : ℕ := 4 * G * h
  set Hnc : ℕ := 8 * G * h
  have hHnc_eq : Hnc = 2 * E := by dsimp only [Hnc, E]; ring
  set C1 := t2ShortBox3 G h idx1 V
  set C2 := t2ShortBox3 G h idx2 V
  by_cases hne1 : C1.Nonempty
  · by_cases hne2 : C2.Nonempty
    · obtain ⟨c1, hc1⟩ := hne1
      obtain ⟨c2, hc2⟩ := hne2
      set M0 : ℕ := vec3InfNorm (cross3 c1 c2)
      set Deff : ℕ := if M0 ≤ E then D2 else min D2 (max D1 ((M0 + E) / B))
      have hD1_Deff : D1 ≤ Deff := by
        dsimp only [Deff]
        split_ifs
        · exact hD12
        · exact le_min hD12 (le_max_left _ _)
      have hDeff_D2 : Deff ≤ D2 := by
        dsimp only [Deff]
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      have hsplit_pair :
          (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
            f b1 * starRingEnd ℂ (f b2)) =
          (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ Deff),
            f b1 * starRingEnd ℂ (f b2)) +
          (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              Deff < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
            f b1 * starRingEnd ℂ (f b2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b2 _ => ?_
        by_cases hcond : cross3 b1 b2 ≠ (0, 0, 0) ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
            D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2
        · by_cases hle : gcd3 (cross3 b1 b2) ≤ Deff
          · have hgt : ¬ Deff < gcd3 (cross3 b1 b2) := not_lt.mpr hle
            simp [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, hle, hgt]
          · have hgt : Deff < gcd3 (cross3 b1 b2) := lt_of_not_ge hle
            simp [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, hle, hgt]
        · have hnot1 : ¬ (cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ Deff) := by
            intro h; exact hcond ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2 hDeff_D2⟩
          have hnot2 : ¬ (cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              Deff < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2) := by
            intro h; exact hcond ⟨h.1, h.2.1, lt_of_le_of_lt hD1_Deff h.2.2.1, h.2.2.2⟩
          simp [hcond, hnot1, hnot2]
      have hBdry :
          ‖∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ Deff),
            f b1 * starRingEnd ℂ (f b2)‖ ≤
          (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
              vec3InfNorm (cross3 b1 b2) ≤ Hnc),
            ‖f b1‖ * ‖f b2‖) +
          (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              B * gcd3 (cross3 b1 b2) ≤ vec3InfNorm (cross3 b1 b2) + Hnc),
            ‖f b1‖ * ‖f b2‖) := by
        calc ‖∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
                cross3 b1 b2 ≠ (0, 0, 0) ∧
                vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
                D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ Deff),
              f b1 * starRingEnd ℂ (f b2)‖
            ≤ ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
                cross3 b1 b2 ≠ (0, 0, 0) ∧
                vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
                D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ Deff),
              ‖f b1‖ * ‖f b2‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b1 _ => ?_)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b2 _ => ?_)
              rw [norm_mul, Complex.norm_conj]
          _ ≤ _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun b1 hb1 => ?_
              set S0 := C2.filter (fun b2 =>
                  cross3 b1 b2 ≠ (0, 0, 0) ∧
                  vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
                  D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ Deff)
              set Snc := C2.filter (fun b2 =>
                  cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
                  vec3InfNorm (cross3 b1 b2) ≤ Hnc)
              set San := C2.filter (fun b2 =>
                  cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
                  vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
                  B * gcd3 (cross3 b1 b2) ≤ vec3InfNorm (cross3 b1 b2) + Hnc)
              have hsub : S0 ⊆ Snc ∪ San := by
                intro b2 hb2
                have hb2' := Finset.mem_filter.mp hb2
                have hdiff := cross3_t2ShortBox3_infNorm_diff_le hV_box hb1 hc1 hb2'.1 hc2
                have hE_cast : (E : ℤ) = 4 * (G : ℤ) * (h : ℤ) := by dsimp only [E]; push_cast; ring
                rw [← hE_cast] at hdiff
                rw [Finset.mem_union]
                by_cases hM : M0 ≤ E
                · left
                  refine Finset.mem_filter.mpr ⟨hb2'.1, hb2'.2.1, hb2'.2.2.2.1,
                    le_trans hb2'.2.2.2.2 hDeff_D2, ?_⟩
                  have : (vec3InfNorm (cross3 b1 b2) : ℤ) ≤ (M0 : ℤ) + (E : ℤ) := by
                    have := (abs_le.mp hdiff).2; linarith
                  omega
                · right
                  refine Finset.mem_filter.mpr ⟨hb2'.1, hb2'.2.1, hb2'.2.2.2.1,
                    le_trans hb2'.2.2.2.2 hDeff_D2, hb2'.2.2.1, ?_⟩
                  have hDeff_eq : Deff = min D2 (max D1 ((M0 + E) / B)) := by
                    dsimp only [Deff]; simp [hM]
                  have hle_max : gcd3 (cross3 b1 b2) ≤ max D1 ((M0 + E) / B) := by
                    have := hb2'.2.2.2.2; rw [hDeff_eq] at this
                    exact le_trans this (min_le_right _ _)
                  have hle_div : gcd3 (cross3 b1 b2) ≤ (M0 + E) / B := by
                    rcases le_max_iff.mp hle_max with h1 | h2
                    · omega
                    · exact h2
                  have hmul : B * gcd3 (cross3 b1 b2) ≤ M0 + E := by
                    have h1 : gcd3 (cross3 b1 b2) * B ≤ ((M0 + E) / B) * B :=
                      Nat.mul_le_mul_right B hle_div
                    have h2 : ((M0 + E) / B) * B ≤ M0 + E := Nat.div_mul_le_self _ _
                    linarith
                  have hlo : (M0 : ℤ) - (E : ℤ) ≤ (vec3InfNorm (cross3 b1 b2) : ℤ) := by
                    have := (abs_le.mp hdiff).1; linarith
                  omega
              have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun b2 _ _ => mul_nonneg (norm_nonneg (f b1)) (norm_nonneg (f b2)))
              have hun := Finset.sum_union_inter (s₁ := Snc) (s₂ := San) (f := fun b2 => ‖f b1‖ * ‖f b2‖)
              have hinter : 0 ≤ ∑ b2 ∈ Snc ∩ San, ‖f b1‖ * ‖f b2‖ :=
                Finset.sum_nonneg fun b2 _ => mul_nonneg (norm_nonneg (f b1)) (norm_nonneg (f b2))
              linarith
      have hInt :
          ‖∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              Deff < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
            f b1 * starRingEnd ℂ (f b2)‖ ≤
          tauMaxV ^ 2 *
            (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
                cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)),
              ‖f b1‖ * ‖f b2‖) +
          (4 / (D1 : ℝ)) * ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ +
          Real.sqrt (t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx1) *
            Real.sqrt (t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx2) := by
        by_cases hDeff_lt : Deff < D2
        · have hM0_gt : E < M0 := by
            by_contra hle; push Not at hle
            have : Deff = D2 := by dsimp only [Deff]; simp [hle]
            omega
          have hnc : ∀ b1 ∈ C1, ∀ b2 ∈ C2, cross3 b1 b2 ≠ (0, 0, 0) := by
            intro b1 hb1 b2 hb2
            have hdiff := cross3_t2ShortBox3_infNorm_diff_le hV_box hb1 hc1 hb2 hc2
            have hE_cast : (E : ℤ) = 4 * (G : ℤ) * (h : ℤ) := by dsimp only [E]; push_cast; ring
            rw [← hE_cast] at hdiff
            have hpos : 0 < vec3InfNorm (cross3 b1 b2) := by
              have := (abs_le.mp hdiff).1; omega
            intro hz
            rw [hz] at hpos
            unfold vec3InfNorm at hpos; simp at hpos
          have hfilter_eq : ∀ b1 ∈ C1,
              C2.filter (fun b2 =>
                cross3 b1 b2 ≠ (0, 0, 0) ∧
                vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
                Deff < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2) =
              C2.filter (fun b2 => Deff < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2) := by
            intro b1 hb1
            ext b2
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hb2, _, _, h1, h2⟩; exact ⟨hb2, h1, h2⟩
            · rintro ⟨hb2, h1, h2⟩
              refine ⟨hb2, hnc b1 hb1 b2 hb2, ?_, h1, h2⟩
              have hdiff := cross3_t2ShortBox3_infNorm_diff_le hV_box hb1 hc1 hb2 hc2
              have hE_cast : (E : ℤ) = 4 * (G : ℤ) * (h : ℤ) := by dsimp only [E]; push_cast; ring
              rw [← hE_cast] at hdiff
              have hle_ME : vec3InfNorm (cross3 b1 b2) ≤ M0 + E := by
                have := (abs_le.mp hdiff).2; omega
              have hDeff_eq : Deff = min D2 (max D1 ((M0 + E) / B)) := by
                dsimp only [Deff]; simp [not_le.mpr hM0_gt]
              have hdiv_lt : (M0 + E) / B < gcd3 (cross3 b1 b2) := by
                have h1' : min D2 (max D1 ((M0 + E) / B)) < gcd3 (cross3 b1 b2) := by
                  rwa [← hDeff_eq]
                have h2' : max D1 ((M0 + E) / B) < gcd3 (cross3 b1 b2) := by
                  by_cases hmin : D2 ≤ max D1 ((M0 + E) / B)
                  · rw [min_eq_left hmin] at h1'; omega
                  · rw [min_eq_right (le_of_not_ge hmin)] at h1'; exact h1'
                exact lt_of_le_of_lt (le_max_right _ _) h2'
              have hME_lt : M0 + E < B * gcd3 (cross3 b1 b2) := by
                have h1' : M0 + E < ((M0 + E) / B + 1) * B := by
                  have := Nat.lt_div_mul_add (a := M0 + E) (b := B) hB
                  linarith [show ((M0 + E) / B + 1) * B = (M0 + E) / B * B + B by ring]
                have h2' : ((M0 + E) / B + 1) * B ≤ gcd3 (cross3 b1 b2) * B :=
                  Nat.mul_le_mul_right B hdiv_lt
                linarith
              omega
          have hsum_eq :
              (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
                  cross3 b1 b2 ≠ (0, 0, 0) ∧
                  vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
                  Deff < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
                f b1 * starRingEnd ℂ (f b2)) =
              ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
                  Deff < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
                f b1 * starRingEnd ℂ (f b2) :=
            Finset.sum_congr rfl fun b1 hb1 => by rw [hfilter_eq b1 hb1]
          rw [hsum_eq, sum_cross3_band_eq_mobius_sub_tail (D1 := Deff) (D2 := D2) C1 C2 hnc f]
          have htri := norm_sub_le
            (∑ q ∈ Finset.Ioc Deff D2, (bandMobiusWeight Deff D2 q : ℂ) *
              ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
                f b1 * starRingEnd ℂ (f b2))
            (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => D2 < gcd3 (cross3 b1 b2)),
              f b1 * starRingEnd ℂ (f b2) *
                ((∑ q ∈ (Finset.Ioc Deff D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
                    bandMobiusWeight Deff D2 q : ℤ) : ℂ))
          have hmob := norm_sum_bandMobius_cross3_sharp_notau_le C1 C2 f
            (fun b hb => hV_prim b (t2ShortBox3_subset G h idx1 V hb))
            (fun b hb => hV_prim b (t2ShortBox3_subset G h idx2 V hb))
            (h := h)
            (t2ShortBoxCorner G h idx1) (t2ShortBoxCorner G h idx2)
            (fun b hb => t2ShortBox3_bound_corner hb)
            (fun b hb => t2ShortBox3_bound_corner hb)
            hQ0 (le_trans hD1 hD1_Deff) (le_trans hQ0D1 hD1_Deff) hDeff_D2
            hDelta hDelta hdisc1 hdisc2
          have hD1_posR : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1
          have hD1_DeffR : (D1 : ℝ) ≤ (Deff : ℝ) := by exact_mod_cast hD1_Deff
          have hQ0_posR : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
          have hD2_ge1 : 1 ≤ D2 := le_trans hD1 hD12
          have hlogQ_nn : 0 ≤ Real.log (Q0 : ℝ) + 1 := by
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q0 : ℝ) by exact_mod_cast hQ0)]
          have hlogQ5_nn : 0 ≤ Real.log (Q0 : ℝ) + 5 := by linarith
          have hlogD2_nn : 0 ≤ Real.log (D2 : ℝ) + 1 := by
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D2 : ℝ) by exact_mod_cast hD2_ge1)]
          have hrelax_main : (4 / (Deff : ℝ)) * ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ ≤
              (4 / (D1 : ℝ)) * ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ := by
            have hdiv : 4 / (Deff : ℝ) ≤ 4 / (D1 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hD1_posR hD1_DeffR
            have hnn : 0 ≤ ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ := by positivity
            have := mul_le_mul_of_nonneg_right hdiv hnn
            linarith
          have hrelax_W : ∀ idx,
              (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (Deff : ℝ)) * DeltaBox ^ 2 +
              t2SharpLSFactorNoTau h Q0 Deff D2 * ∑ b ∈ t2ShortBox3 G h idx V, ‖f b‖ ^ 2 ≤
              t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx := by
            intro idx
            unfold t2ShortBoxWeight
            have h1 : 4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (Deff : ℝ) ≤
                4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hD1_posR hD1_DeffR
            have hLS : t2SharpLSFactorNoTau h Q0 Deff D2 ≤ t2SharpLSFactorNoTau h Q0 D1 D2 := by
              unfold t2SharpLSFactorNoTau
              have h2 : ((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) / ((Q0 : ℝ) * (Deff : ℝ)) ≤
                  ((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) / ((Q0 : ℝ) * (D1 : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (mul_pos hQ0_posR hD1_posR)
                  (mul_le_mul_of_nonneg_left hD1_DeffR hQ0_posR.le)
              have h3 : ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (Deff : ℝ) ≤
                  ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hD1_posR hD1_DeffR
              have h4 : ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (Deff : ℝ) ≤
                  ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hD1_posR hD1_DeffR
              have h5 : (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (Deff : ℝ) ≤
                  (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hD1_posR hD1_DeffR
              linarith
            have hL2 : 0 ≤ ∑ b ∈ t2ShortBox3 G h idx V, ‖f b‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith
          have hmob' :
              ‖∑ q ∈ Finset.Ioc Deff D2, (bandMobiusWeight Deff D2 q : ℂ) *
                  ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
                    f b1 * starRingEnd ℂ (f b2)‖ ≤
              (4 / (D1 : ℝ)) * ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ +
              Real.sqrt (t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx1) *
                Real.sqrt (t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx2) := by
            have hsq := mul_le_mul (Real.sqrt_le_sqrt (hrelax_W idx1))
              (Real.sqrt_le_sqrt (hrelax_W idx2)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            linarith
          have htail :
              ‖∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => D2 < gcd3 (cross3 b1 b2)),
                f b1 * starRingEnd ℂ (f b2) *
                  ((∑ q ∈ (Finset.Ioc Deff D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
                      bandMobiusWeight Deff D2 q : ℤ) : ℂ)‖ ≤
              tauMaxV ^ 2 *
                (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
                    cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)),
                  ‖f b1‖ * ‖f b2‖) := by
            have hfilt_tail : ∀ b1 ∈ C1,
                C2.filter (fun b2 => D2 < gcd3 (cross3 b1 b2)) =
                C2.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)) := by
              intro b1 hb1
              ext b2; simp only [Finset.mem_filter]
              exact ⟨fun ⟨hb2, h⟩ => ⟨hb2, hnc b1 hb1 b2 hb2, h⟩, fun ⟨hb2, _, h⟩ => ⟨hb2, h⟩⟩
            calc ‖∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => D2 < gcd3 (cross3 b1 b2)),
                    f b1 * starRingEnd ℂ (f b2) *
                      ((∑ q ∈ (Finset.Ioc Deff D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
                          bandMobiusWeight Deff D2 q : ℤ) : ℂ)‖
                ≤ ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => D2 < gcd3 (cross3 b1 b2)),
                    ‖f b1 * starRingEnd ℂ (f b2) *
                      ((∑ q ∈ (Finset.Ioc Deff D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
                          bandMobiusWeight Deff D2 q : ℤ) : ℂ)‖ :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
              _ ≤ ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => D2 < gcd3 (cross3 b1 b2)),
                    tauMaxV ^ 2 * (‖f b1‖ * ‖f b2‖) := by
                  refine Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 => ?_
                  have hb2' := Finset.mem_filter.mp hb2
                  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_intCast]
                  have hm1 : 1 ≤ gcd3 (cross3 b1 b2) := gcd3_pos_of_ne_zero (hnc b1 hb1 b2 hb2'.1)
                  have hm2 : gcd3 (cross3 b1 b2) ≤ 2 * G ^ 2 :=
                    le_trans (gcd3_le_vec3InfNorm_of_ne_zero (hnc b1 hb1 b2 hb2'.1))
                      (vec3InfNorm_cross3_le_two_sq
                        (hV_box b1 (t2ShortBox3_subset G h idx1 V hb1))
                        (hV_box b2 (t2ShortBox3_subset G h idx2 V hb2'.1)))
                  have hdiv_le : ((gcd3 (cross3 b1 b2)).divisors.card : ℝ) ≤ tauMaxV :=
                    htauV_le _ (Finset.mem_Icc.mpr ⟨hm1, hm2⟩)
                  have habs_le : |((∑ q ∈ (Finset.Ioc Deff D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
                      bandMobiusWeight Deff D2 q : ℤ) : ℝ)| ≤ tauMaxV ^ 2 := by
                    rw [← Int.cast_abs]
                    have h1 : ((|∑ q ∈ (Finset.Ioc Deff D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
                        bandMobiusWeight Deff D2 q| : ℤ) : ℝ) ≤ ((gcd3 (cross3 b1 b2)).divisors.card : ℝ) ^ 2 := by
                      exact_mod_cast abs_sum_bandMobiusWeight_dvd_le Deff D2 hm1
                    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le 2)
                  calc ‖f b1‖ * ‖f b2‖ * |((∑ q ∈ (Finset.Ioc Deff D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
                          bandMobiusWeight Deff D2 q : ℤ) : ℝ)|
                      ≤ ‖f b1‖ * ‖f b2‖ * tauMaxV ^ 2 :=
                        mul_le_mul_of_nonneg_left habs_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    _ = tauMaxV ^ 2 * (‖f b1‖ * ‖f b2‖) := mul_comm _ _
              _ = tauMaxV ^ 2 *
                    (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
                        cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)),
                      ‖f b1‖ * ‖f b2‖) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b1 hb1 => ?_
                  rw [hfilt_tail b1 hb1, Finset.mul_sum]
          linarith
        · have hzero : (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              Deff < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
            f b1 * starRingEnd ℂ (f b2)) = 0 := by
            refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun b2 hb2 => ?_
            have := (Finset.mem_filter.mp hb2).2
            omega
          rw [hzero, norm_zero]
          have hnn1 : 0 ≤ ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)), ‖f b1‖ * ‖f b2‖ :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
          positivity
      rw [hsplit_pair]
      have htri := norm_add_le
        (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
            D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ Deff),
          f b1 * starRingEnd ℂ (f b2))
        (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
            Deff < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
          f b1 * starRingEnd ℂ (f b2))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne2
      simp only [hne2, Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero,
        norm_zero, mul_zero, add_zero]
      have hnn : 0 ≤ Real.sqrt (t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx1) *
          Real.sqrt (t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx2) := by positivity
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne1
    simp only [hne1, Finset.sum_empty, norm_zero, mul_zero, zero_mul, add_zero]
    have hnn : 0 ≤ Real.sqrt (t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx1) *
        Real.sqrt (t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx2) := by positivity
    linarith

/-- **Master Primitive 3D Type II Bilinear Orthogonality Bound**:
    Combines `typeII_enlarge_to_primBox3`, `typeII_prim_bilinear_band_split_le`,
    `card_primBox3_ortho_pair_eq_two`, the `K^3` short-box partition `t2ShortBox3`,
    the near-collinear and thin-annulus boundary counts, and the short-box Mobius
    large-sieve dispersion bound `norm_sum_bandMobius_cross3_le`. -/
theorem typeII_prim_bilinear_master_le (U V : Finset Vec3Z)
    {B G G0 Q0 D1 D2 h K : ℕ}
    (hB : 1 ≤ B)
    (hU_prim : ∀ a ∈ U, isPrimitive3 a) (hU_box : ∀ a ∈ U, vec3InfNorm a ≤ B)
    (hV_prim : ∀ b ∈ V, isPrimitive3 b) (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (hG0 : 1 ≤ G0) (hG0_le : G0 ≤ G) (hV_norm : ∀ b ∈ V, G0 ≤ vec3InfNorm b)
    (hQ0 : 1 ≤ Q0) (hD1 : 1 ≤ D1) (hQ0D1 : Q0 ≤ D1) (hD12 : D1 ≤ D2)
    (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    (c f : Vec3Z → ℂ)
    {Mf tauMaxV DeltaBox : ℝ}
    (hMf : 0 ≤ Mf) (hf : ∀ b ∈ V, ‖f b‖ ≤ Mf)
    (htauV : 0 ≤ tauMaxV) (htauV_le : ∀ m ∈ Finset.Icc 1 (2 * G ^ 2), (m.divisors.card : ℝ) ≤ tauMaxV)
    (hDelta : 0 ≤ DeltaBox)
    (hdisc : ∀ idx ∈ t2ShortBoxIdx K,
      ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ (t2ShortBox3 G h idx V).filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ DeltaBox) :
    ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ^ 2 ≤
      (∑ a ∈ U, ‖c a‖ ^ 2) *
        ((2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
          2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
          (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) +
          2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
               8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
               4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
          2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
            ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
              Real.log ((D2 : ℝ) / (D1 : ℝ)) +
             (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) +
          2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2) * (∑ b ∈ V, ‖f b‖ ^ 2) +
         (1 + tauMaxV ^ 2) * (8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
         (8 / (D1 : ℝ)) * (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) ^ 2 +
         2 * ((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2) := by
  have hD2 : 1 ≤ D2 := le_trans hD1 hD12
  have hU_sub : U ⊆ primBox3 B := fun a ha => mem_primBox3_iff.mpr ⟨hU_box a ha, hU_prim a ha⟩
  have hEnl := typeII_enlarge_to_primBox3 U V hU_sub c f
  let c' : Vec3Z → ℂ := fun a => if a ∈ U then c a else 0
  have hP_prim : ∀ a ∈ primBox3 B, isPrimitive3 a := fun a ha => (mem_primBox3_iff.mp ha).2
  have hP_box : ∀ a ∈ primBox3 B, vec3InfNorm a ≤ B := fun a ha => (mem_primBox3_iff.mp ha).1
  have hband_split := typeII_prim_bilinear_band_split_le (primBox3 B) V hP_prim hP_box
    hV_prim hV_box hG0 hG0_le hV_norm hD2 hD12 c' f hMf hf
  rw [← hEnl.1, ← hEnl.2] at hband_split
  have hL2c : 0 ≤ ∑ a ∈ U, ‖c a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Step 1: Simplify the band sum using exact multiplicity 2 on `primBox3 B`.
  set Bsum : ℂ := ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
      cross3 b1 b2 ≠ (0, 0, 0) ∧
      vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
      D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
    f b1 * starRingEnd ℂ (f b2) *
      (((primBox3 B).filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)
  set Bsum2 : ℂ := ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
      cross3 b1 b2 ≠ (0, 0, 0) ∧
      vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
      D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
    f b1 * starRingEnd ℂ (f b2)
  have hBsum_eq : Bsum = (2 : ℂ) * Bsum2 := by
    dsimp only [Bsum, Bsum2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 hb2 => ?_
    have hb2' := (Finset.mem_filter.mp hb2).2
    rw [card_primBox3_ortho_pair_eq_two hb2'.1 hb2'.2.1]
    push_cast; ring
  have hBsum_re : Bsum.re ≤ 2 * ‖Bsum2‖ := by
    calc Bsum.re ≤ ‖Bsum‖ := Complex.re_le_norm Bsum
      _ = 2 * ‖Bsum2‖ := by rw [hBsum_eq, norm_mul, Complex.norm_ofNat]
  -- Step 2: Partition `Bsum2` across `t2ShortBoxIdx K x t2ShortBoxIdx K`.
  set Hnc : ℕ := 8 * G * h
  let C : ((ℕ × ℕ) × ℕ) → Finset Vec3Z := fun idx => t2ShortBox3 G h idx V
  let Wbox : ((ℕ × ℕ) × ℕ) → ℝ := fun idx => t2ShortBoxWeight G h Q0 D1 D2 DeltaBox V f idx
  have hWbox_nn : ∀ idx, 0 ≤ Wbox idx := fun idx => t2ShortBoxWeight_nonneg G h Q0 D1 D2 hQ0 hD2 DeltaBox V f idx
  have hBsum2_part : Bsum2 =
      ∑ idx1 ∈ t2ShortBoxIdx K, ∑ idx2 ∈ t2ShortBoxIdx K,
        ∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
            D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
          f b1 * starRingEnd ℂ (f b2) := by
    dsimp only [Bsum2]
    rw [← sum_t2ShortBox3_eq hh hcov hV_box]
    refine Finset.sum_congr rfl fun idx1 _ => ?_
    have hinner : ∀ b1 ∈ C idx1,
        (∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
            D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
          f b1 * starRingEnd ℂ (f b2)) =
        ∑ idx2 ∈ t2ShortBoxIdx K, ∑ b2 ∈ (C idx2).filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
            D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
          f b1 * starRingEnd ℂ (f b2) := by
      intro b1 _
      rw [Finset.sum_filter, ← sum_t2ShortBox3_eq hh hcov hV_box]
      refine Finset.sum_congr rfl fun idx2 _ => (Finset.sum_filter _ _).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hpair_bound : ∀ idx1 ∈ t2ShortBoxIdx K, ∀ idx2 ∈ t2ShortBoxIdx K,
      ‖∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧
          vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
          D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
        f b1 * starRingEnd ℂ (f b2)‖ ≤
      (∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
          vec3InfNorm (cross3 b1 b2) ≤ Hnc),
        ‖f b1‖ * ‖f b2‖) +
      (∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
          vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
          B * gcd3 (cross3 b1 b2) ≤ vec3InfNorm (cross3 b1 b2) + Hnc),
        ‖f b1‖ * ‖f b2‖) +
      tauMaxV ^ 2 *
        (∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)),
          ‖f b1‖ * ‖f b2‖) +
      (4 / (D1 : ℝ)) * ‖∑ b1 ∈ C idx1, f b1‖ * ‖∑ b2 ∈ C idx2, f b2‖ +
      Real.sqrt (Wbox idx1) * Real.sqrt (Wbox idx2) :=
    fun idx1 hidx1 idx2 hidx2 =>
      t2ShortBox3_pair_band_bound V hB hV_prim hV_box hQ0 hD1 hQ0D1 hD12 f
        htauV htauV_le hDelta idx1 idx2 (hdisc idx1 hidx1) (hdisc idx2 hidx2)
  -- Step 4: Sum `hpair_bound` over `(idx1, idx2) in t2ShortBoxIdx K x t2ShortBoxIdx K`.
  have hreassemble : ∀ (P : Vec3Z → Vec3Z → Prop),
      (∑ idx1 ∈ t2ShortBoxIdx K, ∑ idx2 ∈ t2ShortBoxIdx K,
        ∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 => P b1 b2), ‖f b1‖ * ‖f b2‖) =
      ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b1‖ * ‖f b2‖ := by
    intro P
    rw [← sum_t2ShortBox3_eq hh hcov hV_box]
    refine Finset.sum_congr rfl fun idx1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_filter, ← sum_t2ShortBox3_eq hh hcov hV_box]
    refine Finset.sum_congr rfl fun idx2 _ => Finset.sum_filter _ _
  have hBsum2_norm : ‖Bsum2‖ ≤
      (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
          vec3InfNorm (cross3 b1 b2) ≤ Hnc), ‖f b1‖ * ‖f b2‖) +
      (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
          vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
          B * gcd3 (cross3 b1 b2) ≤ vec3InfNorm (cross3 b1 b2) + Hnc), ‖f b1‖ * ‖f b2‖) +
      tauMaxV ^ 2 *
        (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)), ‖f b1‖ * ‖f b2‖) +
      (4 / (D1 : ℝ)) * (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ C idx, f b‖) ^ 2 +
      (∑ idx ∈ t2ShortBoxIdx K, Real.sqrt (Wbox idx)) ^ 2 := by
    have htri1 : ‖Bsum2‖ ≤ ∑ idx1 ∈ t2ShortBoxIdx K, ∑ idx2 ∈ t2ShortBoxIdx K,
        ‖∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
            D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
          f b1 * starRingEnd ℂ (f b2)‖ := by
      rw [hBsum2_part]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    have hsum_le := htri1.trans (Finset.sum_le_sum fun idx1 hidx1 =>
      Finset.sum_le_sum fun idx2 hidx2 => hpair_bound idx1 hidx1 idx2 hidx2)
    simp only [Finset.sum_add_distrib] at hsum_le
    have hre1 : (∑ idx1 ∈ t2ShortBoxIdx K, ∑ idx2 ∈ t2ShortBoxIdx K,
          ∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧
              gcd3 (cross3 b1 b2) ≤ D2 ∧ vec3InfNorm (cross3 b1 b2) ≤ Hnc),
            ‖f b1‖ * ‖f b2‖) =
        ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧
            gcd3 (cross3 b1 b2) ≤ D2 ∧ vec3InfNorm (cross3 b1 b2) ≤ Hnc),
          ‖f b1‖ * ‖f b2‖ := by
      convert hreassemble (fun b1 b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧
        gcd3 (cross3 b1 b2) ≤ D2 ∧ vec3InfNorm (cross3 b1 b2) ≤ Hnc)
    have hre2 : (∑ idx1 ∈ t2ShortBoxIdx K, ∑ idx2 ∈ t2ShortBoxIdx K,
          ∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧
              gcd3 (cross3 b1 b2) ≤ D2 ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
              B * gcd3 (cross3 b1 b2) ≤ vec3InfNorm (cross3 b1 b2) + Hnc),
            ‖f b1‖ * ‖f b2‖) =
        ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧
            gcd3 (cross3 b1 b2) ≤ D2 ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
            B * gcd3 (cross3 b1 b2) ≤ vec3InfNorm (cross3 b1 b2) + Hnc),
          ‖f b1‖ * ‖f b2‖ := by
      convert hreassemble (fun b1 b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧
        gcd3 (cross3 b1 b2) ≤ D2 ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
        B * gcd3 (cross3 b1 b2) ≤ vec3InfNorm (cross3 b1 b2) + Hnc)
    have htail_eq :
        (∑ idx1 ∈ t2ShortBoxIdx K, ∑ idx2 ∈ t2ShortBoxIdx K,
          tauMaxV ^ 2 * (∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)), ‖f b1‖ * ‖f b2‖)) =
        tauMaxV ^ 2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)), ‖f b1‖ * ‖f b2‖) := by
      have h1 : ∀ idx1, (∑ idx2 ∈ t2ShortBoxIdx K, tauMaxV ^ 2 *
            (∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)), ‖f b1‖ * ‖f b2‖)) =
          tauMaxV ^ 2 * (∑ idx2 ∈ t2ShortBoxIdx K,
            ∑ b1 ∈ C idx1, ∑ b2 ∈ (C idx2).filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2)), ‖f b1‖ * ‖f b2‖) :=
        fun _ => (Finset.mul_sum _ _ _).symm
      simp_rw [h1]
      rw [← Finset.mul_sum]
      congr 1
      convert hreassemble (fun b1 b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ D2 < gcd3 (cross3 b1 b2))
    have hmain_eq :
        (∑ idx1 ∈ t2ShortBoxIdx K, ∑ idx2 ∈ t2ShortBoxIdx K,
          (4 / (D1 : ℝ)) * ‖∑ b1 ∈ C idx1, f b1‖ * ‖∑ b2 ∈ C idx2, f b2‖) =
        (4 / (D1 : ℝ)) * (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ C idx, f b‖) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx1 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx2 _ => by ring
    have herr_eq :
        (∑ idx1 ∈ t2ShortBoxIdx K, ∑ idx2 ∈ t2ShortBoxIdx K,
          Real.sqrt (Wbox idx1) * Real.sqrt (Wbox idx2)) =
        (∑ idx ∈ t2ShortBoxIdx K, Real.sqrt (Wbox idx)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx1 _ => ?_
      rw [Finset.mul_sum]
    rw [hre1, hre2, htail_eq, hmain_eq, herr_eq] at hsum_le
    exact hsum_le
  -- Step 5: Cauchy-Schwarz on `(sum_{idx} sqrt(Wbox idx))^2 <= K^3 * sum_{idx} Wbox idx`.
  have hCS_W : (∑ idx ∈ t2ShortBoxIdx K, Real.sqrt (Wbox idx)) ^ 2 ≤
      ((K : ℝ) ^ 3) *
        (((K : ℝ) ^ 3) * ((4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2) +
         t2SharpLSFactorNoTau h Q0 D1 D2 * (∑ b ∈ V, ‖f b‖ ^ 2)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (t2ShortBoxIdx K)
      (fun _ => (1 : ℝ)) (fun idx => Real.sqrt (Wbox idx))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_t2ShortBoxIdx] at hcs
    have hsq : (∑ idx ∈ t2ShortBoxIdx K, (Real.sqrt (Wbox idx)) ^ 2) =
        ∑ idx ∈ t2ShortBoxIdx K, Wbox idx :=
      Finset.sum_congr rfl fun idx _ => Real.sq_sqrt (hWbox_nn idx)
    rw [hsq] at hcs
    have hsum_W : (∑ idx ∈ t2ShortBoxIdx K, Wbox idx) =
        ((K : ℝ) ^ 3) * ((4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2) +
        t2SharpLSFactorNoTau h Q0 D1 D2 * (∑ b ∈ V, ‖f b‖ ^ 2) := by
      dsimp only [Wbox, t2ShortBoxWeight]
      rw [Finset.sum_add_distrib, Finset.sum_const, card_t2ShortBoxIdx, nsmul_eq_mul,
        ← Finset.mul_sum, sum_t2ShortBox3_eq hh hcov hV_box]
      push_cast; rfl
    rw [hsum_W] at hcs
    push_cast at hcs
    exact hcs
  -- Step 6: Combine all bounds into the master inequality.
  have hNC := sum_near_collinear_band_le (Hnc := Hnc) V hV_prim hV_box hG0 hV_norm hD1 hD12 f
  have hAN := sum_thin_annulus_band_le (B := B) (Hnc := Hnc) V hV_prim hV_box hG0 hV_norm hD1 hD12 f
  have hLG := sum_large_gcd_offdiag_le V hV_prim hV_box hG0 hG0_le hV_norm hD2 f hMf hf
  have hLG_mul := mul_le_mul_of_nonneg_left hLG (sq_nonneg tauMaxV)
  have hinner :
      (2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
        2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
        1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) +
      8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)) + Bsum.re ≤
      (2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
        2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
        (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) +
        2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
             8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
             4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
        2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
          ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
            Real.log ((D2 : ℝ) / (D1 : ℝ)) +
           (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) +
        2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2) * (∑ b ∈ V, ‖f b‖ ^ 2) +
      (1 + tauMaxV ^ 2) * (8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
      (8 / (D1 : ℝ)) * (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) ^ 2 +
      2 * ((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2 := by
    have hBsum2_le : ‖Bsum2‖ ≤
        (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
         8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
         4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) * (∑ b ∈ V, ‖f b‖ ^ 2) +
        (2 * (G : ℝ) / (G0 : ℝ) + 1) *
          ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
           (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) * (∑ b ∈ V, ‖f b‖ ^ 2) +
        tauMaxV ^ 2 * ((512 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) +
          4374 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
        (4 / (D1 : ℝ)) * (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) ^ 2 +
        ((K : ℝ) ^ 3) *
          (((K : ℝ) ^ 3) * ((4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2) +
           t2SharpLSFactorNoTau h Q0 D1 D2 * (∑ b ∈ V, ‖f b‖ ^ 2)) := by
      dsimp only [Hnc, C] at hBsum2_norm hNC hAN
      linarith only [hBsum2_norm, hNC, hAN, hLG_mul, hCS_W]
    have hK6 : ((K : ℝ) ^ 3) *
          (((K : ℝ) ^ 3) * ((4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2) +
           t2SharpLSFactorNoTau h Q0 D1 D2 * (∑ b ∈ V, ‖f b‖ ^ 2)) =
        ((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2 +
        ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2 * (∑ b ∈ V, ‖f b‖ ^ 2) := by ring
    rw [hK6] at hBsum2_le
    have hring :
        ((2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
          2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
          1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) +
        8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
        2 * ((32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
         8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
         4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) * (∑ b ∈ V, ‖f b‖ ^ 2) +
        (2 * (G : ℝ) / (G0 : ℝ) + 1) *
          ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
           (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) * (∑ b ∈ V, ‖f b‖ ^ 2) +
        tauMaxV ^ 2 * ((512 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) * (∑ b ∈ V, ‖f b‖ ^ 2) +
          4374 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
        (4 / (D1 : ℝ)) * (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) ^ 2 +
        (((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2 +
         ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2 * (∑ b ∈ V, ‖f b‖ ^ 2))) =
        (2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
          2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
          (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) +
          2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
               8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
               4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
          2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
            ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
              Real.log ((D2 : ℝ) / (D1 : ℝ)) +
             (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) +
          2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2) * (∑ b ∈ V, ‖f b‖ ^ 2) +
        (1 + tauMaxV ^ 2) * (8748 * Mf ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
        (8 / (D1 : ℝ)) * (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) ^ 2 +
        2 * ((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2 := by ring
    linarith only [hBsum_re, hBsum2_le, hring]
  exact hband_split.trans (mul_le_mul_of_nonneg_left hinner hL2c)

end

end HeathBrown2001
