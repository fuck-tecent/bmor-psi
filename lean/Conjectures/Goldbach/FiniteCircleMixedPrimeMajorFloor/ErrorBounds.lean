import Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloor.MajorArcDecomposition

/-!
Abel summation and pointwise major-arc error bounds for
`Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloor`.
-/

open scoped BigOperators ComplexConjugate
open Finset MeasureTheory intervalIntegral

namespace Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux

abbrev ThetaBoundProp : Prop :=
  ∀ (d r m : ℕ), 1 ≤ d → d ≤ 105 → Nat.Coprime r d → H / 2 ≤ m → m ≤ C →
    |thetaAP m d r - (m : ℝ) / (d.totient : ℝ)| ≤ (3 * 10 ^ 11 : ℝ)

private lemma abel_sum_Ioc (δ : ℕ → ℝ) (f : ℕ → ℂ) (A n : ℕ) :
    ∑ k ∈ Finset.Ioc A (A + n), (((δ k - δ (k - 1) : ℝ) : ℂ) * f k) =
      ((δ (A + n) : ℝ) : ℂ) * f (A + n + 1) - ((δ A : ℝ) : ℂ) * f (A + 1) +
        ∑ k ∈ Finset.Ioc A (A + n), ((δ k : ℝ) : ℂ) * (f k - f (k + 1)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hle : A ≤ A + n := Nat.le_add_right A n
    have h1 : A + (n + 1) = (A + n) + 1 := by omega
    rw [h1, Finset.sum_Ioc_succ_top hle, Finset.sum_Ioc_succ_top hle, ih]
    have hsub : (A + n) + 1 - 1 = A + n := by omega
    rw [hsub]
    push_cast
    ring

private lemma thetaAP_step {k d r : ℕ} (hk : 1 ≤ k) :
    thetaAP k d r - thetaAP (k - 1) d r =
      if k.Prime ∧ Nat.ModEq d k r then Real.log (k : ℝ) else 0 := by
  unfold thetaAP
  have hk_eq : k = (k - 1) + 1 := by omega
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hk_not : k ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert]
    · ring
    · intro hmem
      exact hk_not (Finset.mem_filter.mp hmem).1
  · ring

private lemma errW_Ioc_bound (hθ : ThetaBoundProp)
    {A B d a : ℕ} (hA : H / 2 ≤ A) (hAB : A ≤ B) (hBC : B ≤ C) (hBA : B - A ≤ H)
    (hd1 : 1 ≤ d) (hd105 : d ≤ 105) (ha : Nat.Coprime a d) (β : ℝ) :
    ‖errW (Finset.Ioc A B) d a β‖ ≤
      (d.totient : ℝ) * (3 * 10 ^ 11 : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) := by
  have hd_pos : 0 < d := by omega
  have hphi_pos : 0 < d.totient := Nat.totient_pos.mpr hd_pos
  have hphi_ne : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have hS_decomp :
      S (Finset.Ioc A B) ((a : ℝ) / (d : ℝ) + β) =
        ∑ r ∈ unitsBelow d, e ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
          ∑ k ∈ Finset.Ioc A B,
            ((if k.Prime ∧ Nat.ModEq d k r then Real.log (k : ℝ) else 0 : ℝ) : ℂ) *
              e ((k : ℝ) * β) := by
    have hmaps : ∀ p ∈ (Finset.Ioc A B).filter Nat.Prime, p % d ∈ unitsBelow d := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_Ioc := Finset.mem_Ioc.mp hp'.1
      have hp_gt_d : d < p := by
        dsimp only [H] at hA
        omega
      have hndvd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd_pos hp_gt_d
      have hcop : Nat.Coprime p d := (hp'.2.coprime_iff_not_dvd).mpr hndvd
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hd_pos), ?_⟩
      change Nat.gcd (p % d) d = 1
      rw [← Nat.gcd_rec]
      exact hcop.symm
    unfold S
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    rw [Finset.mul_sum]
    have hfilt_eq :
        ((Finset.Ioc A B).filter Nat.Prime).filter (fun p => p % d = r) =
          (Finset.Ioc A B).filter (fun p => p.Prime ∧ Nat.ModEq d p r) := by
      ext p
      simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hr_lt]
      tauto
    rw [hfilt_eq]
    have hite_sum :
        ∑ k ∈ Finset.Ioc A B,
          e ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
            (((if k.Prime ∧ Nat.ModEq d k r then Real.log (k : ℝ) else 0 : ℝ) : ℂ) *
              e ((k : ℝ) * β)) =
        ∑ p ∈ (Finset.Ioc A B).filter (fun p => p.Prime ∧ Nat.ModEq d p r),
          e ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
            (((Real.log (p : ℝ) : ℝ) : ℂ) * e ((p : ℝ) * β)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [hite_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_mod : Nat.ModEq d p r := (Finset.mem_filter.mp hp).2.2
    have hphase : e ((p : ℝ) * ((a : ℝ) / (d : ℝ) + β)) =
        e ((a : ℝ) * (r : ℝ) / (d : ℝ)) * e ((p : ℝ) * β) := by
      have hmod_nat : p % d = r := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] at hp_mod
        exact hp_mod
      set q : ℕ := p / d
      have hdiv : p = d * q + r := by
        have h := (Nat.div_add_mod p d).symm
        rwa [hmod_nat] at h
      have hcast : (p : ℝ) * ((a : ℝ) / (d : ℝ) + β) =
          ((a : ℝ) * (r : ℝ) / (d : ℝ) + (p : ℝ) * β) + (((a * q : ℕ) : ℤ) : ℝ) := by
        have hpR : (p : ℝ) = (d : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
        rw [hpR]
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        push_cast
        field_simp [hdR]
        ring
      rw [hcast, e_add_int, e_add]
    rw [hphase]
    ring
  have hmodel_decomp :
      modelW (Finset.Ioc A B) d β =
        ∑ r ∈ unitsBelow d, e ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
          ∑ k ∈ Finset.Ioc A B, ((1 / (d.totient : ℝ) : ℝ) : ℂ) * e ((k : ℝ) * β) := by
    unfold modelW V
    rw [← ram_coprime_eq_ram_one hd_pos ha]
    unfold ram
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have herr_eq :
      errW (Finset.Ioc A B) d a β =
        ∑ r ∈ unitsBelow d, e ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
          ∑ k ∈ Finset.Ioc A B,
            ((((if k.Prime ∧ Nat.ModEq d k r then Real.log (k : ℝ) else 0) -
              1 / (d.totient : ℝ) : ℝ) : ℂ) * e ((k : ℝ) * β)) := by
    unfold errW
    rw [hS_decomp, hmodel_decomp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hinner_bound : ∀ r ∈ unitsBelow d,
      ‖∑ k ∈ Finset.Ioc A B,
        ((((if k.Prime ∧ Nat.ModEq d k r then Real.log (k : ℝ) else 0) -
          1 / (d.totient : ℝ) : ℝ) : ℂ) * e ((k : ℝ) * β))‖ ≤
        (3 * 10 ^ 11 : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) := by
    intro r hr
    have hr_cop : Nat.Coprime r d := (Finset.mem_filter.mp hr).2
    let δ : ℕ → ℝ := fun m => thetaAP m d r - (m : ℝ) / (d.totient : ℝ)
    have hδ_bound : ∀ m : ℕ, A ≤ m → m ≤ B → |δ m| ≤ (3 * 10 ^ 11 : ℝ) := by
      intro m hmA hmB
      exact hθ d r m hd1 hd105 hr_cop (hA.trans hmA) (hmB.trans hBC)
    have hstep : ∀ k ∈ Finset.Ioc A B,
        (if k.Prime ∧ Nat.ModEq d k r then Real.log (k : ℝ) else 0) - 1 / (d.totient : ℝ) =
          δ k - δ (k - 1) := by
      intro k hk
      have hk1 : 1 ≤ k := by
        have hkA := (Finset.mem_Ioc.mp hk).1
        dsimp only [H] at hA
        omega
      dsimp only [δ]
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hk1
      have hth := thetaAP_step (d := d) (r := r) hk1
      rw [hk_cast]
      have hsub : (k : ℝ) / (d.totient : ℝ) - ((k : ℝ) - 1) / (d.totient : ℝ) =
          1 / (d.totient : ℝ) := by ring
      linarith
    have hrewrite :
        ∑ k ∈ Finset.Ioc A B,
          ((((if k.Prime ∧ Nat.ModEq d k r then Real.log (k : ℝ) else 0) -
            1 / (d.totient : ℝ) : ℝ) : ℂ) * e ((k : ℝ) * β)) =
        ∑ k ∈ Finset.Ioc A (A + (B - A)),
          (((δ k - δ (k - 1) : ℝ) : ℂ) * e ((k : ℝ) * β)) := by
      have hB_eq : A + (B - A) = B := by omega
      rw [hB_eq]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hstep k hk]
    rw [hrewrite, abel_sum_Ioc δ (fun k => e ((k : ℝ) * β)) A (B - A)]
    have hB_eq : A + (B - A) = B := by omega
    rw [hB_eq]
    have hnorm1 : ‖((δ B : ℝ) : ℂ) * e (((B + 1 : ℕ) : ℝ) * β)‖ ≤ (3 * 10 ^ 11 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
      exact hδ_bound B hAB le_rfl
    have hnorm2 : ‖((δ A : ℝ) : ℂ) * e (((A + 1 : ℕ) : ℝ) * β)‖ ≤ (3 * 10 ^ 11 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
      exact hδ_bound A le_rfl hAB
    have hnorm3 :
        ‖∑ k ∈ Finset.Ioc A B, ((δ k : ℝ) : ℂ) * (e ((k : ℝ) * β) - e (((k + 1 : ℕ) : ℝ) * β))‖ ≤
          ((B - A : ℕ) : ℝ) * ((3 * 10 ^ 11 : ℝ) * (2 * Real.pi * |β|)) := by
      calc
        ‖∑ k ∈ Finset.Ioc A B, ((δ k : ℝ) : ℂ) * (e ((k : ℝ) * β) - e (((k + 1 : ℕ) : ℝ) * β))‖
            ≤ ∑ k ∈ Finset.Ioc A B,
                ‖((δ k : ℝ) : ℂ) * (e ((k : ℝ) * β) - e (((k + 1 : ℕ) : ℝ) * β))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ioc A B, (3 * 10 ^ 11 : ℝ) * (2 * Real.pi * |β|) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk' := Finset.mem_Ioc.mp hk
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have he_diff : ‖e ((k : ℝ) * β) - e (((k + 1 : ℕ) : ℝ) * β)‖ ≤
                  2 * Real.pi * |β| := by
                have hfac : e ((k : ℝ) * β) - e (((k + 1 : ℕ) : ℝ) * β) =
                    -(e ((k : ℝ) * β) * (e β - 1)) := by
                  have hk1 : ((k + 1 : ℕ) : ℝ) * β = (k : ℝ) * β + β := by push_cast; ring
                  rw [hk1, e_add]
                  ring
                rw [hfac, norm_neg, norm_mul, norm_e, one_mul]
                exact norm_e_sub_one_le β
              exact mul_le_mul (hδ_bound k (by omega) hk'.2) he_diff (norm_nonneg _) (by norm_num)
        _ = ((B - A : ℕ) : ℝ) * ((3 * 10 ^ 11 : ℝ) * (2 * Real.pi * |β|)) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    have hBA_R : ((B - A : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hBA
    have hterm3_le : ((B - A : ℕ) : ℝ) * ((3 * 10 ^ 11 : ℝ) * (2 * Real.pi * |β|)) ≤
        (H : ℝ) * ((3 * 10 ^ 11 : ℝ) * (2 * Real.pi * |β|)) :=
      mul_le_mul_of_nonneg_right hBA_R (by positivity)
    have htri :
        ‖((δ B : ℝ) : ℂ) * e (((B + 1 : ℕ) : ℝ) * β) -
          ((δ A : ℝ) : ℂ) * e (((A + 1 : ℕ) : ℝ) * β) +
          ∑ k ∈ Finset.Ioc A B,
            ((δ k : ℝ) : ℂ) * (e ((k : ℝ) * β) - e (((k + 1 : ℕ) : ℝ) * β))‖ ≤
        ‖((δ B : ℝ) : ℂ) * e (((B + 1 : ℕ) : ℝ) * β)‖ +
          ‖((δ A : ℝ) : ℂ) * e (((A + 1 : ℕ) : ℝ) * β)‖ +
          ‖∑ k ∈ Finset.Ioc A B,
            ((δ k : ℝ) : ℂ) * (e ((k : ℝ) * β) - e (((k + 1 : ℕ) : ℝ) * β))‖ := by
      calc
        _ ≤ ‖((δ B : ℝ) : ℂ) * e (((B + 1 : ℕ) : ℝ) * β) -
              ((δ A : ℝ) : ℂ) * e (((A + 1 : ℕ) : ℝ) * β)‖ +
            ‖∑ k ∈ Finset.Ioc A B,
              ((δ k : ℝ) : ℂ) * (e ((k : ℝ) * β) - e (((k + 1 : ℕ) : ℝ) * β))‖ :=
          norm_add_le _ _
        _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
    linarith
  rw [herr_eq]
  calc
    ‖∑ r ∈ unitsBelow d, e ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
        ∑ k ∈ Finset.Ioc A B,
          ((((if k.Prime ∧ Nat.ModEq d k r then Real.log (k : ℝ) else 0) -
            1 / (d.totient : ℝ) : ℝ) : ℂ) * e ((k : ℝ) * β))‖
        ≤ ∑ r ∈ unitsBelow d,
            ‖e ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
              ∑ k ∈ Finset.Ioc A B,
                ((((if k.Prime ∧ Nat.ModEq d k r then Real.log (k : ℝ) else 0) -
                  1 / (d.totient : ℝ) : ℝ) : ℂ) * e ((k : ℝ) * β))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _r ∈ unitsBelow d, (3 * 10 ^ 11 : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, norm_e, one_mul]
          exact hinner_bound r hr
    _ = (d.totient : ℝ) * (3 * 10 ^ 11 : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) := by
          rw [Finset.sum_const, unitsBelow_card, nsmul_eq_mul]
          ring

private lemma errW_I_bound (hθ : ThetaBoundProp) {d a : ℕ}
    (hd1 : 1 ≤ d) (hd105 : d ≤ 105) (ha : Nat.Coprime a d) (β : ℝ) :
    ‖errW I d a β‖ ≤
      (d.totient : ℝ) * (3 * 10 ^ 11 : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) :=
  errW_Ioc_bound hθ le_rfl (by norm_num [H]) I_hi_le (by norm_num [H]) hd1 hd105 ha β

private lemma errW_J_bound (hθ : ThetaBoundProp) {d a : ℕ}
    (hd1 : 1 ≤ d) (hd105 : d ≤ 105) (ha : Nat.Coprime a d) (β : ℝ) :
    ‖errW J d a β‖ ≤
      (d.totient : ℝ) * (3 * 10 ^ 11 : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) := by
  rw [J_eq_Ioc]
  exact errW_Ioc_bound hθ J_lo_ge (by norm_num [H, L, C]) J_hi_le
    (by norm_num [H, L, C]) hd1 hd105 ha β

private lemma modelW_I_norm_le {d : ℕ} (hd : 0 < d) (β : ℝ) :
    ‖modelW I d β‖ ≤ (1 / (d.totient : ℝ)) * ‖V I β‖ := by
  unfold modelW
  rw [norm_mul, norm_div, Complex.norm_natCast]
  have hram : ‖ram d 1‖ ≤ 1 := norm_ram_one_le_one d hd
  have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd)
  gcongr

private lemma modelW_J_norm_le {d : ℕ} (hd : 0 < d) (β : ℝ) :
    ‖modelW J d β‖ ≤ (1 / (d.totient : ℝ)) * ‖V J β‖ := by
  unfold modelW
  rw [norm_mul, norm_div, Complex.norm_natCast]
  have hram : ‖ram d 1‖ ≤ 1 := norm_ram_one_le_one d hd
  have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd)
  gcongr

theorem arcErrorTerm_norm_le (hθ : ThetaBoundProp) (n : ℕ) :
    ‖arcErrorTerm n‖ ≤ (8 / 100 : ℝ) * (H : ℝ) := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hH_val : (H : ℝ) = 10 ^ 18 := by norm_num [H]
  have hH_pos : (0 : ℝ) < (H : ℝ) := H_pos
  have hd_term_le : ∀ d ∈ Finset.Icc 1 105, ∀ a ∈ unitsBelow d,
      ‖∫ β in (-arcRad d)..(arcRad d),
        (modelW I d β * errW J d a β + errW I d a β * modelW J d β +
          errW I d a β * errW J d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))‖ ≤
        (1 / (d.totient : ℝ)) * ((8 / 10500 : ℝ) * (H : ℝ)) := by
    intro d hd a ha
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd105 : d ≤ 105 := (Finset.mem_Icc.mp hd).2
    have hd_pos : 0 < d := by omega
    have ha_cop : Nat.Coprime a d := (Finset.mem_filter.mp ha).2
    have hr_pos : 0 < arcRad d := arcRad_pos hd_pos
    have hr_le : arcRad d ≤ 1 / 2 := arcRad_le_half hd1
    have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd_pos)
    have hphi_le_d : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hdR_le : (d : ℝ) ≤ 105 := by exact_mod_cast hd105
    have hpt_bound : ∀ β ∈ Set.Icc (-arcRad d) (arcRad d),
        ‖(modelW I d β * errW J d a β + errW I d a β * modelW J d β +
          errW I d a β * errW J d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))‖ ≤
          (3 * 10 ^ 11 : ℝ) * (4 * (H : ℝ) + 2 * Real.pi * (H : ℝ)) +
            ((872 * (3 * 10 ^ 11 : ℝ)) ^ 2) := by
      intro β hβ
      have hβ_abs : |β| ≤ arcRad d := abs_le.mpr hβ
      have hβ_half : |β| ≤ 1 / 2 := hβ_abs.trans hr_le
      rw [norm_mul, norm_e, mul_one]
      have hMI : ‖modelW I d β‖ ≤ (1 / (d.totient : ℝ)) * ‖V I β‖ := modelW_I_norm_le hd_pos β
      have hMJ : ‖modelW J d β‖ ≤ (1 / (d.totient : ℝ)) * ‖V J β‖ := modelW_J_norm_le hd_pos β
      have hEI := errW_I_bound hθ hd1 hd105 ha_cop β
      have hEJ := errW_J_bound hθ hd1 hd105 ha_cop β
      have hVI_H : ‖V I β‖ ≤ (H : ℝ) := (norm_V_le_card I β).trans (by exact_mod_cast card_I_le_H)
      have hVJ_H : ‖V J β‖ ≤ (H : ℝ) := (norm_V_le_card J β).trans (by exact_mod_cast card_J_le_H)
      have hVI_b : |β| * ‖V I β‖ ≤ 1 / 2 := mul_norm_V_Ioc_le_half (H / 2) H hβ_half
      have hVJ_b : |β| * ‖V J β‖ ≤ 1 / 2 := by
        rw [J_eq_Ioc]
        exact mul_norm_V_Ioc_le_half (L - H - 1) (C - H / 2 - 1) hβ_half
      have hME1 : ‖modelW I d β * errW J d a β‖ ≤
          (3 * 10 ^ 11 : ℝ) * (2 * (H : ℝ) + Real.pi * (H : ℝ)) := by
        rw [norm_mul]
        calc
          ‖modelW I d β‖ * ‖errW J d a β‖
              ≤ ((1 / (d.totient : ℝ)) * ‖V I β‖) *
                  ((d.totient : ℝ) * (3 * 10 ^ 11 : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ))) :=
                mul_le_mul hMI hEJ (norm_nonneg _) (by positivity)
          _ = (3 * 10 ^ 11 : ℝ) * (2 * ‖V I β‖ + 2 * Real.pi * (|β| * ‖V I β‖) * (H : ℝ)) := by
                field_simp [ne_of_gt hphi_pos]
          _ ≤ (3 * 10 ^ 11 : ℝ) * (2 * (H : ℝ) + 2 * Real.pi * (1 / 2) * (H : ℝ)) := by
                have h1 : 2 * ‖V I β‖ ≤ 2 * (H : ℝ) := by linarith
                have h2 : 2 * Real.pi * (|β| * ‖V I β‖) * (H : ℝ) ≤
                    2 * Real.pi * (1 / 2) * (H : ℝ) := by
                  have hnn : 0 ≤ 2 * Real.pi * (H : ℝ) := by positivity
                  nlinarith
                nlinarith
          _ = (3 * 10 ^ 11 : ℝ) * (2 * (H : ℝ) + Real.pi * (H : ℝ)) := by ring
      have hME2 : ‖errW I d a β * modelW J d β‖ ≤
          (3 * 10 ^ 11 : ℝ) * (2 * (H : ℝ) + Real.pi * (H : ℝ)) := by
        rw [norm_mul, mul_comm]
        calc
          ‖modelW J d β‖ * ‖errW I d a β‖
              ≤ ((1 / (d.totient : ℝ)) * ‖V J β‖) *
                  ((d.totient : ℝ) * (3 * 10 ^ 11 : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ))) :=
                mul_le_mul hMJ hEI (norm_nonneg _) (by positivity)
          _ = (3 * 10 ^ 11 : ℝ) * (2 * ‖V J β‖ + 2 * Real.pi * (|β| * ‖V J β‖) * (H : ℝ)) := by
                field_simp [ne_of_gt hphi_pos]
          _ ≤ (3 * 10 ^ 11 : ℝ) * (2 * (H : ℝ) + 2 * Real.pi * (1 / 2) * (H : ℝ)) := by
                have h1 : 2 * ‖V J β‖ ≤ 2 * (H : ℝ) := by linarith
                have h2 : 2 * Real.pi * (|β| * ‖V J β‖) * (H : ℝ) ≤
                    2 * Real.pi * (1 / 2) * (H : ℝ) := by
                  have hnn : 0 ≤ 2 * Real.pi * (H : ℝ) := by positivity
                  nlinarith
                nlinarith
          _ = (3 * 10 ^ 11 : ℝ) * (2 * (H : ℝ) + Real.pi * (H : ℝ)) := by ring
      have hE_cap : (d.totient : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) ≤ 872 := by
        have hβH : |β| * (H : ℝ) ≤ (105 : ℝ) / (d : ℝ) := by
          calc
            |β| * (H : ℝ) ≤ arcRad d * (H : ℝ) := mul_le_mul_of_nonneg_right hβ_abs hH_pos.le
            _ = (105 : ℝ) / (d : ℝ) := by
              unfold arcRad
              field_simp [ne_of_gt hdR_pos, ne_of_gt hH_pos]
        have h1 : 2 + 2 * Real.pi * (|β| * (H : ℝ)) ≤ 2 + 2 * 3.15 * (105 / (d : ℝ)) := by
          have h2 : 2 * Real.pi * (|β| * (H : ℝ)) ≤ 2 * 3.15 * (105 / (d : ℝ)) := by
            calc
              2 * Real.pi * (|β| * (H : ℝ)) ≤ 2 * Real.pi * (105 / (d : ℝ)) := by gcongr
              _ ≤ 2 * 3.15 * (105 / (d : ℝ)) := by gcongr
          linarith
        calc
          (d.totient : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ))
              = (d.totient : ℝ) * (2 + 2 * Real.pi * (|β| * (H : ℝ))) := by ring
          _ ≤ (d : ℝ) * (2 + 2 * 3.15 * (105 / (d : ℝ))) :=
                mul_le_mul hphi_le_d h1 (by positivity) hdR_pos.le
          _ = 2 * (d : ℝ) + 2 * 3.15 * 105 := by
                field_simp [ne_of_gt hdR_pos]
          _ ≤ 872 := by linarith
      have hEI_cap : ‖errW I d a β‖ ≤ 872 * (3 * 10 ^ 11 : ℝ) := by
        calc
          ‖errW I d a β‖
              ≤ (d.totient : ℝ) * (3 * 10 ^ 11 : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) := hEI
          _ = (d.totient : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) * (3 * 10 ^ 11 : ℝ) := by ring
          _ ≤ 872 * (3 * 10 ^ 11 : ℝ) := by nlinarith
      have hEJ_cap : ‖errW J d a β‖ ≤ 872 * (3 * 10 ^ 11 : ℝ) := by
        calc
          ‖errW J d a β‖
              ≤ (d.totient : ℝ) * (3 * 10 ^ 11 : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) := hEJ
          _ = (d.totient : ℝ) * (2 + 2 * Real.pi * |β| * (H : ℝ)) * (3 * 10 ^ 11 : ℝ) := by ring
          _ ≤ 872 * (3 * 10 ^ 11 : ℝ) := by nlinarith
      have hEE : ‖errW I d a β * errW J d a β‖ ≤ (872 * (3 * 10 ^ 11 : ℝ)) ^ 2 := by
        rw [norm_mul, sq]
        exact mul_le_mul hEI_cap hEJ_cap (norm_nonneg _) (by positivity)
      have htri :
          ‖modelW I d β * errW J d a β + errW I d a β * modelW J d β +
            errW I d a β * errW J d a β‖ ≤
          ‖modelW I d β * errW J d a β‖ + ‖errW I d a β * modelW J d β‖ +
            ‖errW I d a β * errW J d a β‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith
    have hcont_err : Continuous (fun β =>
        (modelW I d β * errW J d a β + errW I d a β * modelW J d β +
          errW I d a β * errW J d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) := by
      have hcont_mI := continuous_modelW I d
      have hcont_mJ := continuous_modelW J d
      have hcont_eI := continuous_errW I d a
      have hcont_eJ := continuous_errW J d a
      have hcont_ph : Continuous (fun β => e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) := by
        unfold e; fun_prop
      exact (((hcont_mI.mul hcont_eJ).add (hcont_eI.mul hcont_mJ)).add (hcont_eI.mul hcont_eJ)).mul
        hcont_ph
    set M : ℝ := (3 * 10 ^ 11 : ℝ) * (4 * (H : ℝ) + 2 * Real.pi * (H : ℝ)) +
      (872 * (3 * 10 ^ 11 : ℝ)) ^ 2
    have hint_le :
        ‖∫ β in (-arcRad d)..(arcRad d),
          (modelW I d β * errW J d a β + errW I d a β * modelW J d β +
            errW I d a β * errW J d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))‖ ≤
          (2 * arcRad d) * M := by
      calc
        _ ≤ ∫ β in (-arcRad d)..(arcRad d),
              ‖(modelW I d β * errW J d a β + errW I d a β * modelW J d β +
                errW I d a β * errW J d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ _β in (-arcRad d)..(arcRad d), M :=
            intervalIntegral.integral_mono_on (by linarith)
              (hcont_err.norm.intervalIntegrable _ _) intervalIntegrable_const hpt_bound
        _ = (2 * arcRad d) * M := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
    have hM_le : M ≤ (3.2 * 10 ^ 30 : ℝ) := by
      dsimp only [M]
      rw [hH_val]
      nlinarith
    have hrad_M : (2 * arcRad d) * M ≤ (1 / (d.totient : ℝ)) * ((8 / 10500 : ℝ) * (H : ℝ)) := by
      have hphi_div : (1 : ℝ) / (d : ℝ) ≤ 1 / (d.totient : ℝ) :=
        one_div_le_one_div_of_le hphi_pos hphi_le_d
      have h2r : 2 * arcRad d = (1 / (d : ℝ)) * ((210 : ℝ) / (H : ℝ)) := by
        unfold arcRad
        ring
      have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
      have hnum : ((210 : ℝ) / (H : ℝ)) * (3.2 * 10 ^ 30 : ℝ) ≤ (8 / 10500 : ℝ) * (H : ℝ) := by
        rw [hH_val]
        norm_num
      calc
        (2 * arcRad d) * M = (1 / (d : ℝ)) * (((210 : ℝ) / (H : ℝ)) * M) := by rw [h2r]; ring
        _ ≤ (1 / (d.totient : ℝ)) * (((210 : ℝ) / (H : ℝ)) * (3.2 * 10 ^ 30 : ℝ)) := by
              gcongr
        _ ≤ (1 / (d.totient : ℝ)) * ((8 / 10500 : ℝ) * (H : ℝ)) := by
              gcongr
    exact hint_le.trans hrad_M
  unfold arcErrorTerm
  calc
    ‖∑ d ∈ Finset.Icc 1 105, ∑ a ∈ unitsBelow d,
        ∫ β in (-arcRad d)..(arcRad d),
          (modelW I d β * errW J d a β + errW I d a β * modelW J d β +
            errW I d a β * errW J d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))‖
        ≤ ∑ d ∈ Finset.Icc 1 105,
            ‖∑ a ∈ unitsBelow d,
              ∫ β in (-arcRad d)..(arcRad d),
                (modelW I d β * errW J d a β + errW I d a β * modelW J d β +
                  errW I d a β * errW J d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 105,
          ∑ a ∈ unitsBelow d,
            ‖∫ β in (-arcRad d)..(arcRad d),
              (modelW I d β * errW J d a β + errW I d a β * modelW J d β +
                errW I d a β * errW J d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))‖ :=
          Finset.sum_le_sum fun d _ => norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 105,
          ∑ _a ∈ unitsBelow d, (1 / (d.totient : ℝ)) * ((8 / 10500 : ℝ) * (H : ℝ)) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun a ha => hd_term_le d hd a ha
    _ = ∑ _d ∈ Finset.Icc 1 105, (8 / 10500 : ℝ) * (H : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
          have hphi_ne : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd_pos).ne'
          rw [Finset.sum_const, unitsBelow_card, nsmul_eq_mul]
          field_simp [hphi_ne]
    _ = (8 / 100 : ℝ) * (H : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          norm_num

end Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux
