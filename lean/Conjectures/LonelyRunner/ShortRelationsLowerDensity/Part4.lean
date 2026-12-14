import Conjectures.LonelyRunner.ShortRelationsLowerDensity.Part3

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.LonelyRunner.ShortRelationsLowerDensityProof

/-! ### Section 7: Three-Row Conditional Probability and 11 Pairwise Non-Parallel Rows in `Td 2` -/

lemma avg_badSetT_div_le_half (z : T1) (d : ℕ) (hd : 2 ≤ d) :
    (∑ k ∈ Finset.range d, badSetT.indicator (fun _ => (1 : ℝ)) (z + (((k : ℝ) / (d : ℝ) : ℝ) : T1))) / (d : ℝ) ≤
      1 / 2 := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let S : Finset ℕ := (Finset.range d).filter fun k => z + (((k : ℝ) / (d : ℝ) : ℝ) : T1) ∈ badSetT
  have hsum : ∑ k ∈ Finset.range d, badSetT.indicator (fun _ => (1 : ℝ)) (z + (((k : ℝ) / (d : ℝ) : ℝ) : T1)) =
      (S.card : ℝ) := by
    simp only [S, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro k _
    by_cases h : z + (((k : ℝ) / (d : ℝ) : ℝ) : T1) ∈ badSetT <;> simp [h]
  rw [hsum, div_le_iff₀ hdpos]
  by_cases hd2 : d = 2
  · subst hd2
    have hnotboth : ¬ (0 ∈ S ∧ 1 ∈ S) := by
      rintro ⟨h0, h1⟩
      have hb0 : rhoC z < 1 / 20 := by
        have := (Finset.mem_filter.mp h0).2
        have hzero : (((0 : ℕ) : ℝ) / (2 : ℝ) : ℝ) = 0 := by norm_num
        have hz0 : ((0 : ℝ) : T1) = 0 := QuotientAddGroup.mk_zero _
        simpa [badSetT, hzero, hz0] using this
      have hb1 : rhoC (z + ((1 / 2 : ℝ) : T1)) < 1 / 20 := by
        have := (Finset.mem_filter.mp h1).2
        simpa [badSetT] using this
      have hhalf : rhoC ((1 / 2 : ℝ) : T1) = 1 / 2 := by
        rw [rhoC_coe, rho_eq_abs_of_mem_Icc (by constructor <;> norm_num)]; norm_num
      have htri : rhoC ((1 / 2 : ℝ) : T1) ≤ rhoC (z + ((1 / 2 : ℝ) : T1)) + rhoC z := by
        calc rhoC ((1 / 2 : ℝ) : T1)
            = rhoC ((z + ((1 / 2 : ℝ) : T1)) - z) := by congr 1; abel
          _ ≤ rhoC (z + ((1 / 2 : ℝ) : T1)) + rhoC z := rhoC_sub_le _ _
      linarith
    have hcard : S.card ≤ 1 := by
      have hsub : S ⊆ {0, 1} := by
        intro k hk
        have hlt : k < 2 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      by_cases h0 : 0 ∈ S
      · have h1 : 1 ∉ S := fun h1 => hnotboth ⟨h0, h1⟩
        have hsub0 : S ⊆ {0} := by
          intro k hk
          rcases Finset.mem_insert.mp (hsub hk) with rfl | hk1
          · exact Finset.mem_singleton_self 0
          · exact absurd (Finset.mem_singleton.mp hk1 ▸ hk) h1
        exact le_trans (Finset.card_le_card hsub0) (by simp)
      · have hsub1 : S ⊆ {1} := by
          intro k hk
          rcases Finset.mem_insert.mp (hsub hk) with rfl | hk1
          · exact absurd hk h0
          · exact hk1
        exact le_trans (Finset.card_le_card hsub1) (by simp)
    have hcardR : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    norm_num; linarith
  · have hd3 : 3 ≤ d := by omega
    induction z using QuotientAddGroup.induction_on with
    | H z0 =>
      have hex_rep : ∀ k : ℕ, ∃ n : ℤ,
          (z0 + (k : ℝ) / (d : ℝ) - (n : ℝ)) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        fun k => exists_rep_Icc _
      choose n hn using hex_rep
      let y : ℕ → ℝ := fun k => z0 + (k : ℝ) / (d : ℝ) - (n k : ℝ)
      let I : ℕ → Set ℝ := fun k => Set.Ioo (y k - 1 / (2 * (d : ℝ))) (y k + 1 / (2 * (d : ℝ)))
      have hy_bd : ∀ k ∈ S, |y k| < 1 / 20 := by
        intro k hk
        have hbad : rhoC (((z0 : ℝ) : T1) + (((k : ℝ) / (d : ℝ) : ℝ) : T1)) < 1 / 20 :=
          (Finset.mem_filter.mp hk).2
        have hcoe : (((z0 : ℝ) : T1) + (((k : ℝ) / (d : ℝ) : ℝ) : T1)) =
            ((z0 + (k : ℝ) / (d : ℝ) : ℝ) : T1) := rfl
        rw [hcoe, rhoC_coe] at hbad
        have hr : rho (z0 + (k : ℝ) / (d : ℝ)) = |y k| := by
          rw [← rho_add_int (z0 + (k : ℝ) / (d : ℝ)) (-(n k))]
          have heq : z0 + (k : ℝ) / (d : ℝ) + ((-(n k) : ℤ) : ℝ) = y k := by simp [y]; ring
          rw [heq]; exact rho_eq_abs_of_mem_Icc (hn k)
        linarith
      have hdisj : Set.PairwiseDisjoint (S : Set ℕ) I := by
        intro k₁ hk₁ k₂ hk₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro x hx₁ hx₂
        have hlt1 : k₁ < d := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
        have hlt2 : k₂ < d := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
        have hdiff_lt : |y k₁ - y k₂| < 1 / (d : ℝ) := by
          have h2d : 1 / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ)) = 1 / (d : ℝ) := by
            field_simp [hdpos.ne']; ring
          rw [abs_lt]
          constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2, h2d]
        have hdiff_eq : y k₁ - y k₂ = (((k₁ : ℤ) - (k₂ : ℤ) - (d : ℤ) * (n k₁ - n k₂) : ℤ) : ℝ) / (d : ℝ) := by
          simp only [y]; push_cast; field_simp [hdpos.ne']; ring
        have hnum_ne : (k₁ : ℤ) - (k₂ : ℤ) - (d : ℤ) * (n k₁ - n k₂) ≠ 0 := by
          intro h0
          have hdvd : (d : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := ⟨n k₁ - n k₂, by linarith⟩
          have habs : ((k₁ : ℤ) - (k₂ : ℤ)).natAbs < d := by omega
          have hdvdN : d ∣ ((k₁ : ℤ) - (k₂ : ℤ)).natAbs := Int.ofNat_dvd_left.mp hdvd
          have hzero : ((k₁ : ℤ) - (k₂ : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN habs
          have : (k₁ : ℤ) - (k₂ : ℤ) = 0 := Int.natAbs_eq_zero.mp hzero
          exact hne (by omega)
        have hnum_ge : (1 : ℝ) ≤ |(((k₁ : ℤ) - (k₂ : ℤ) - (d : ℤ) * (n k₁ - n k₂) : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |(k₁ : ℤ) - (k₂ : ℤ) - (d : ℤ) * (n k₁ - n k₂)| :=
            Int.one_le_abs hnum_ne
          exact_mod_cast this
        rw [hdiff_eq, abs_div, abs_of_pos hdpos, div_lt_div_iff_of_pos_right hdpos] at hdiff_lt
        linarith
      have hsub_big : (⋃ k ∈ S, I k) ⊆ Set.Ioo (-(1 / 20 : ℝ) - 1 / (2 * (d : ℝ))) (1 / 20 + 1 / (2 * (d : ℝ))) := by
        intro x hx
        simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨k, hk, hxk⟩
        rcases abs_lt.mp (hy_bd k hk) with ⟨hlo, hhi⟩
        exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
      have hvol : ∑ k ∈ S, volume (I k) ≤
          volume (Set.Ioo (-(1 / 20 : ℝ) - 1 / (2 * (d : ℝ))) (1 / 20 + 1 / (2 * (d : ℝ)))) := by
        rw [← MeasureTheory.measure_biUnion_finset hdisj (fun k _ => measurableSet_Ioo)]
        exact measure_mono hsub_big
      have hlhs : ∑ k ∈ S, volume (I k) = ENNReal.ofReal ((S.card : ℝ) / (d : ℝ)) := by
        have hterm : ∀ k ∈ S, volume (I k) = ENNReal.ofReal (1 / (d : ℝ)) := fun k _ => by
          simp only [I, Real.volume_Ioo]
          congr 1; field_simp [hdpos.ne']; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring
      have hrhs : volume (Set.Ioo (-(1 / 20 : ℝ) - 1 / (2 * (d : ℝ))) (1 / 20 + 1 / (2 * (d : ℝ)))) =
          ENNReal.ofReal (1 / 10 + 1 / (d : ℝ)) := by
        rw [Real.volume_Ioo]; congr 1; field_simp [hdpos.ne']; ring
      rw [hlhs, hrhs] at hvol
      have hreal : (S.card : ℝ) / (d : ℝ) ≤ 1 / 10 + 1 / (d : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
      have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      have hinv : 1 / (d : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hd3R
      have hle_half : (S.card : ℝ) / (d : ℝ) ≤ 1 / 2 := by linarith
      exact (div_le_iff₀ hdpos).mp hle_half

lemma integral_bad_mul_int_le (a : ℤ) (ha : 2 ≤ a.natAbs) (γ : T1) :
    ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), badSetT.indicator (fun _ => (1 : ℝ)) (a • (x : T1) + γ) ≤
      1 / 20 := by
  have hpos_case : ∀ (n : ℕ), 2 ≤ n → ∀ (δ : T1),
      ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), badSetT.indicator (fun _ => (1 : ℝ)) ((n : ℤ) • (x : T1) + δ) ≤
        1 / 20 := by
    intro n hn δ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hIoo_Ioc : ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
          badSetT.indicator (fun _ => (1 : ℝ)) ((n : ℤ) • (x : T1) + δ) =
        ∫ x in (-(1 / 20 : ℝ))..(1 / 20),
          badSetT.indicator (fun _ => (1 : ℝ)) ((((n : ℝ) * x : ℝ) : T1) + δ) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
      have heq : (n : ℤ) • (x : T1) = (((n : ℝ) * x : ℝ) : T1) := by
        rw [← QuotientAddGroup.mk_zsmul]; congr 1; simp [zsmul_eq_mul]
      rw [heq]
    rw [hIoo_Ioc]
    let f : ℝ → ℝ := fun u => badSetT.indicator (fun _ => (1 : ℝ)) ((u : T1) + δ)
    have hcomp : ∫ x in (-(1 / 20 : ℝ))..(1 / 20), f ((n : ℝ) * x) =
        (n : ℝ)⁻¹ * ∫ u in ((n : ℝ) * -(1 / 20 : ℝ))..((n : ℝ) * (1 / 20 : ℝ)), f u :=
      intervalIntegral.integral_comp_mul_left f hn_pos.ne'
    change ∫ x in (-(1 / 20 : ℝ))..(1 / 20), f ((n : ℝ) * x) ≤ 1 / 20
    rw [hcomp]
    have hf_int : ∀ c d : ℝ, IntervalIntegrable f volume c d := by
      intro c d
      rw [intervalIntegrable_iff]
      have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc c d)) := ⟨by simp [Real.volume_uIoc]⟩
      have hm : Measurable (fun u : ℝ => (u : T1) + δ) := by fun_prop
      have heq : f = ((fun u : ℝ => (u : T1) + δ) ⁻¹' badSetT).indicator (fun _ => (1 : ℝ)) := by
        ext u; simp only [f]; by_cases h : (u : T1) + δ ∈ badSetT <;> simp [h]
      rw [heq]
      exact (integrable_const (1 : ℝ)).indicator (measurableSet_badSetT.preimage hm)
    have hnat_int : ∀ (b : ℝ) (N : ℕ), ∫ u in b..(b + (N : ℝ)), f u = (N : ℝ) * (1 / 10) := by
      intro b N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.cast_succ, show b + ((N : ℝ) + 1) = (b + (N : ℝ)) + 1 by ring]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int b (b + N))
          (hf_int (b + N) (b + N + 1)), ih]
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hper := AddCircle.integral_preimage (1 : ℝ) (b + N)
          (fun z : T1 => badSetT.indicator (fun _ => (1 : ℝ)) (z + δ))
        change (N : ℝ) * (1 / 10) + ∫ a in Set.Ioc (b + N) (b + N + 1),
          badSetT.indicator (fun _ => (1 : ℝ)) ((a : T1) + δ) = _
        rw [hper, integral_add_right_eq_self, integral_badSetT]; ring
    set m : ℕ := n / 10 + 1
    have hle_end : (n : ℝ) * (1 / 20 : ℝ) ≤ (n : ℝ) * -(1 / 20 : ℝ) + (m : ℝ) := by
      have hm_gt : n < 10 * m := by omega
      have hm_gtR : (n : ℝ) < 10 * (m : ℝ) := by exact_mod_cast hm_gt
      linarith
    have hsub_int : ∫ u in ((n : ℝ) * -(1 / 20 : ℝ))..((n : ℝ) * (1 / 20 : ℝ)), f u ≤
        ∫ u in ((n : ℝ) * -(1 / 20 : ℝ))..((n : ℝ) * -(1 / 20 : ℝ) + (m : ℝ)), f u := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hf_int ((n : ℝ) * -(1 / 20 : ℝ)) ((n : ℝ) * (1 / 20 : ℝ)))
        (hf_int ((n : ℝ) * (1 / 20 : ℝ)) ((n : ℝ) * -(1 / 20 : ℝ) + (m : ℝ)))
      have hrem_nn : 0 ≤ ∫ u in ((n : ℝ) * (1 / 20 : ℝ))..((n : ℝ) * -(1 / 20 : ℝ) + (m : ℝ)), f u :=
        intervalIntegral.integral_nonneg hle_end fun u _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      linarith
    rw [hnat_int] at hsub_int
    have h2m : 2 * m ≤ n := by omega
    have h2mR : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m
    calc (n : ℝ)⁻¹ * ∫ u in ((n : ℝ) * -(1 / 20 : ℝ))..((n : ℝ) * (1 / 20 : ℝ)), f u
        ≤ (n : ℝ)⁻¹ * ((m : ℝ) * (1 / 10)) := mul_le_mul_of_nonneg_left hsub_int (inv_nonneg.mpr hn_pos.le)
      _ = (m : ℝ) / (10 * (n : ℝ)) := by ring
      _ ≤ 1 / 20 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  rcases le_or_gt 0 a with ha0 | ha0
  · have ha_eq : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha0).symm
    rw [ha_eq]
    exact hpos_case a.natAbs ha γ
  · have ha_eq : -a = (a.natAbs : ℤ) := by omega
    have hneg : ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
          badSetT.indicator (fun _ => (1 : ℝ)) (a • (x : T1) + γ) =
        ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
          badSetT.indicator (fun _ => (1 : ℝ)) ((-a) • (x : T1) + γ) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)]
      have h := intervalIntegral.integral_comp_neg (a := -(1 / 20 : ℝ)) (b := (1 / 20 : ℝ))
        (fun x : ℝ => badSetT.indicator (fun _ => (1 : ℝ)) (a • (x : T1) + γ))
      simp only [neg_neg] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have heq : a • ((-x : ℝ) : T1) = (-a) • (x : T1) := by
        rw [QuotientAddGroup.mk_neg, smul_neg, neg_smul]
      rw [heq]
    rw [hneg, ha_eq]
    exact hpos_case a.natAbs ha γ

lemma integral_bad_sum_unit_le (γ : T1) :
    ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
      ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
        badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + γ) ≤ 3 / 400 := by
  induction γ using QuotientAddGroup.induction_on with
  | H g0 =>
    obtain ⟨n, hn⟩ := exists_rep_Icc g0
    set γ0 : ℝ := g0 - (n : ℝ)
    have hγ_eq : (g0 : T1) = (γ0 : T1) := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-n, ?_⟩; simp [γ0, zsmul_eq_mul]; ring
    rw [hγ_eq]
    have hex_c : ∃ c : ℝ, ∀ x ∈ Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
        ∀ y ∈ Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
        (((x + y : ℝ) : T1) + (γ0 : T1) ∈ badSetT → |x + y + c| < 1 / 20) := by
      refine ⟨γ0, fun x hx y hy hbad => ?_⟩
      by_cases hbig : 3 / 20 ≤ |γ0|
      · exfalso
        have hr_g : rhoC (γ0 : T1) = |γ0| := by
          rw [rhoC_coe, rho_eq_abs_of_mem_Icc hn]
        have hr_xy : rhoC ((x + y : ℝ) : T1) < 1 / 10 := by
          rw [rhoC_coe, rho_eq_abs_of_mem_Icc (by constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])]
          rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
        have htri : rhoC (γ0 : T1) ≤
            rhoC (((x + y : ℝ) : T1) + (γ0 : T1)) + rhoC ((x + y : ℝ) : T1) := by
          calc rhoC (γ0 : T1)
              = rhoC ((((x + y : ℝ) : T1) + (γ0 : T1)) - ((x + y : ℝ) : T1)) := by congr 1; abel
            _ ≤ rhoC (((x + y : ℝ) : T1) + (γ0 : T1)) + rhoC ((x + y : ℝ) : T1) := rhoC_sub_le _ _
        have hbad' : rhoC (((x + y : ℝ) : T1) + (γ0 : T1)) < 1 / 20 := hbad
        linarith
      · push Not at hbig
        rcases abs_lt.mp hbig with ⟨hlo, hhi⟩
        have hmem : x + y + γ0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
        have hr : rhoC ((x + y + γ0 : ℝ) : T1) < 1 / 20 := hbad
        rwa [rhoC_coe, rho_eq_abs_of_mem_Icc hmem] at hr
    obtain ⟨c, hc⟩ := hex_c
    have hinner : ∀ x ∈ Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
        ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
          badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + (γ0 : T1)) ≤
        max 0 (1 / 10 - |x + c|) := by
      intro x hx
      let Sx : Set ℝ := Set.Ioo (-(1 / 20 : ℝ) - x - c) (1 / 20 - x - c)
      have hle_pt : ∀ y ∈ Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
          badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + (γ0 : T1)) ≤
          Sx.indicator (fun _ => (1 : ℝ)) y := by
        intro y hy
        by_cases hbad : ((x + y : ℝ) : T1) + (γ0 : T1) ∈ badSetT
        · have habs := abs_lt.mp (hc x hx y hy hbad)
          have hmem : y ∈ Sx := ⟨by linarith, by linarith⟩
          rw [Set.indicator_of_mem hbad, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hbad]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (-(1 / 20 : ℝ)) (1 / 20))) :=
        ⟨by simp [Real.volume_Ioo]⟩
      have hm_y : Measurable (fun y : ℝ => ((x + y : ℝ) : T1) + (γ0 : T1)) := by fun_prop
      have hint_l : IntegrableOn (fun y : ℝ =>
          badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + (γ0 : T1)))
          (Set.Ioo (-(1 / 20 : ℝ)) (1 / 20)) volume := by
        have heq : (fun y : ℝ => badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + (γ0 : T1))) =
            ((fun y : ℝ => ((x + y : ℝ) : T1) + (γ0 : T1)) ⁻¹' badSetT).indicator (fun _ => (1 : ℝ)) := by
          ext y
          by_cases h : ((x + y : ℝ) : T1) + (γ0 : T1) ∈ badSetT
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show y ∈ _ from h)]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show y ∉ _ from h)]
        rw [heq]; exact (integrable_const (1 : ℝ)).indicator (measurableSet_badSetT.preimage hm_y)
      have hint_r : IntegrableOn (Sx.indicator (fun _ => (1 : ℝ))) (Set.Ioo (-(1 / 20 : ℝ)) (1 / 20)) volume :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Ioo
      calc ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
            badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + (γ0 : T1))
          ≤ ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), Sx.indicator (fun _ => (1 : ℝ)) y :=
            setIntegral_mono_on hint_l hint_r measurableSet_Ioo hle_pt
        _ = (volume (Sx ∩ Set.Ioo (-(1 / 20 : ℝ)) (1 / 20))).toReal := by
            rw [MeasureTheory.integral_indicator measurableSet_Ioo,
              Measure.restrict_restrict measurableSet_Ioo,
              setIntegral_const, smul_eq_mul, mul_one]; rfl
        _ = max 0 (1 / 10 - |x + c|) := by
            rw [Set.Ioo_inter_Ioo, Real.volume_Ioo, ENNReal.toReal_ofReal']
            have heq : min (1 / 20 - x - c) (1 / 20) - max (-(1 / 20) - x - c) (-(1 / 20)) =
                1 / 10 - |x + c| := by
              rcases le_or_gt 0 (x + c) with h0 | h0
              · rw [abs_of_nonneg h0, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
              · rw [abs_of_neg h0, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
            rw [heq, max_comm]
    have hfin_x : IsFiniteMeasure (volume.restrict (Set.Ioo (-(1 / 20 : ℝ)) (1 / 20))) :=
      ⟨by simp [Real.volume_Ioo]⟩
    have houter_le : ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
          ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
            badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + (γ0 : T1)) ≤
        ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), max 0 (1 / 10 - |x + c|) := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x =>
          integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · exact (continuous_const.max (continuous_const.sub ((continuous_id.add continuous_const).abs))).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hinner x hx
    have hsym_pt : ∀ x ∈ Set.Icc (-(1 / 20 : ℝ)) (1 / 20),
        max 0 (1 / 10 - |x + c|) + max 0 (1 / 10 - |-x + c|) ≤ 2 * (1 / 10 - |x|) := by
      intro x hx
      rcases hx with ⟨hlo, hhi⟩
      rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 c with hc0 | hc0
      · rw [abs_of_nonneg hx0, abs_of_nonneg (by linarith : 0 ≤ x + c)]
        rcases le_or_gt c x with hcx | hcx
        · rw [abs_of_nonpos (by linarith : -x + c ≤ 0)]
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith : 0 ≤ -x + c)]
          rcases le_or_gt (1 / 10 - (x + c)) 0 with h1 | h1 <;>
            rcases le_or_gt (1 / 10 - (-x + c)) 0 with h2 | h2
          · rw [max_eq_left h1, max_eq_left h2]; linarith
          · rw [max_eq_left h1, max_eq_right h2.le]; linarith
          · rw [max_eq_right h1.le, max_eq_left h2]; linarith
          · rw [max_eq_right h1.le, max_eq_right h2.le]; linarith
      · rw [abs_of_nonneg hx0, abs_of_nonpos (by linarith : -x + c ≤ 0)]
        rcases le_or_gt (-c) x with hcx | hcx
        · rw [abs_of_nonneg (by linarith : 0 ≤ x + c)]
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith : x + c ≤ 0)]
          rcases le_or_gt (1 / 10 - -(x + c)) 0 with h1 | h1 <;>
            rcases le_or_gt (1 / 10 - -(-x + c)) 0 with h2 | h2
          · rw [max_eq_left h1, max_eq_left h2]; linarith
          · rw [max_eq_left h1, max_eq_right h2.le]; linarith
          · rw [max_eq_right h1.le, max_eq_left h2]; linarith
          · rw [max_eq_right h1.le, max_eq_right h2.le]; linarith
      · rw [abs_of_neg hx0, abs_of_nonneg (by linarith : 0 ≤ -x + c)]
        rcases le_or_gt c (-x) with hcx | hcx
        · rw [abs_of_nonpos (by linarith : x + c ≤ 0)]
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith : 0 ≤ x + c)]
          rcases le_or_gt (1 / 10 - (x + c)) 0 with h1 | h1 <;>
            rcases le_or_gt (1 / 10 - (-x + c)) 0 with h2 | h2
          · rw [max_eq_left h1, max_eq_left h2]; linarith
          · rw [max_eq_left h1, max_eq_right h2.le]; linarith
          · rw [max_eq_right h1.le, max_eq_left h2]; linarith
          · rw [max_eq_right h1.le, max_eq_right h2.le]; linarith
      · rw [abs_of_neg hx0, abs_of_nonpos (by linarith : x + c ≤ 0)]
        rcases le_or_gt (-c) (-x) with hcx | hcx
        · rw [abs_of_nonneg (by linarith : 0 ≤ -x + c)]
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith : -x + c ≤ 0)]
          rcases le_or_gt (1 / 10 - -(x + c)) 0 with h1 | h1 <;>
            rcases le_or_gt (1 / 10 - -(-x + c)) 0 with h2 | h2
          · rw [max_eq_left h1, max_eq_left h2]; linarith
          · rw [max_eq_left h1, max_eq_right h2.le]; linarith
          · rw [max_eq_right h1.le, max_eq_left h2]; linarith
          · rw [max_eq_right h1.le, max_eq_right h2.le]; linarith
    have hcalc : ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), max 0 (1 / 10 - |x + c|) ≤ 3 / 400 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)]
      have hneg_eq : ∫ x in (-(1 / 20 : ℝ))..(1 / 20), max 0 (1 / 10 - |-x + c|) =
          ∫ x in (-(1 / 20 : ℝ))..(1 / 20), max 0 (1 / 10 - |x + c|) := by
        simpa using intervalIntegral.integral_comp_neg (a := -(1 / 20 : ℝ)) (b := (1 / 20 : ℝ))
          (fun x : ℝ => max 0 (1 / 10 - |x + c|))
      have hi1 : IntervalIntegrable (fun x : ℝ => max 0 (1 / 10 - |x + c|)) volume (-(1 / 20)) (1 / 20) :=
        (continuous_const.max (continuous_const.sub ((continuous_id.add continuous_const).abs))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x : ℝ => max 0 (1 / 10 - |-x + c|)) volume (-(1 / 20)) (1 / 20) :=
        (continuous_const.max (continuous_const.sub ((continuous_neg.add continuous_const).abs))).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun x : ℝ => 2 * (1 / 10 - |x|)) volume (-(1 / 20)) (1 / 20) :=
        (continuous_const.mul (continuous_const.sub continuous_abs)).intervalIntegrable _ _
      have h2le : 2 * ∫ x in (-(1 / 20 : ℝ))..(1 / 20), max 0 (1 / 10 - |x + c|) ≤
          ∫ x in (-(1 / 20 : ℝ))..(1 / 20), 2 * (1 / 10 - |x|) := by
        calc 2 * ∫ x in (-(1 / 20 : ℝ))..(1 / 20), max 0 (1 / 10 - |x + c|)
            = (∫ x in (-(1 / 20 : ℝ))..(1 / 20), max 0 (1 / 10 - |x + c|)) +
              (∫ x in (-(1 / 20 : ℝ))..(1 / 20), max 0 (1 / 10 - |-x + c|)) := by rw [hneg_eq]; ring
          _ = ∫ x in (-(1 / 20 : ℝ))..(1 / 20), (max 0 (1 / 10 - |x + c|) + max 0 (1 / 10 - |-x + c|)) :=
              (intervalIntegral.integral_add hi1 hi2).symm
          _ ≤ ∫ x in (-(1 / 20 : ℝ))..(1 / 20), 2 * (1 / 10 - |x|) :=
              intervalIntegral.integral_mono_on (by norm_num) (hi1.add hi2) hi3 hsym_pt
      have heval : ∫ x in (-(1 / 20 : ℝ))..(1 / 20), 2 * (1 / 10 - |x|) = 3 / 200 := by
        rw [intervalIntegral.integral_const_mul]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (f := fun x : ℝ => (1 / 10 : ℝ) - |x|)
          ((continuous_const.sub continuous_abs).intervalIntegrable (μ := volume) (-(1 / 20 : ℝ)) 0)
          ((continuous_const.sub continuous_abs).intervalIntegrable (μ := volume) 0 (1 / 20 : ℝ))
        rw [← hsplit]
        have hleft : ∫ x in (-(1 / 20 : ℝ))..0, (1 / 10 - |x|) = ∫ x in (-(1 / 20 : ℝ))..0, (1 / 10 + x) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le (by norm_num)] at hx
          rw [abs_of_nonpos hx.2]; ring
        have hright : ∫ x in (0 : ℝ)..(1 / 20), (1 / 10 - |x|) = ∫ x in (0 : ℝ)..(1 / 20), (1 / 10 - x) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le (by norm_num)] at hx
          rw [abs_of_nonneg hx.1]
        rw [hleft, hright]
        have hd1 : ∀ x ∈ Set.uIcc (-(1 / 20 : ℝ)) 0,
            HasDerivAt (fun t : ℝ => t / 10 + t ^ 2 / 2) (1 / 10 + x) x := fun x _ => by
          have := ((hasDerivAt_id x).div_const 10).add (((hasDerivAt_pow 2 x).div_const 2))
          convert this using 1
          · ext t; rfl
          · simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring
        have hd2 : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 20),
            HasDerivAt (fun t : ℝ => t / 10 - t ^ 2 / 2) (1 / 10 - x) x := fun x _ => by
          have := ((hasDerivAt_id x).div_const 10).sub (((hasDerivAt_pow 2 x).div_const 2))
          convert this using 1
          · ext t; rfl
          · simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 ((continuous_const.add continuous_id).intervalIntegrable _ _),
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
        norm_num
      linarith
    exact le_trans houter_le hcalc

lemma triple_bad_le (p₁ p₂ p₃ : Fin 2 → ℤ)
    (h12 : p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0 ≠ 0)
    (h13 : p₁ 0 * p₃ 1 - p₁ 1 * p₃ 0 ≠ 0)
    (h23 : p₂ 0 * p₃ 1 - p₂ 1 * p₃ 0 ≠ 0)
    (b₁ b₂ b₃ : T1) :
    ∫ u : Td 2,
      badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
      badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) *
      badSetT.indicator (fun _ => (1 : ℝ)) (p₃ 0 • u 0 + p₃ 1 • u 1 + b₃) ≤ 3 / 400 := by
  have hex_rel : ∃ k : ℕ, 0 < k ∧ ∃ r₁ r₂ : ℤ,
      (k : ℤ) * p₃ 0 = r₁ * p₁ 0 + r₂ * p₂ 0 ∧ (k : ℤ) * p₃ 1 = r₁ * p₁ 1 + r₂ * p₂ 1 := by
    let D : ℤ := p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0
    have hDpos : 0 < D.natAbs := Int.natAbs_pos.mpr h12
    by_cases hD0 : 0 ≤ D
    · refine ⟨D.natAbs, hDpos, p₃ 0 * p₂ 1 - p₃ 1 * p₂ 0, p₁ 0 * p₃ 1 - p₁ 1 * p₃ 0, ?_, ?_⟩
      · rw [Int.natAbs_of_nonneg hD0]; simp only [D]; ring
      · rw [Int.natAbs_of_nonneg hD0]; simp only [D]; ring
    · refine ⟨D.natAbs, hDpos, -(p₃ 0 * p₂ 1 - p₃ 1 * p₂ 0), -(p₁ 0 * p₃ 1 - p₁ 1 * p₃ 0), ?_, ?_⟩
      · have hneg : (D.natAbs : ℤ) = -D := by omega
        rw [hneg]; simp only [D]; ring
      · have hneg : (D.natAbs : ℤ) = -D := by omega
        rw [hneg]; simp only [D]; ring
  set d : ℕ := Nat.find hex_rel
  have hd_spec : 0 < d ∧ ∃ r₁ r₂ : ℤ,
      (d : ℤ) * p₃ 0 = r₁ * p₁ 0 + r₂ * p₂ 0 ∧ (d : ℤ) * p₃ 1 = r₁ * p₁ 1 + r₂ * p₂ 1 :=
    Nat.find_spec hex_rel
  obtain ⟨hd_pos, r₁, r₂, hr0, hr1⟩ := hd_spec
  by_cases hd2 : 2 ≤ d
  · have hgcd : Nat.gcd (Nat.gcd r₁.natAbs r₂.natAbs) d = 1 := by
      set g := Nat.gcd (Nat.gcd r₁.natAbs r₂.natAbs) d
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hd_pos
      have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right _ _
      have hg_dvd_r1 : g ∣ r₁.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hg_dvd_r2 : g ∣ r₂.natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      by_contra hne1
      have hg2 : 2 ≤ g := by omega
      have hlt : d / g < d := Nat.div_lt_self hd_pos hg2
      have hpos' : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
      have h1 : (g : ℤ) * ((d / g : ℕ) : ℤ) = (d : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hg_dvd_d
      have h2 : (g : ℤ) * (r₁ / (g : ℤ)) = r₁ := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hg_dvd_r1)
      have h3 : (g : ℤ) * (r₂ / (g : ℤ)) = r₂ := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hg_dvd_r2)
      have hgZ : (g : ℤ) ≠ 0 := by omega
      have heq0 : ((d / g : ℕ) : ℤ) * p₃ 0 = (r₁ / (g : ℤ)) * p₁ 0 + (r₂ / (g : ℤ)) * p₂ 0 :=
        mul_left_cancel₀ hgZ (by
          calc (g : ℤ) * (((d / g : ℕ) : ℤ) * p₃ 0)
              = ((g : ℤ) * ((d / g : ℕ) : ℤ)) * p₃ 0 := by ring
            _ = (d : ℤ) * p₃ 0 := by rw [h1]
            _ = r₁ * p₁ 0 + r₂ * p₂ 0 := hr0
            _ = ((g : ℤ) * (r₁ / (g : ℤ))) * p₁ 0 + ((g : ℤ) * (r₂ / (g : ℤ))) * p₂ 0 := by rw [h2, h3]
            _ = (g : ℤ) * ((r₁ / (g : ℤ)) * p₁ 0 + (r₂ / (g : ℤ)) * p₂ 0) := by ring)
      have heq1 : ((d / g : ℕ) : ℤ) * p₃ 1 = (r₁ / (g : ℤ)) * p₁ 1 + (r₂ / (g : ℤ)) * p₂ 1 :=
        mul_left_cancel₀ hgZ (by
          calc (g : ℤ) * (((d / g : ℕ) : ℤ) * p₃ 1)
              = ((g : ℤ) * ((d / g : ℕ) : ℤ)) * p₃ 1 := by ring
            _ = (d : ℤ) * p₃ 1 := by rw [h1]
            _ = r₁ * p₁ 1 + r₂ * p₂ 1 := hr1
            _ = ((g : ℤ) * (r₁ / (g : ℤ))) * p₁ 1 + ((g : ℤ) * (r₂ / (g : ℤ))) * p₂ 1 := by rw [h2, h3]
            _ = (g : ℤ) * ((r₁ / (g : ℤ)) * p₁ 1 + (r₂ / (g : ℤ)) * p₂ 1) := by ring)
      exact Nat.find_min hex_rel hlt ⟨hpos', r₁ / (g : ℤ), r₂ / (g : ℤ), heq0, heq1⟩
    have hbez : ∃ m₁ m₂ m₃ : ℤ, m₁ * r₁ + m₂ * r₂ + m₃ * (d : ℤ) = 1 := by
      set g12 : ℕ := Nat.gcd r₁.natAbs r₂.natAbs
      have h1 : (g12 : ℤ) = r₁ * r₁.gcdA r₂ + r₂ * r₁.gcdB r₂ := by
        simpa [g12, Int.gcd] using Int.gcd_eq_gcd_ab r₁ r₂
      have h2 : (1 : ℤ) = (g12 : ℤ) * (g12 : ℤ).gcdA (d : ℤ) + (d : ℤ) * (g12 : ℤ).gcdB (d : ℤ) := by
        have hgcd' : ((g12 : ℤ).gcd (d : ℤ) : ℤ) = 1 := by
          have : (g12 : ℤ).gcd (d : ℤ) = 1 := by simpa [Int.gcd] using hgcd
          exact_mod_cast this
        rw [← hgcd']
        exact Int.gcd_eq_gcd_ab (g12 : ℤ) (d : ℤ)
      refine ⟨r₁.gcdA r₂ * (g12 : ℤ).gcdA (d : ℤ), r₁.gcdB r₂ * (g12 : ℤ).gcdA (d : ℤ),
        (g12 : ℤ).gcdB (d : ℤ), ?_⟩
      calc r₁.gcdA r₂ * (g12 : ℤ).gcdA (d : ℤ) * r₁ +
            r₁.gcdB r₂ * (g12 : ℤ).gcdA (d : ℤ) * r₂ + (g12 : ℤ).gcdB (d : ℤ) * (d : ℤ)
          = (r₁ * r₁.gcdA r₂ + r₂ * r₁.gcdB r₂) * (g12 : ℤ).gcdA (d : ℤ) +
              (d : ℤ) * (g12 : ℤ).gcdB (d : ℤ) := by ring
        _ = (g12 : ℤ) * (g12 : ℤ).gcdA (d : ℤ) + (d : ℤ) * (g12 : ℤ).gcdB (d : ℤ) := by rw [← h1]
        _ = 1 := h2.symm
    obtain ⟨m₁, m₂, m₃, hbez_eq⟩ := hbez
    set D : ℝ := (p₁ 0 : ℝ) * (p₂ 1 : ℝ) - (p₁ 1 : ℝ) * (p₂ 0 : ℝ)
    have hD : D ≠ 0 := by
      have : D = ((p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0 : ℤ) : ℝ) := by push_cast; rfl
      rw [this]; exact Int.cast_ne_zero.mpr h12
    set t0 : ℝ := ((p₂ 1 : ℝ) * (m₁ : ℝ) - (p₁ 1 : ℝ) * (m₂ : ℝ)) / D
    set t1 : ℝ := (-(p₂ 0 : ℝ) * (m₁ : ℝ) + (p₁ 0 : ℝ) * (m₂ : ℝ)) / D
    have ht_p1 : (p₁ 0 : ℝ) * t0 + (p₁ 1 : ℝ) * t1 = (m₁ : ℝ) := by
      simp only [t0, t1]; field_simp [hD]; simp only [D]; ring
    have ht_p2 : (p₂ 0 : ℝ) * t0 + (p₂ 1 : ℝ) * t1 = (m₂ : ℝ) := by
      simp only [t0, t1]; field_simp [hD]; simp only [D]; ring
    have ht_p3 : (p₃ 0 : ℝ) * t0 + (p₃ 1 : ℝ) * t1 = 1 / (d : ℝ) - (m₃ : ℝ) := by
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hr0R : (d : ℝ) * (p₃ 0 : ℝ) = (r₁ : ℝ) * (p₁ 0 : ℝ) + (r₂ : ℝ) * (p₂ 0 : ℝ) := by exact_mod_cast hr0
      have hr1R : (d : ℝ) * (p₃ 1 : ℝ) = (r₁ : ℝ) * (p₁ 1 : ℝ) + (r₂ : ℝ) * (p₂ 1 : ℝ) := by exact_mod_cast hr1
      have hbezR : (m₁ : ℝ) * (r₁ : ℝ) + (m₂ : ℝ) * (r₂ : ℝ) + (m₃ : ℝ) * (d : ℝ) = 1 := by exact_mod_cast hbez_eq
      have hmul : (d : ℝ) * ((p₃ 0 : ℝ) * t0 + (p₃ 1 : ℝ) * t1) = 1 - (m₃ : ℝ) * (d : ℝ) := by
        calc (d : ℝ) * ((p₃ 0 : ℝ) * t0 + (p₃ 1 : ℝ) * t1)
            = ((d : ℝ) * (p₃ 0 : ℝ)) * t0 + ((d : ℝ) * (p₃ 1 : ℝ)) * t1 := by ring
          _ = ((r₁ : ℝ) * (p₁ 0 : ℝ) + (r₂ : ℝ) * (p₂ 0 : ℝ)) * t0 +
              ((r₁ : ℝ) * (p₁ 1 : ℝ) + (r₂ : ℝ) * (p₂ 1 : ℝ)) * t1 := by rw [hr0R, hr1R]
          _ = (r₁ : ℝ) * ((p₁ 0 : ℝ) * t0 + (p₁ 1 : ℝ) * t1) +
              (r₂ : ℝ) * ((p₂ 0 : ℝ) * t0 + (p₂ 1 : ℝ) * t1) := by ring
          _ = (r₁ : ℝ) * (m₁ : ℝ) + (r₂ : ℝ) * (m₂ : ℝ) := by rw [ht_p1, ht_p2]
          _ = 1 - (m₃ : ℝ) * (d : ℝ) := by linarith
      field_simp [hdR]; linarith
    let v : Td 2 := ![(t0 : T1), (t1 : T1)]
    have hv_p1 : p₁ 0 • v 0 + p₁ 1 • v 1 = 0 := by
      change p₁ 0 • (t0 : T1) + p₁ 1 • (t1 : T1) = 0
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
      have : p₁ 0 • t0 + p₁ 1 • t1 = (m₁ : ℝ) := by simpa [zsmul_eq_mul] using ht_p1
      rw [this, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨m₁, by simp [zsmul_eq_mul]⟩
    have hv_p2 : p₂ 0 • v 0 + p₂ 1 • v 1 = 0 := by
      change p₂ 0 • (t0 : T1) + p₂ 1 • (t1 : T1) = 0
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
      have : p₂ 0 • t0 + p₂ 1 • t1 = (m₂ : ℝ) := by simpa [zsmul_eq_mul] using ht_p2
      rw [this, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨m₂, by simp [zsmul_eq_mul]⟩
    have hv_p3 : ∀ k : ℕ, p₃ 0 • ((k : ℤ) • v 0) + p₃ 1 • ((k : ℤ) • v 1) = (((k : ℝ) / (d : ℝ) : ℝ) : T1) := by
      intro k
      change p₃ 0 • ((k : ℤ) • (t0 : T1)) + p₃ 1 • ((k : ℤ) • (t1 : T1)) = _
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul,
        ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq,
        AddSubgroup.mem_zmultiples_iff]
      refine ⟨(k : ℤ) * m₃, ?_⟩
      simp only [zsmul_eq_mul]
      have hcalc : -((p₃ 0 : ℝ) * ((k : ℝ) * t0) + (p₃ 1 : ℝ) * ((k : ℝ) * t1)) + (k : ℝ) / (d : ℝ) =
          (k : ℝ) * (1 / (d : ℝ) - ((p₃ 0 : ℝ) * t0 + (p₃ 1 : ℝ) * t1)) := by ring
      push_cast; rw [hcalc, ht_p3]; ring
    let f3 : Td 2 → ℝ := fun u =>
      badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
      badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) *
      badSetT.indicator (fun _ => (1 : ℝ)) (p₃ 0 • u 0 + p₃ 1 • u 1 + b₃)
    have hshift_k : ∀ k : ℕ, ∫ u : Td 2, f3 u =
        ∫ u : Td 2,
          badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
          badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) *
          badSetT.indicator (fun _ => (1 : ℝ)) (p₃ 0 • u 0 + p₃ 1 • u 1 + b₃ + (((k : ℝ) / (d : ℝ) : ℝ) : T1)) := by
      intro k
      rw [← integral_add_right_eq_self (μ := (volume : Measure (Td 2))) f3 ((k : ℤ) • v)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [f3, Pi.add_apply, Pi.smul_apply]
      have he1 : p₁ 0 • (u 0 + (k : ℤ) • v 0) + p₁ 1 • (u 1 + (k : ℤ) • v 1) + b₁ =
          p₁ 0 • u 0 + p₁ 1 • u 1 + b₁ := by
        have : p₁ 0 • ((k : ℤ) • v 0) + p₁ 1 • ((k : ℤ) • v 1) = (k : ℤ) • (p₁ 0 • v 0 + p₁ 1 • v 1) := by
          rw [smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
            mul_comm (p₁ 0), mul_comm (p₁ 1)]
        rw [smul_add, smul_add]
        calc p₁ 0 • u 0 + p₁ 0 • (k : ℤ) • v 0 + (p₁ 1 • u 1 + p₁ 1 • (k : ℤ) • v 1) + b₁
            = p₁ 0 • u 0 + p₁ 1 • u 1 + (p₁ 0 • (k : ℤ) • v 0 + p₁ 1 • (k : ℤ) • v 1) + b₁ := by abel
          _ = p₁ 0 • u 0 + p₁ 1 • u 1 + b₁ := by rw [this, hv_p1, smul_zero, add_zero]
      have he2 : p₂ 0 • (u 0 + (k : ℤ) • v 0) + p₂ 1 • (u 1 + (k : ℤ) • v 1) + b₂ =
          p₂ 0 • u 0 + p₂ 1 • u 1 + b₂ := by
        have : p₂ 0 • ((k : ℤ) • v 0) + p₂ 1 • ((k : ℤ) • v 1) = (k : ℤ) • (p₂ 0 • v 0 + p₂ 1 • v 1) := by
          rw [smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
            mul_comm (p₂ 0), mul_comm (p₂ 1)]
        rw [smul_add, smul_add]
        calc p₂ 0 • u 0 + p₂ 0 • (k : ℤ) • v 0 + (p₂ 1 • u 1 + p₂ 1 • (k : ℤ) • v 1) + b₂
            = p₂ 0 • u 0 + p₂ 1 • u 1 + (p₂ 0 • (k : ℤ) • v 0 + p₂ 1 • (k : ℤ) • v 1) + b₂ := by abel
          _ = p₂ 0 • u 0 + p₂ 1 • u 1 + b₂ := by rw [this, hv_p2, smul_zero, add_zero]
      have he3 : p₃ 0 • (u 0 + (k : ℤ) • v 0) + p₃ 1 • (u 1 + (k : ℤ) • v 1) + b₃ =
          p₃ 0 • u 0 + p₃ 1 • u 1 + b₃ + (((k : ℝ) / (d : ℝ) : ℝ) : T1) := by
        rw [smul_add, smul_add]
        calc p₃ 0 • u 0 + p₃ 0 • (k : ℤ) • v 0 + (p₃ 1 • u 1 + p₃ 1 • (k : ℤ) • v 1) + b₃
            = p₃ 0 • u 0 + p₃ 1 • u 1 + b₃ + (p₃ 0 • (k : ℤ) • v 0 + p₃ 1 • (k : ℤ) • v 1) := by abel
          _ = _ := by rw [hv_p3 k]
      rw [he1, he2, he3]
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have havg : ∫ u : Td 2, f3 u =
        ∫ u : Td 2,
          badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
          badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) *
          ((∑ k ∈ Finset.range d, badSetT.indicator (fun _ => (1 : ℝ))
            (p₃ 0 • u 0 + p₃ 1 • u 1 + b₃ + (((k : ℝ) / (d : ℝ) : ℝ) : T1))) / (d : ℝ)) := by
      have hi_k : ∀ k ∈ Finset.range d, Integrable (fun u : Td 2 =>
          badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
          badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) *
          badSetT.indicator (fun _ => (1 : ℝ)) (p₃ 0 • u 0 + p₃ 1 • u 1 + b₃ + (((k : ℝ) / (d : ℝ) : ℝ) : T1)))
          volume := by
        intro k _
        let q1 : Td 2 → T1 := fun u => p₁ 0 • u 0 + p₁ 1 • u 1 + b₁
        let q2 : Td 2 → T1 := fun u => p₂ 0 • u 0 + p₂ 1 • u 1 + b₂
        let q3 : Td 2 → T1 := fun u => p₃ 0 • u 0 + p₃ 1 • u 1 + b₃ + (((k : ℝ) / (d : ℝ) : ℝ) : T1)
        have hq1 : Measurable q1 := by fun_prop
        have hq2 : Measurable q2 := by fun_prop
        have hq3 : Measurable q3 := by fun_prop
        have heq : (fun u : Td 2 =>
            badSetT.indicator (fun _ => (1 : ℝ)) (q1 u) *
            badSetT.indicator (fun _ => (1 : ℝ)) (q2 u) *
            badSetT.indicator (fun _ => (1 : ℝ)) (q3 u)) =
            (((q1 ⁻¹' badSetT) ∩ (q2 ⁻¹' badSetT)) ∩ (q3 ⁻¹' badSetT)).indicator (fun _ => (1 : ℝ)) := by
          ext u
          have hc : ∀ (q : Td 2 → T1), badSetT.indicator (fun _ => (1 : ℝ)) (q u) =
              (q ⁻¹' badSetT).indicator (fun _ => (1 : ℝ)) u := fun q => by
            by_cases h : q u ∈ badSetT <;> simp [h]
          rw [hc q1, hc q2, hc q3, indicator_mul_indicator_one, indicator_mul_indicator_one]
        change Integrable (fun u : Td 2 => badSetT.indicator (fun _ => (1 : ℝ)) (q1 u) *
            badSetT.indicator (fun _ => (1 : ℝ)) (q2 u) * badSetT.indicator (fun _ => (1 : ℝ)) (q3 u)) volume
        rw [heq]
        exact integrable_indicator_one
          (((measurableSet_badSetT.preimage hq1).inter (measurableSet_badSetT.preimage hq2)).inter
            (measurableSet_badSetT.preimage hq3))
      have hsum_eq : (d : ℝ) * ∫ u : Td 2, f3 u =
          ∑ k ∈ Finset.range d, ∫ u : Td 2,
            badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
            badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) *
            badSetT.indicator (fun _ => (1 : ℝ)) (p₃ 0 • u 0 + p₃ 1 • u 1 + b₃ + (((k : ℝ) / (d : ℝ) : ℝ) : T1)) := by
        simp_rw [← hshift_k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← integral_sum_finset _ _ hi_k] at hsum_eq
      have hdiv : ∫ u : Td 2, f3 u =
          (∫ u : Td 2, ∑ k ∈ Finset.range d,
            badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
            badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) *
            badSetT.indicator (fun _ => (1 : ℝ)) (p₃ 0 • u 0 + p₃ 1 • u 1 + b₃ + (((k : ℝ) / (d : ℝ) : ℝ) : T1))) /
          (d : ℝ) := by
        rw [← hsum_eq]; field_simp [hdR.ne']
      rw [hdiv, ← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [← Finset.mul_sum]; ring
    have hpair_val : ∫ u : Td 2,
        badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
        badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) = 1 / 100 := by
      have hmp := measurePreserving_pair_dot h12
      let g : Td 2 → ℝ := fun w =>
        badSetT.indicator (fun _ => (1 : ℝ)) (w 0 + b₁) * badSetT.indicator (fun _ => (1 : ℝ)) (w 1 + b₂)
      have hgm : AEStronglyMeasurable g volume := by
        have h1 : Measurable (fun w : Td 2 => w 0 + b₁) := by fun_prop
        have h2 : Measurable (fun w : Td 2 => w 1 + b₂) := by fun_prop
        exact (((measurable_const.indicator measurableSet_badSetT).comp h1).mul
          ((measurable_const.indicator measurableSet_badSetT).comp h2)).aestronglyMeasurable
      have hmap := integral_map (f := g) hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hgm)
      rw [hmp.map_eq] at hmap
      have heqg : ∫ u : Td 2,
          badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
          badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) = ∫ w : Td 2, g w :=
        hmap.symm
      rw [heqg]
      let fac : Fin 2 → T1 → ℝ := fun i z => badSetT.indicator (fun _ => (1 : ℝ)) (z + ![b₁, b₂] i)
      have hprod_eq : ∀ w : Td 2, g w = ∏ i : Fin 2, fac i (w i) := fun w => by
        simp [g, fac, Fin.prod_univ_two]
      simp_rw [hprod_eq]
      change ∫ w : Td 2, ∏ i : Fin 2, fac i (w i) ∂(Measure.pi fun _ => volume) = _
      rw [integral_fintype_prod_eq_prod fac, Fin.prod_univ_two]
      simp only [fac, Matrix.cons_val_zero, Matrix.cons_val_one,
        integral_add_right_eq_self, integral_badSetT]
      norm_num
    have hpair_int : Integrable (fun u : Td 2 =>
        badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
        badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) * (1 / 2)) volume := by
      let q1 : Td 2 → T1 := fun u => p₁ 0 • u 0 + p₁ 1 • u 1 + b₁
      let q2 : Td 2 → T1 := fun u => p₂ 0 • u 0 + p₂ 1 • u 1 + b₂
      have hq1 : Measurable q1 := by fun_prop
      have hq2 : Measurable q2 := by fun_prop
      have heq : (fun u : Td 2 => badSetT.indicator (fun _ => (1 : ℝ)) (q1 u) *
          badSetT.indicator (fun _ => (1 : ℝ)) (q2 u)) =
          ((q1 ⁻¹' badSetT) ∩ (q2 ⁻¹' badSetT)).indicator (fun _ => (1 : ℝ)) := by
        ext u; rw [← indicator_mul_indicator_one]
        by_cases h1 : q1 u ∈ badSetT <;> by_cases h2 : q2 u ∈ badSetT <;> simp [h1, h2, q1, q2]
      refine Integrable.mul_const ?_ _
      change Integrable (fun u : Td 2 => badSetT.indicator (fun _ => (1 : ℝ)) (q1 u) *
          badSetT.indicator (fun _ => (1 : ℝ)) (q2 u)) volume
      rw [heq]
      exact integrable_indicator_one
        ((measurableSet_badSetT.preimage hq1).inter (measurableSet_badSetT.preimage hq2))
    change ∫ u : Td 2, f3 u ≤ 3 / 400
    rw [havg]
    calc ∫ u : Td 2,
          badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
          badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) *
          ((∑ k ∈ Finset.range d, badSetT.indicator (fun _ => (1 : ℝ))
            (p₃ 0 • u 0 + p₃ 1 • u 1 + b₃ + (((k : ℝ) / (d : ℝ) : ℝ) : T1))) / (d : ℝ))
        ≤ ∫ u : Td 2,
          badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
          badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) * (1 / 2) := by
          apply integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall fun u => mul_nonneg (mul_nonneg
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
              (div_nonneg (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hdR.le)
          · exact hpair_int
          · exact Filter.Eventually.of_forall fun u => mul_le_mul_of_nonneg_left
              (avg_badSetT_div_le_half _ d hd2)
              (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
                (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
      _ = (1 / 100) * (1 / 2) := by rw [integral_mul_const, hpair_val]
      _ ≤ 3 / 400 := by norm_num
  · have hd1 : d = 1 := by omega
    rw [hd1, Nat.cast_one, one_mul] at hr0 hr1
    have hr1_ne : r₁ ≠ 0 := by
      intro h0; subst h0; simp only [zero_mul, zero_add] at hr0 hr1
      apply h23; rw [hr0, hr1]; ring
    have hr2_ne : r₂ ≠ 0 := by
      intro h0; subst h0; simp only [zero_mul, add_zero] at hr0 hr1
      apply h13; rw [hr0, hr1]; ring
    have hmp := measurePreserving_pair_dot h12
    have hrew_p3 : ∀ u : Td 2, p₃ 0 • u 0 + p₃ 1 • u 1 =
        r₁ • (p₁ 0 • u 0 + p₁ 1 • u 1) + r₂ • (p₂ 0 • u 0 + p₂ 1 • u 1) := by
      intro u
      rw [hr0, hr1, add_zsmul, add_zsmul, smul_add, smul_add, mul_zsmul, mul_zsmul, mul_zsmul, mul_zsmul]
      abel
    let g : Td 2 → ℝ := fun w =>
      badSetT.indicator (fun _ => (1 : ℝ)) (w 0 + b₁) *
      badSetT.indicator (fun _ => (1 : ℝ)) (w 1 + b₂) *
      badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • w 0 + r₂ • w 1 + b₃)
    have hgm : AEStronglyMeasurable g volume := by
      have h1 : Measurable (fun w : Td 2 => w 0 + b₁) := by fun_prop
      have h2 : Measurable (fun w : Td 2 => w 1 + b₂) := by fun_prop
      have h3 : Measurable (fun w : Td 2 => r₁ • w 0 + r₂ • w 1 + b₃) := by fun_prop
      exact ((((measurable_const.indicator measurableSet_badSetT).comp h1).mul
        ((measurable_const.indicator measurableSet_badSetT).comp h2)).mul
        ((measurable_const.indicator measurableSet_badSetT).comp h3)).aestronglyMeasurable
    have hmap := integral_map (f := g) hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hgm)
    rw [hmp.map_eq] at hmap
    have hstep1 : ∫ u : Td 2,
        badSetT.indicator (fun _ => (1 : ℝ)) (p₁ 0 • u 0 + p₁ 1 • u 1 + b₁) *
        badSetT.indicator (fun _ => (1 : ℝ)) (p₂ 0 • u 0 + p₂ 1 • u 1 + b₂) *
        badSetT.indicator (fun _ => (1 : ℝ)) (p₃ 0 • u 0 + p₃ 1 • u 1 + b₃) = ∫ w : Td 2, g w := by
      simp_rw [hrew_p3]; exact hmap.symm
    rw [hstep1]
    set γ : T1 := b₃ - r₁ • b₁ - r₂ • b₂
    have hshift_b : ∫ w : Td 2, g w =
        ∫ x : T1, ∫ y : T1,
          badSetT.indicator (fun _ => (1 : ℝ)) x *
          badSetT.indicator (fun _ => (1 : ℝ)) y *
          badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • x + r₂ • y + γ) := by
      have hsh := integral_add_right_eq_self (μ := (volume : Measure (Td 2))) g ![-b₁, -b₂]
      rw [← hsh]
      have hprod_equiv : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := T1))
          (volume : Measure (Td 2)) ((volume : Measure T1).prod (volume : Measure T1)) := by
        have h := MeasureTheory.volume_preserving_finTwoArrow T1
        exact h
      have heq_f : ∀ w : Td 2, g (w + ![-b₁, -b₂]) =
          badSetT.indicator (fun _ => (1 : ℝ)) (w 0) *
          badSetT.indicator (fun _ => (1 : ℝ)) (w 1) *
          badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • w 0 + r₂ • w 1 + γ) := by
        intro w
        simp only [g, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          neg_add_cancel_right]
        congr 2; simp only [γ, smul_add, smul_neg]; abel
      simp_rw [heq_f]
      have hint_2 : Integrable (fun p : T1 × T1 =>
          badSetT.indicator (fun _ => (1 : ℝ)) p.1 *
          badSetT.indicator (fun _ => (1 : ℝ)) p.2 *
          badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • p.1 + r₂ • p.2 + γ))
          ((volume : Measure T1).prod (volume : Measure T1)) := by
        let f3p : T1 × T1 → T1 := fun p => r₁ • p.1 + r₂ • p.2 + γ
        have hf3 : Measurable f3p := by fun_prop
        have heq : (fun p : T1 × T1 =>
            badSetT.indicator (fun _ => (1 : ℝ)) p.1 *
            badSetT.indicator (fun _ => (1 : ℝ)) p.2 *
            badSetT.indicator (fun _ => (1 : ℝ)) (f3p p)) =
            (((Prod.fst ⁻¹' badSetT) ∩ (Prod.snd ⁻¹' badSetT)) ∩ (f3p ⁻¹' badSetT)).indicator (fun _ => (1 : ℝ)) := by
          ext p
          have h1 : badSetT.indicator (fun _ => (1 : ℝ)) p.1 = (Prod.fst ⁻¹' badSetT).indicator (fun _ => (1 : ℝ)) p := by
            by_cases h : p.1 ∈ badSetT <;> simp [h]
          have h2 : badSetT.indicator (fun _ => (1 : ℝ)) p.2 = (Prod.snd ⁻¹' badSetT).indicator (fun _ => (1 : ℝ)) p := by
            by_cases h : p.2 ∈ badSetT <;> simp [h]
          have h3 : badSetT.indicator (fun _ => (1 : ℝ)) (f3p p) = (f3p ⁻¹' badSetT).indicator (fun _ => (1 : ℝ)) p := by
            by_cases h : f3p p ∈ badSetT <;> simp [h]
          rw [h1, h2, h3, indicator_mul_indicator_one, indicator_mul_indicator_one]
        change Integrable (fun p : T1 × T1 => badSetT.indicator (fun _ => (1 : ℝ)) p.1 *
            badSetT.indicator (fun _ => (1 : ℝ)) p.2 * badSetT.indicator (fun _ => (1 : ℝ)) (f3p p)) _
        rw [heq]
        exact (integrable_const (1 : ℝ)).indicator
          (((measurableSet_badSetT.preimage measurable_fst).inter
            (measurableSet_badSetT.preimage measurable_snd)).inter (measurableSet_badSetT.preimage hf3))
      have hcomp := hprod_equiv.integral_comp' (g := fun p : T1 × T1 =>
          badSetT.indicator (fun _ => (1 : ℝ)) p.1 *
          badSetT.indicator (fun _ => (1 : ℝ)) p.2 *
          badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • p.1 + r₂ • p.2 + γ))
      rw [← MeasureTheory.integral_prod _ hint_2, ← hcomp]
      rfl
    rw [hshift_b]
    have hpull : ∀ F : T1 → ℝ, (∀ z, 0 ≤ F z) →
        ∫ z : T1, badSetT.indicator (fun _ => (1 : ℝ)) z * F z =
        ∫ t in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), F (t : T1) := by
      intro F _
      rw [← AddCircle.integral_preimage (1 : ℝ) (-(1 / 2 : ℝ))]
      have hcongr : ∀ t ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1),
          badSetT.indicator (fun _ => (1 : ℝ)) (t : T1) * F (t : T1) =
          (Set.Ioo (-(1 / 20 : ℝ)) (1 / 20)).indicator (fun s : ℝ => F (s : T1)) t := by
        intro t ht
        have ht' : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨le_of_lt ht.1, by linarith [ht.2]⟩
        have hiff : (t : T1) ∈ badSetT ↔ t ∈ Set.Ioo (-(1 / 20 : ℝ)) (1 / 20) := by
          simp only [badSetT, Set.mem_ofPred_eq, rhoC_coe, rho_eq_abs_of_mem_Icc ht', Set.mem_Ioo, abs_lt]
        by_cases h : (t : T1) ∈ badSetT
        · rw [Set.indicator_of_mem h, one_mul, Set.indicator_of_mem (hiff.mp h)]
        · rw [Set.indicator_of_notMem h, zero_mul, Set.indicator_of_notMem (fun h' => h (hiff.mpr h'))]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        MeasureTheory.integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo]
      have hsub : Set.Ioo (-(1 / 20 : ℝ)) (1 / 20) ⊆ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
        intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Set.inter_eq_left.mpr hsub]
    have hpull2 : ∫ x : T1, ∫ y : T1,
          badSetT.indicator (fun _ => (1 : ℝ)) x *
          badSetT.indicator (fun _ => (1 : ℝ)) y *
          badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • x + r₂ • y + γ) =
        ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
          badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • (x : T1) + r₂ • (y : T1) + γ) := by
      have hrew_x : ∀ x : T1,
          (∫ y : T1, badSetT.indicator (fun _ => (1 : ℝ)) x *
            badSetT.indicator (fun _ => (1 : ℝ)) y *
            badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • x + r₂ • y + γ)) =
          badSetT.indicator (fun _ => (1 : ℝ)) x *
            ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
              badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • x + r₂ • (y : T1) + γ) := by
        intro x
        simp_rw [mul_assoc, integral_const_mul]
        congr 1
        exact hpull (fun y => badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • x + r₂ • y + γ))
          (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      simp_rw [hrew_x]
      exact hpull (fun x => ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
          badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • x + r₂ • (y : T1) + γ))
        (fun _ => integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    rw [hpull2]
    by_cases hr2_big : 2 ≤ r₂.natAbs
    · have hfin_x : IsFiniteMeasure (volume.restrict (Set.Ioo (-(1 / 20 : ℝ)) (1 / 20))) :=
        ⟨by simp [Real.volume_Ioo]⟩
      calc ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
            badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • (x : T1) + r₂ • (y : T1) + γ)
          ≤ ∫ _ in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), (1 / 20 : ℝ) := by
            apply integral_mono_of_nonneg
            · exact Filter.Eventually.of_forall fun _ =>
                integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
            · exact integrable_const _
            · exact Filter.Eventually.of_forall fun x => by
                have heq : ∀ y : ℝ, r₁ • (x : T1) + r₂ • (y : T1) + γ =
                    r₂ • (y : T1) + (r₁ • (x : T1) + γ) := fun y => by abel
                simp_rw [heq]
                exact integral_bad_mul_int_le r₂ hr2_big (r₁ • (x : T1) + γ)
        _ = 1 / 200 := by
            simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
            rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
        _ ≤ 3 / 400 := by norm_num
    · by_cases hr1_big : 2 ≤ r₁.natAbs
      · have hfin_x : IsFiniteMeasure (volume.restrict (Set.Ioo (-(1 / 20 : ℝ)) (1 / 20))) :=
          ⟨by simp [Real.volume_Ioo]⟩
        have hswap : ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
              badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • (x : T1) + r₂ • (y : T1) + γ) =
            ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
              badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • (x : T1) + r₂ • (y : T1) + γ) := by
          apply integral_integral_swap
          let fp : ℝ × ℝ → T1 := fun p => r₁ • (p.1 : T1) + r₂ • (p.2 : T1) + γ
          have hfp : Measurable fp := by fun_prop
          have heq : (Function.uncurry fun x y : ℝ =>
              badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • (x : T1) + r₂ • (y : T1) + γ)) =
              (fp ⁻¹' badSetT).indicator (fun _ => (1 : ℝ)) := by
            ext ⟨x, y⟩; by_cases h : fp (x, y) ∈ badSetT <;> simp [h, fp]
          rw [heq]
          exact (integrable_const (1 : ℝ)).indicator (measurableSet_badSetT.preimage hfp)
        rw [hswap]
        calc ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
              badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • (x : T1) + r₂ • (y : T1) + γ)
            ≤ ∫ _ in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), (1 / 20 : ℝ) := by
              apply integral_mono_of_nonneg
              · exact Filter.Eventually.of_forall fun _ =>
                  integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
              · exact integrable_const _
              · exact Filter.Eventually.of_forall fun y => by
                  have heq : ∀ x : ℝ, r₁ • (x : T1) + r₂ • (y : T1) + γ =
                      r₁ • (x : T1) + (r₂ • (y : T1) + γ) := fun x => by abel
                  simp_rw [heq]
                  exact integral_bad_mul_int_le r₁ hr1_big (r₂ • (y : T1) + γ)
          _ = 1 / 200 := by
              simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
              rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
          _ ≤ 3 / 400 := by norm_num
      · have hr1_pm : r₁ = 1 ∨ r₁ = -1 := by omega
        have hr2_pm : r₂ = 1 ∨ r₂ = -1 := by omega
        have hflip_Ioo : ∀ F : ℝ → ℝ,
            ∫ t in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), F (-t) =
            ∫ t in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), F t := fun F => by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by norm_num),
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by norm_num)]
          simp [intervalIntegral.integral_comp_neg]
        have hred : ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
              badSetT.indicator (fun _ => (1 : ℝ)) (r₁ • (x : T1) + r₂ • (y : T1) + γ) =
            ∫ x in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20), ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
              badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + γ) := by
          rcases hr1_pm with rfl | rfl <;> rcases hr2_pm with rfl | rfl
          · simp
          · refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
            have := hflip_Ioo (fun y : ℝ => badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + γ))
            rw [← this]
            refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
            have heq : (1 : ℤ) • (x : T1) + (-1 : ℤ) • (y : T1) = ((x + -y : ℝ) : T1) := by
              rw [one_zsmul, neg_one_zsmul, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add]
            rw [heq]
          · rw [← hflip_Ioo (fun x : ℝ => ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
              badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + γ))]
            refine setIntegral_congr_fun measurableSet_Ioo fun x _ =>
              setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
            have heq : (-1 : ℤ) • (x : T1) + (1 : ℤ) • (y : T1) = ((-x + y : ℝ) : T1) := by
              rw [one_zsmul, neg_one_zsmul, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add]
            rw [heq]
          · rw [← hflip_Ioo (fun x : ℝ => ∫ y in Set.Ioo (-(1 / 20 : ℝ)) (1 / 20),
              badSetT.indicator (fun _ => (1 : ℝ)) (((x + y : ℝ) : T1) + γ))]
            refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
            rw [← hflip_Ioo (fun y : ℝ => badSetT.indicator (fun _ => (1 : ℝ)) (((-x + y : ℝ) : T1) + γ))]
            refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
            have heq : (-1 : ℤ) • (x : T1) + (-1 : ℤ) • (y : T1) = ((-x + -y : ℝ) : T1) := by
              rw [neg_one_zsmul, neg_one_zsmul, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_neg,
                ← QuotientAddGroup.mk_add]
            rw [heq]
        rw [hred]
        exact integral_bad_sum_unit_le γ

lemma eleven_rows_dim2_bound (p : Fin 11 → Fin 2 → ℤ)
    (hp : ∀ i j : Fin 11, i ≠ j → p i 0 * p j 1 - p i 1 * p j 0 ≠ 0)
    (b : Fin 11 → T1) :
    (9 / 400 : ℝ) ≤ goodProb Finset.univ p b := by
  let dot2 : Fin 11 → Td 2 → T1 := fun i u => p i 0 • u 0 + p i 1 • u 1 + b i
  let B : Fin 11 → Td 2 → ℝ := fun i u => badSetT.indicator (fun _ => (1 : ℝ)) (dot2 i u)
  let G : Fin 11 → Td 2 → ℝ := fun i u => goodSetT.indicator (fun _ => (1 : ℝ)) (dot2 i u)
  have hGB : ∀ i u, G i u = 1 - B i u := fun i u => by
    simp only [G, B]
    by_cases h : dot2 i u ∈ badSetT
    · have hg : dot2 i u ∉ goodSetT := by change ¬ (1 / 20 ≤ rhoC (dot2 i u)); exact not_le.mpr h
      rw [Set.indicator_of_mem h, Set.indicator_of_notMem hg]; norm_num
    · have hg : dot2 i u ∈ goodSetT := by change 1 / 20 ≤ rhoC (dot2 i u); exact not_lt.mp h
      rw [Set.indicator_of_notMem h, Set.indicator_of_mem hg]; norm_num
  have hdot_eq : ∀ i u, (∑ j : Fin 2, p i j • u j) + b i = dot2 i u := fun i u => by
    simp [dot2, Fin.sum_univ_two]
  let rest : Finset (Fin 11) := (Finset.univ.erase (0 : Fin 11)).erase (1 : Fin 11)
  have hrest_card : rest.card = 9 := by decide
  have hpt : ∀ u : Td 2,
      G 0 u * G 1 u - ∑ i ∈ rest, (B i u - B i u * B 0 u - B i u * B 1 u + B i u * B 0 u * B 1 u) ≤
      (goodEvent Finset.univ p b).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    have hfac : ∀ i ∈ rest,
        B i u - B i u * B 0 u - B i u * B 1 u + B i u * B 0 u * B 1 u = B i u * G 0 u * G 1 u := by
      intro i _; rw [hGB 0 u, hGB 1 u]; ring
    rw [Finset.sum_congr rfl hfac]
    by_cases hall : u ∈ goodEvent Finset.univ p b
    · rw [Set.indicator_of_mem hall]
      have hG01 : G 0 u * G 1 u ≤ 1 := by
        have h0 : G 0 u ≤ 1 := by simp only [G]; by_cases h : dot2 0 u ∈ goodSetT <;> simp [h]
        have h1 : G 1 u ≤ 1 := by simp only [G]; by_cases h : dot2 1 u ∈ goodSetT <;> simp [h]
        have h0n : 0 ≤ G 0 u := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have h1n : 0 ≤ G 1 u := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        nlinarith
      have hsnn : 0 ≤ ∑ i ∈ rest, B i u * G 0 u * G 1 u :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      linarith
    · rw [Set.indicator_of_notMem hall]
      have hall' : ¬ ∀ i : Fin 11, dot2 i u ∈ goodSetT := by
        intro h; apply hall; intro i _; rw [hdot_eq]; exact h i
      push Not at hall'
      obtain ⟨i₀, hi₀⟩ := hall'
      by_cases h01 : i₀ = 0 ∨ i₀ = 1
      · rcases h01 with rfl | rfl
        · have hG0 : G 0 u = 0 := Set.indicator_of_notMem hi₀ _
          simp [hG0]
        · have hG1 : G 1 u = 0 := Set.indicator_of_notMem hi₀ _
          simp [hG1]
      · push Not at h01
        have hi₀_rest : i₀ ∈ rest := by
          simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨h01.2, h01.1⟩
        have hBi0 : B i₀ u = 1 := by
          have hb : dot2 i₀ u ∈ badSetT := by change rhoC _ < 1 / 20; exact not_le.mp hi₀
          exact Set.indicator_of_mem hb _
        have hge : G 0 u * G 1 u ≤ ∑ i ∈ rest, B i u * G 0 u * G 1 u := by
          calc G 0 u * G 1 u = B i₀ u * G 0 u * G 1 u := by rw [hBi0, one_mul]
            _ ≤ _ := Finset.single_le_sum (f := fun i => B i u * G 0 u * G 1 u)
                (fun i _ => mul_nonneg (mul_nonneg
                  (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
                  (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
                  (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hi₀_rest
        linarith
  have hm_dot : ∀ i : Fin 11, Measurable (dot2 i) := fun i => by simp only [dot2]; fun_prop
  have hi_B : ∀ i : Fin 11, Integrable (B i) volume := fun i => by
    have heq : B i = (dot2 i ⁻¹' badSetT).indicator (fun _ => (1 : ℝ)) := by
      ext u; simp only [B]; by_cases h : dot2 i u ∈ badSetT <;> simp [h]
    rw [heq]; exact integrable_indicator_one (measurableSet_badSetT.preimage (hm_dot i))
  have hi_BB : ∀ i j : Fin 11, Integrable (fun u => B i u * B j u) volume := fun i j => by
    have heq : (fun u => B i u * B j u) =
        ((dot2 i ⁻¹' badSetT) ∩ (dot2 j ⁻¹' badSetT)).indicator (fun _ => (1 : ℝ)) := by
      ext u; rw [← indicator_mul_indicator_one]; simp only [B]
      by_cases h1 : dot2 i u ∈ badSetT <;> by_cases h2 : dot2 j u ∈ badSetT <;> simp [h1, h2]
    rw [heq]
    exact integrable_indicator_one
      ((measurableSet_badSetT.preimage (hm_dot i)).inter (measurableSet_badSetT.preimage (hm_dot j)))
  have hi_BBB : ∀ i : Fin 11, Integrable (fun u => B i u * B 0 u * B 1 u) volume := fun i => by
    have heq : (fun u => B i u * B 0 u * B 1 u) =
        (((dot2 i ⁻¹' badSetT) ∩ (dot2 0 ⁻¹' badSetT)) ∩ (dot2 1 ⁻¹' badSetT)).indicator (fun _ => (1 : ℝ)) := by
      ext u
      have hc : ∀ k, B k u = (dot2 k ⁻¹' badSetT).indicator (fun _ => (1 : ℝ)) u := fun k => by
        simp only [B]; by_cases h : dot2 k u ∈ badSetT <;> simp [h]
      rw [hc i, hc 0, hc 1, indicator_mul_indicator_one, indicator_mul_indicator_one]
    rw [heq]
    exact integrable_indicator_one
      (((measurableSet_badSetT.preimage (hm_dot i)).inter (measurableSet_badSetT.preimage (hm_dot 0))).inter
        (measurableSet_badSetT.preimage (hm_dot 1)))
  have hi_GG : Integrable (fun u => G 0 u * G 1 u) volume := by
    have heq : (fun u => G 0 u * G 1 u) =
        ((dot2 0 ⁻¹' goodSetT) ∩ (dot2 1 ⁻¹' goodSetT)).indicator (fun _ => (1 : ℝ)) := by
      ext u; rw [← indicator_mul_indicator_one]; simp only [G]
      by_cases h1 : dot2 0 u ∈ goodSetT <;> by_cases h2 : dot2 1 u ∈ goodSetT <;> simp [h1, h2]
    rw [heq]
    exact integrable_indicator_one
      ((measurableSet_goodSetT.preimage (hm_dot 0)).inter (measurableSet_goodSetT.preimage (hm_dot 1)))
  have hi_term : ∀ i ∈ rest, Integrable (fun u =>
      B i u - B i u * B 0 u - B i u * B 1 u + B i u * B 0 u * B 1 u) volume := fun i _ =>
    (((hi_B i).sub (hi_BB i 0)).sub (hi_BB i 1)).add (hi_BBB i)
  have hi_sum := integrable_sum_finset rest _ hi_term
  have hi_lhs : Integrable (fun u : Td 2 =>
      G 0 u * G 1 u - ∑ i ∈ rest, (B i u - B i u * B 0 u - B i u * B 1 u + B i u * B 0 u * B 1 u)) volume :=
    hi_GG.sub hi_sum
  have hi_rhs : Integrable ((goodEvent Finset.univ p b).indicator (fun _ => (1 : ℝ))) volume :=
    integrable_indicator_one (measurableSet_goodEvent Finset.univ p b)
  have hmono := integral_mono hi_lhs hi_rhs hpt
  rw [integral_sub hi_GG hi_sum, integral_sum_finset rest _ hi_term] at hmono
  have hGG_val : ∫ u : Td 2, G 0 u * G 1 u = 81 / 100 := by
    have hmp := measurePreserving_pair_dot (hp 0 1 (by decide))
    let f : Td 2 → ℝ := fun w =>
      goodSetT.indicator (fun _ => (1 : ℝ)) (w 0 + b 0) * goodSetT.indicator (fun _ => (1 : ℝ)) (w 1 + b 1)
    have hfm : AEStronglyMeasurable f volume := by
      have h1 : Measurable (fun w : Td 2 => w 0 + b 0) := by fun_prop
      have h2 : Measurable (fun w : Td 2 => w 1 + b 1) := by fun_prop
      exact (((measurable_const.indicator measurableSet_goodSetT).comp h1).mul
        ((measurable_const.indicator measurableSet_goodSetT).comp h2)).aestronglyMeasurable
    have hmap := integral_map (f := f) hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hfm)
    rw [hmp.map_eq] at hmap
    have heq : ∫ u : Td 2, G 0 u * G 1 u = ∫ w : Td 2, f w := hmap.symm
    rw [heq]
    let fac : Fin 2 → T1 → ℝ := fun k z => goodSetT.indicator (fun _ => (1 : ℝ)) (z + ![b 0, b 1] k)
    have hpr : ∀ w : Td 2, f w = ∏ k : Fin 2, fac k (w k) := fun w => by simp [f, fac, Fin.prod_univ_two]
    simp_rw [hpr]
    change ∫ w : Td 2, ∏ k : Fin 2, fac k (w k) ∂(Measure.pi fun _ => volume) = _
    rw [integral_fintype_prod_eq_prod fac, Fin.prod_univ_two]
    simp only [fac, Matrix.cons_val_zero, Matrix.cons_val_one,
      integral_add_right_eq_self, integral_goodSetT]
    norm_num
  have hB_val : ∀ i : Fin 11, ∫ u : Td 2, B i u = 1 / 10 := by
    intro i
    have hne : p i ≠ 0 := by
      intro h0
      have hdet := hp i (if i = 0 then 1 else 0) (by split_ifs <;> intro h <;> simp_all)
      simp [h0] at hdet
    have hmp := measurePreserving_dot (p i) hne
    have hmap := integral_map (f := fun z : T1 => badSetT.indicator (fun _ => (1 : ℝ)) (z + b i))
      hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact ((measurable_const.indicator measurableSet_badSetT).comp
        (measurable_id.add measurable_const)).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    have heq : ∫ u : Td 2, B i u = ∫ z : T1, badSetT.indicator (fun _ => (1 : ℝ)) (z + b i) := by
      have hpt' : ∀ u : Td 2, B i u =
          badSetT.indicator (fun _ => (1 : ℝ)) ((∑ j : Fin 2, p i j • u j) + b i) := fun u => by
        simp [B, dot2, Fin.sum_univ_two]
      simp_rw [hpt']; exact hmap.symm
    rw [heq, integral_add_right_eq_self, integral_badSetT]
  have hBB_val : ∀ i j : Fin 11, i ≠ j → ∫ u : Td 2, B i u * B j u = 1 / 100 := by
    intro i j hij
    have hmp := measurePreserving_pair_dot (hp i j hij)
    let f : Td 2 → ℝ := fun w =>
      badSetT.indicator (fun _ => (1 : ℝ)) (w 0 + b i) * badSetT.indicator (fun _ => (1 : ℝ)) (w 1 + b j)
    have hfm : AEStronglyMeasurable f volume := by
      have h1 : Measurable (fun w : Td 2 => w 0 + b i) := by fun_prop
      have h2 : Measurable (fun w : Td 2 => w 1 + b j) := by fun_prop
      exact (((measurable_const.indicator measurableSet_badSetT).comp h1).mul
        ((measurable_const.indicator measurableSet_badSetT).comp h2)).aestronglyMeasurable
    have hmap := integral_map (f := f) hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hfm)
    rw [hmp.map_eq] at hmap
    have heq : ∫ u : Td 2, B i u * B j u = ∫ w : Td 2, f w := hmap.symm
    rw [heq]
    let fac : Fin 2 → T1 → ℝ := fun k z => badSetT.indicator (fun _ => (1 : ℝ)) (z + ![b i, b j] k)
    have hpr : ∀ w : Td 2, f w = ∏ k : Fin 2, fac k (w k) := fun w => by simp [f, fac, Fin.prod_univ_two]
    simp_rw [hpr]
    change ∫ w : Td 2, ∏ k : Fin 2, fac k (w k) ∂(Measure.pi fun _ => volume) = _
    rw [integral_fintype_prod_eq_prod fac, Fin.prod_univ_two]
    simp only [fac, Matrix.cons_val_zero, Matrix.cons_val_one,
      integral_add_right_eq_self, integral_badSetT]
    norm_num
  have hterm_le : ∀ i ∈ rest,
      ∫ u : Td 2, (B i u - B i u * B 0 u - B i u * B 1 u + B i u * B 0 u * B 1 u) ≤ 35 / 400 := by
    intro i hi
    have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hsub1 : Integrable (fun u => B i u - B i u * B 0 u) volume := (hi_B i).sub (hi_BB i 0)
    have hsub2 : Integrable (fun u => B i u - B i u * B 0 u - B i u * B 1 u) volume := hsub1.sub (hi_BB i 1)
    rw [integral_add hsub2 (hi_BBB i), integral_sub hsub1 (hi_BB i 1), integral_sub (hi_B i) (hi_BB i 0),
      hB_val i, hBB_val i 0 hi0, hBB_val i 1 hi1]
    have h3 : ∫ u : Td 2, B i u * B 0 u * B 1 u ≤ 3 / 400 :=
      triple_bad_le (p i) (p 0) (p 1) (hp i 0 hi0) (hp i 1 hi1) (hp 0 1 (by decide)) (b i) (b 0) (b 1)
    linarith
  have hsum_le : ∑ i ∈ rest, ∫ u : Td 2,
      (B i u - B i u * B 0 u - B i u * B 1 u + B i u * B 0 u * B 1 u) ≤ 315 / 400 := by
    calc ∑ i ∈ rest, ∫ u : Td 2, (B i u - B i u * B 0 u - B i u * B 1 u + B i u * B 0 u * B 1 u)
        ≤ ∑ _i ∈ rest, (35 / 400 : ℝ) := Finset.sum_le_sum hterm_le
      _ = 315 / 400 := by rw [Finset.sum_const, hrest_card]; norm_num
  change _ ≤ goodProb Finset.univ p b at hmono
  linarith


end Conjectures.LonelyRunner.ShortRelationsLowerDensityProof
