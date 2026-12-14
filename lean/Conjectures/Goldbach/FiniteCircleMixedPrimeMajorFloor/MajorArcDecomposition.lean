import Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloor.MainTermFloor

/-!
Disjointness of the major arcs `arcs 105`, 1-periodicity gluing of the `d = 1`
half-arcs at `0` and `1`, and splitting of `coeff (arcs 105) n` into the main
term and the three error terms.
-/

open scoped BigOperators ComplexConjugate
open Finset MeasureTheory intervalIntegral

namespace Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux

lemma continuous_modelW (W : Finset ℕ) (d : ℕ) : Continuous (fun β : ℝ => modelW W d β) := by
  unfold modelW
  exact continuous_const.mul (continuous_V W)

lemma continuous_errW (W : Finset ℕ) (d a : ℕ) : Continuous (fun β : ℝ => errW W d a β) := by
  unfold errW
  exact ((continuous_S W).comp (continuous_const.add continuous_id)).sub (continuous_modelW W d)

private def arcPairsB (B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 B).biUnion fun d =>
    ((Finset.Icc 0 d).filter (fun a => a.Coprime d)).image (fun a => (d, a))

private noncomputable def arcSet (p : ℕ × ℕ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩
    Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - arcRad p.1) ((p.2 : ℝ) / (p.1 : ℝ) + arcRad p.1)

private lemma mem_arcPairsB_iff {B : ℕ} {p : ℕ × ℕ} :
    p ∈ arcPairsB B ↔ p.1 ∈ Finset.Icc 1 B ∧ p.2 ∈ Finset.Icc 0 p.1 ∧ p.2.Coprime p.1 := by
  unfold arcPairsB
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨d, hd, a, ⟨ha, hcop⟩, hpeq⟩
    rcases p with ⟨p1, p2⟩
    simp only [Prod.mk.injEq] at hpeq
    rcases hpeq with ⟨rfl, rfl⟩
    exact ⟨hd, ha, hcop⟩
  · rintro ⟨hd, ha, hcop⟩
    exact ⟨p.1, hd, p.2, ⟨ha, hcop⟩, by rfl⟩

private lemma arcs_105_eq_biUnion : arcs 105 = ⋃ p ∈ arcPairsB 105, arcSet p := by
  ext t
  simp only [arcs, Set.mem_ofPred_eq, Set.mem_iUnion, arcSet, Set.mem_inter_iff,
    Set.mem_Icc, abs_sub_le_iff, arcRad, mem_arcPairsB_iff]
  constructor
  · rintro ⟨ht01, d, hd, a, ha, hcop, hdist⟩
    refine ⟨(d, a), ⟨hd, ha, hcop⟩, ht01, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨d, a⟩, ⟨hd, ha, hcop⟩, ht01, hlo, hhi⟩
    refine ⟨ht01, d, hd, a, ha, hcop, ?_, ?_⟩ <;> linarith

private lemma cross_ne_of_coprime_ne {d₁ a₁ d₂ a₂ : ℕ}
    (hd₁ : 0 < d₁) (hc₁ : a₁.Coprime d₁) (hc₂ : a₂.Coprime d₂)
    (hne : (d₁, a₁) ≠ (d₂, a₂)) : a₁ * d₂ ≠ a₂ * d₁ := by
  intro heq
  have hd1_dvd : d₁ ∣ d₂ := hc₁.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
  have hd2_dvd : d₂ ∣ d₁ := hc₂.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
  have hd_eq : d₁ = d₂ := Nat.dvd_antisymm hd1_dvd hd2_dvd
  subst hd_eq
  have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hd₁ heq
  subst ha_eq
  exact hne rfl

private lemma arcRad_le_top {d : ℕ} (hd : 1 ≤ d) : arcRad d ≤ (105 : ℝ) / (H : ℝ) := by
  unfold arcRad
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hH : (0 : ℝ) < (H : ℝ) := H_pos
  rw [div_le_div_iff₀ (by positivity) hH]
  nlinarith

private lemma H_ge_1e8 : (10 ^ 8 : ℝ) ≤ (H : ℝ) := by
  have hnat : 10 ^ 8 ≤ H := by decide
  exact_mod_cast hnat

private lemma arcSet_disjoint_arith {d₁ a₁ d₂ a₂ : ℕ}
    (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂) (hd₁_le : d₁ ≤ 105) (hd₂_le : d₂ ≤ 105)
    (hcross_ne : a₁ * d₂ ≠ a₂ * d₁) {t : ℝ}
    (ht₁ : t ∈ Set.Icc ((a₁ : ℝ) / (d₁ : ℝ) - arcRad d₁) ((a₁ : ℝ) / (d₁ : ℝ) + arcRad d₁))
    (ht₂ : t ∈ Set.Icc ((a₂ : ℝ) / (d₂ : ℝ) - arcRad d₂) ((a₂ : ℝ) / (d₂ : ℝ) + arcRad d₂)) :
    False := by
  have hdiff_ge_one : (1 : ℝ) ≤ |(a₁ : ℝ) * (d₂ : ℝ) - (a₂ : ℝ) * (d₁ : ℝ)| := by
    have hz : ((a₁ : ℤ) * (d₂ : ℤ) - (a₂ : ℤ) * (d₁ : ℤ)) ≠ 0 := by
      intro hz0
      have heqZ : (a₁ : ℤ) * (d₂ : ℤ) = (a₂ : ℤ) * (d₁ : ℤ) := sub_eq_zero.mp hz0
      have heqN : a₁ * d₂ = a₂ * d₁ := by exact_mod_cast heqZ
      exact hcross_ne heqN
    exact_mod_cast Int.one_le_abs hz
  have hd₁R : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁_pos
  have hd₂R : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hd₂_pos
  have hcenter_dist : 1 / ((d₁ : ℝ) * (d₂ : ℝ)) ≤ |(a₁ : ℝ) / (d₁ : ℝ) - (a₂ : ℝ) / (d₂ : ℝ)| := by
    have heq : (a₁ : ℝ) / (d₁ : ℝ) - (a₂ : ℝ) / (d₂ : ℝ) =
        ((a₁ : ℝ) * (d₂ : ℝ) - (a₂ : ℝ) * (d₁ : ℝ)) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
      field_simp
    rw [heq, abs_div, abs_of_pos (mul_pos hd₁R hd₂R)]
    exact div_le_div_of_nonneg_right hdiff_ge_one (mul_pos hd₁R hd₂R).le
  have hcenter_le : |(a₁ : ℝ) / (d₁ : ℝ) - (a₂ : ℝ) / (d₂ : ℝ)| ≤ arcRad d₁ + arcRad d₂ := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hrad1 : arcRad d₁ ≤ (105 : ℝ) / (H : ℝ) := arcRad_le_top hd₁_pos
  have hrad2 : arcRad d₂ ≤ (105 : ℝ) / (H : ℝ) := arcRad_le_top hd₂_pos
  have hprod_le : (d₁ : ℝ) * (d₂ : ℝ) ≤ 105 * 105 := by
    have h1le : (d₁ : ℝ) ≤ 105 := by exact_mod_cast hd₁_le
    have h2le : (d₂ : ℝ) ≤ 105 := by exact_mod_cast hd₂_le
    nlinarith
  have hlow : (1 : ℝ) / (105 * 105) ≤ 1 / ((d₁ : ℝ) * (d₂ : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hd₁R hd₂R) hprod_le
  have hdiv_le : (210 : ℝ) / (H : ℝ) ≤ 210 / (10 ^ 8 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) H_ge_1e8
  have hstep : (1 : ℝ) / (105 * 105) ≤ 210 / (H : ℝ) := by linarith
  have hcontra : (1 : ℝ) / (105 * 105) ≤ 210 / (10 ^ 8 : ℝ) := hstep.trans hdiv_le
  norm_num at hcontra

private lemma arcSet_pairwiseDisjoint (B : ℕ) (hB : B ≤ 105) :
    (arcPairsB B : Set (ℕ × ℕ)).PairwiseDisjoint arcSet := by
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Finset.mem_coe, mem_arcPairsB_iff] at hp₁ hp₂
  rw [Function.onFun, Set.disjoint_left]
  intro t ht₁ ht₂
  have hne' : (p₁.1, p₁.2) ≠ (p₂.1, p₂.2) := by
    intro heq
    exact hne (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
  exact arcSet_disjoint_arith
    (Finset.mem_Icc.mp hp₁.1).1 (Finset.mem_Icc.mp hp₂.1).1
    ((Finset.mem_Icc.mp hp₁.1).2.trans hB) ((Finset.mem_Icc.mp hp₂.1).2.trans hB)
    (cross_ne_of_coprime_ne (Finset.mem_Icc.mp hp₁.1).1 hp₁.2.2 hp₂.2.2 hne')
    ht₁.2 ht₂.2

private lemma filter_Icc_eq_unitsBelow {d : ℕ} (hd : 2 ≤ d) :
    (Finset.Icc 0 d).filter (fun a => a.Coprime d) = unitsBelow d := by
  ext a
  simp only [unitsBelow, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, had⟩, hcop⟩
    have hne : a ≠ d := by
      intro heq
      rw [heq] at hcop
      have h1 : d = 1 := by simpa [Nat.Coprime] using hcop
      omega
    exact ⟨by omega, hcop⟩
  · rintro ⟨ha, hcop⟩
    exact ⟨⟨Nat.zero_le a, by omega⟩, hcop⟩

private lemma arcSet_eq_Icc_of_ge_two {d a : ℕ} (hd : 2 ≤ d) (ha : a ∈ unitsBelow d) :
    arcSet (d, a) = Set.Icc ((a : ℝ) / (d : ℝ) - arcRad d) ((a : ℝ) / (d : ℝ) + arcRad d) := by
  have ha' := Finset.mem_filter.mp ha
  have ha_lt : a < d := Finset.mem_range.mp ha'.1
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    have h1 : d = 1 := by simpa [Nat.Coprime] using ha'.2
    omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hH_ge : (10 ^ 8 : ℝ) ≤ (H : ℝ) := H_ge_1e8
  have hsub : Set.Icc ((a : ℝ) / (d : ℝ) - arcRad d) ((a : ℝ) / (d : ℝ) + arcRad d) ⊆
      Set.Icc (0 : ℝ) 1 := by
    intro t ht
    have hlo : 0 ≤ (a : ℝ) / (d : ℝ) - arcRad d := by
      unfold arcRad
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      have haH : (105 : ℝ) ≤ (a : ℝ) * (H : ℝ) := by nlinarith
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) hdR]
      nlinarith
    have hhi : (a : ℝ) / (d : ℝ) + arcRad d ≤ 1 := by
      unfold arcRad
      have ha_le : (a : ℝ) ≤ (d : ℝ) - 1 := by
        have hR : (a : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast ha_lt
        linarith
      have h1 : (a : ℝ) / (d : ℝ) + (105 : ℝ) / ((d : ℝ) * (H : ℝ)) =
          ((a : ℝ) * (H : ℝ) + 105) / ((d : ℝ) * (H : ℝ)) := by
        field_simp [ne_of_gt hdR, ne_of_gt H_pos]
      rw [h1, div_le_one (by positivity)]
      nlinarith
    exact ⟨le_trans hlo ht.1, le_trans ht.2 hhi⟩
  exact Set.inter_eq_right.mpr hsub

private lemma setIntegral_Icc_eq_interval {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Icc a b, f t = ∫ t in a..b, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private lemma arc_integral_eq_sum_periodic {F : ℝ → ℂ} (hF_cont : Continuous F)
    (hF_per : ∀ t : ℝ, F (t + 1) = F t) :
    ∫ t in arcs 105, F t =
      ∑ d ∈ Finset.Icc 1 105, ∑ a ∈ unitsBelow d,
        ∫ β in (-arcRad d)..(arcRad d), F ((a : ℝ) / (d : ℝ) + β) := by
  rw [arcs_105_eq_biUnion]
  have hbi_int :
      ∫ t in ⋃ p ∈ arcPairsB 105, arcSet p, F t = ∑ p ∈ arcPairsB 105, ∫ t in arcSet p, F t :=
    MeasureTheory.integral_biUnion_finset (arcPairsB 105)
      (fun p _ => measurableSet_Icc.inter measurableSet_Icc)
      (arcSet_pairwiseDisjoint 105 le_rfl)
      (fun p _ => hF_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.inter_right isClosed_Icc))
  rw [hbi_int]
  have hsplit_pairs :
      ∑ p ∈ arcPairsB 105, ∫ t in arcSet p, F t =
        ((∫ t in arcSet (1, 0), F t) + (∫ t in arcSet (1, 1), F t)) +
          ∑ d ∈ Finset.Icc 2 105, ∑ a ∈ unitsBelow d, ∫ t in arcSet (d, a), F t := by
    have hdisj_d : ∀ d₁ ∈ Finset.Icc 1 105, ∀ d₂ ∈ Finset.Icc 1 105, d₁ ≠ d₂ →
        Disjoint
          (((Finset.Icc 0 d₁).filter (fun a => a.Coprime d₁)).image (fun a => (d₁, a)))
          (((Finset.Icc 0 d₂).filter (fun a => a.Coprime d₂)).image (fun a => (d₂, a))) := by
      intro d₁ _ d₂ _ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp hp2
      exact hne (congrArg Prod.fst h2).symm
    have hbi : ∑ p ∈ arcPairsB 105, ∫ t in arcSet p, F t =
        ∑ d ∈ Finset.Icc 1 105,
          ∑ a ∈ (Finset.Icc 0 d).filter (fun a => a.Coprime d), ∫ t in arcSet (d, a), F t := by
      unfold arcPairsB
      rw [Finset.sum_biUnion hdisj_d]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_image]
      intro a₁ _ a₂ _ heq
      exact congrArg Prod.snd heq
    rw [hbi]
    have hIcc_split : Finset.Icc 1 105 = insert 1 (Finset.Icc 2 105) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 105 := by simp
    rw [hIcc_split, Finset.sum_insert h1_not]
    refine congrArg₂ (· + ·) ?_ ?_
    · have h1_filt : (Finset.Icc 0 1).filter (fun a => a.Coprime 1) = {0, 1} := by decide
      rw [h1_filt, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [filter_Icc_eq_unitsBelow (Finset.mem_Icc.mp hd).1]
  rw [hsplit_pairs]
  have hd1_term :
      (∫ t in arcSet (1, 0), F t) + (∫ t in arcSet (1, 1), F t) =
        ∑ a ∈ unitsBelow 1, ∫ β in (-arcRad 1)..(arcRad 1), F ((a : ℝ) / (1 : ℕ) + β) := by
    have hu1 : unitsBelow 1 = {0} := by decide
    rw [hu1, Finset.sum_singleton]
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add]
    have hr_pos : 0 < arcRad 1 := arcRad_pos zero_lt_one
    have hr_le : arcRad 1 ≤ 1 := (arcRad_le_half le_rfl).trans (by norm_num)
    have hset0 : arcSet (1, 0) = Set.Icc 0 (arcRad 1) := by
      ext t
      simp only [arcSet, Nat.cast_zero, Nat.cast_one, zero_div, zero_sub, zero_add,
        Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h0, _⟩, ⟨_, hhi⟩⟩; exact ⟨h0, hhi⟩
      · rintro ⟨h0, hhi⟩; exact ⟨⟨h0, hhi.trans hr_le⟩, ⟨by linarith, hhi⟩⟩
    have hset1 : arcSet (1, 1) = Set.Icc (1 - arcRad 1) 1 := by
      ext t
      simp only [arcSet, Nat.cast_one, div_one, Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, h1⟩, ⟨hlo, _⟩⟩; exact ⟨hlo, h1⟩
      · rintro ⟨hlo, h1⟩; exact ⟨⟨by linarith, h1⟩, ⟨hlo, by linarith⟩⟩
    rw [hset0, hset1, setIntegral_Icc_eq_interval hr_pos.le,
      setIntegral_Icc_eq_interval (by linarith : 1 - arcRad 1 ≤ 1)]
    have hshift : (∫ t in (1 - arcRad 1)..1, F t) = ∫ β in (-arcRad 1)..0, F β := by
      have h1 : (∫ β in (-arcRad 1)..0, F (β + 1)) = ∫ t in (-arcRad 1 + 1)..(0 + 1), F t :=
        intervalIntegral.integral_comp_add_right F (1 : ℝ)
      have hper : (fun β : ℝ => F (β + 1)) = F := funext hF_per
      rw [hper, show -arcRad 1 + 1 = 1 - arcRad 1 by ring, zero_add] at h1
      exact h1.symm
    rw [hshift, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)
  have hd_ge2 :
      ∀ d ∈ Finset.Icc 2 105, ∀ a ∈ unitsBelow d,
        (∫ t in arcSet (d, a), F t) =
          ∫ β in (-arcRad d)..(arcRad d), F ((a : ℝ) / (d : ℝ) + β) := by
    intro d hd a ha
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hr_pos : 0 < arcRad d := arcRad_pos (by omega)
    rw [arcSet_eq_Icc_of_ge_two hd2 ha, setIntegral_Icc_eq_interval (by linarith)]
    have h := intervalIntegral.integral_comp_add_left F ((a : ℝ) / (d : ℝ))
      (a := -arcRad d) (b := arcRad d)
    rw [sub_eq_add_neg]
    exact h.symm
  have hIcc_split : Finset.Icc 1 105 = insert 1 (Finset.Icc 2 105) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 105), hd1_term]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun a ha => hd_ge2 d hd a ha

private lemma decomp_gen (W₁ W₂ : Finset ℕ) (n : ℕ) :
    (∑ d ∈ Finset.Icc 1 105, ∑ a ∈ unitsBelow d,
      ∫ β in (-arcRad d)..(arcRad d),
        S W₁ ((a : ℝ) / (d : ℝ) + β) * S W₂ ((a : ℝ) / (d : ℝ) + β) *
          e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) =
    (∑ d ∈ Finset.Icc 1 105,
      coefficient d n * (∫ β in (-arcRad d)..(arcRad d), V W₁ β * V W₂ β * e (-(n : ℝ) * β))) +
    (∑ d ∈ Finset.Icc 1 105, ∑ a ∈ unitsBelow d,
      ∫ β in (-arcRad d)..(arcRad d),
        (modelW W₁ d β * errW W₂ d a β + errW W₁ d a β * modelW W₂ d β +
          errW W₁ d a β * errW W₂ d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hinner :
      ∑ a ∈ unitsBelow d,
        ∫ β in (-arcRad d)..(arcRad d),
          S W₁ ((a : ℝ) / (d : ℝ) + β) * S W₂ ((a : ℝ) / (d : ℝ) + β) *
            e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β)) =
      (∑ a ∈ unitsBelow d,
        ∫ β in (-arcRad d)..(arcRad d),
          modelW W₁ d β * modelW W₂ d β * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) +
      (∑ a ∈ unitsBelow d,
        ∫ β in (-arcRad d)..(arcRad d),
          (modelW W₁ d β * errW W₂ d a β + errW W₁ d a β * modelW W₂ d β +
            errW W₁ d a β * errW W₂ d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcont_mI := continuous_modelW W₁ d
    have hcont_mJ := continuous_modelW W₂ d
    have hcont_eI := continuous_errW W₁ d a
    have hcont_eJ := continuous_errW W₂ d a
    have hcont_ph : Continuous (fun β => e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) := by
      unfold e; fun_prop
    have h1 : IntervalIntegrable (fun β => modelW W₁ d β * modelW W₂ d β *
        e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) volume (-arcRad d) (arcRad d) :=
      ((hcont_mI.mul hcont_mJ).mul hcont_ph).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun β => (modelW W₁ d β * errW W₂ d a β +
        errW W₁ d a β * modelW W₂ d β + errW W₁ d a β * errW W₂ d a β) *
        e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) volume (-arcRad d) (arcRad d) :=
      ((((hcont_mI.mul hcont_eJ).add (hcont_eI.mul hcont_mJ)).add (hcont_eI.mul hcont_eJ)).mul
        hcont_ph).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun β _ => ?_
    dsimp only [errW]
    ring
  rw [hinner]
  refine congrArg₂ (· + ·) ?_ rfl
  have hpull : ∀ a ∈ unitsBelow d,
      (∫ β in (-arcRad d)..(arcRad d),
        modelW W₁ d β * modelW W₂ d β * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))) =
      ((ram d 1 / (d.totient : ℂ)) ^ 2 * e (-((n : ℝ) * (a : ℝ) / (d : ℝ)))) *
        (∫ β in (-arcRad d)..(arcRad d), V W₁ β * V W₂ β * e (-(n : ℝ) * β)) := by
    intro a _
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ => ?_
    have hexp : e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β)) =
        e (-((n : ℝ) * (a : ℝ) / (d : ℝ))) * e (-(n : ℝ) * β) := by
      rw [← e_add]
      congr 1
      ring
    rw [hexp]
    dsimp only [modelW]
    ring
  rw [Finset.sum_congr rfl hpull, ← Finset.sum_mul, ← Finset.mul_sum]
  refine congrArg₂ (· * ·) ?_ rfl
  unfold coefficient ram
  rw [map_sum]
  refine congrArg₂ (· * ·) rfl ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (star_e _).symm

noncomputable def arcErrorTerm (n : ℕ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 105, ∑ a ∈ unitsBelow d,
    ∫ β in (-arcRad d)..(arcRad d),
      (modelW I d β * errW J d a β + errW I d a β * modelW J d β +
        errW I d a β * errW J d a β) * e (-(n : ℝ) * ((a : ℝ) / (d : ℝ) + β))

theorem coeff_arcs_decomp (n : ℕ) :
    coeff (arcs 105) n =
      (∑ d ∈ Finset.Icc 1 105,
        coefficient d n * (∫ β in (-arcRad d)..(arcRad d), V I β * V J β * e (-(n : ℝ) * β))).re +
      (arcErrorTerm n).re := by
  unfold coeff arcErrorTerm
  have hF_cont : Continuous (fun t => S I t * S J t * e (-(n : ℝ) * t)) :=
    ((continuous_S I).mul (continuous_S J)).mul (continuous_e_mul (-(n : ℝ)))
  rw [arc_integral_eq_sum_periodic hF_cont (integrand_add_one n), decomp_gen I J n, Complex.add_re]

end Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux
