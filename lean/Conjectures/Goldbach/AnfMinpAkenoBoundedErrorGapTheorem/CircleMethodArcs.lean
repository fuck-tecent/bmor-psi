import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.TwistedExpSumInter

open Finset BigOperators MeasureTheory TZPS MaynardExpCluster

namespace AkenoGap

/-!
Circle-method integral representation `R_eq_integral`, major/minor arc geometry on
`Ioc (Q/N) (1 + Q/N)`, Euler-product series bounds for intermediate squarefree arcs,
and modular `M0` / `M1` / `Minor` integral estimates.
-/

/-! ### Part 1: Integral representation `R_eq_integral` -/

lemma R_eq_integral (D R M n : ℕ) (hn1 : 2 * M ≤ n) (hn2 : n < 4 * M) (Δ : ℝ) :
    (∫ α in Set.Ioc Δ (Δ + 1),
      F_wSigned D R M α * S_theta (7 * M) α * ee (-((2 * n : ℕ) : ℝ) * α)) =
    ((∑ m ∈ Finset.Icc M (2 * M), wSigned D R M m * thetaPrime (2 * n - m) : ℝ) : ℂ) := by
  have hrew : (fun α : ℝ => F_wSigned D R M α * S_theta (7 * M) α * ee (-((2 * n : ℕ) : ℝ) * α)) =
      fun α : ℝ => ∑ m ∈ Finset.Icc M (2 * M), ∑ q ∈ Finset.Icc 1 (7 * M),
        ((wSigned D R M m * thetaPrime q : ℝ) : ℂ) *
          ee ((((m : ℤ) + (q : ℤ) - (2 * n : ℤ) : ℤ) : ℝ) * α) := by
    funext α
    unfold F_wSigned F_wSignedOf S_theta
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hee : ee ((m : ℝ) * α) * ee ((q : ℝ) * α) * ee (-((2 * n : ℕ) : ℝ) * α) =
        ee ((((m : ℤ) + (q : ℤ) - (2 * n : ℤ) : ℤ) : ℝ) * α) := by
      rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
    calc ((wSignedOf akenoK akenoH D R M m : ℂ) * ee ((m : ℝ) * α)) *
            ((thetaPrime q : ℂ) * ee ((q : ℝ) * α)) * ee (-((2 * n : ℕ) : ℝ) * α)
        = ((wSigned D R M m * thetaPrime q : ℝ) : ℂ) *
            (ee ((m : ℝ) * α) * ee ((q : ℝ) * α) * ee (-((2 * n : ℕ) : ℝ) * α)) := by
          unfold wSigned; push_cast; ring
      _ = _ := by rw [hee]
  have hint_t : ∀ m q : ℕ, IntegrableOn (fun α : ℝ => ((wSigned D R M m * thetaPrime q : ℝ) : ℂ) *
        ee ((((m : ℤ) + (q : ℤ) - (2 * n : ℤ) : ℤ) : ℝ) * α)) (Set.Ioc Δ (Δ + 1)) volume := fun m q =>
    (continuous_const.mul (ee_continuous.comp (continuous_const.mul continuous_id))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [hrew, integral_finsetSum _ fun m _ => integrable_finsetSum _ fun q _ => hint_t m q, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmI := mem_Icc.mp hm
  rw [integral_finsetSum _ fun q _ => hint_t m q]
  have hq_mem : 2 * n - m ∈ Finset.Icc 1 (7 * M) := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (2 * n - m)]
  · rw [integral_const_mul, integral_ee_int_shift]
    have hz : (m : ℤ) + ((2 * n - m : ℕ) : ℤ) - (2 * n : ℤ) = 0 := by omega
    simp [hz]
  · intro q _ hne
    rw [integral_const_mul, integral_ee_int_shift]
    have hnz : (m : ℤ) + (q : ℤ) - (2 * n : ℤ) ≠ 0 := by omega
    simp [hnz]
  · intro h; exact absurd hq_mem h

/-! ### Part 2: Major/minor arc index sets, disjointness, shift, and splitting -/

def majorIdx (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).filter (fun ra => ra.2 ≤ ra.1 ∧ Nat.Coprime ra.2 ra.1)

def idxM0 (D Q : ℕ) : Finset (ℕ × ℕ) :=
  (majorIdx Q).filter (fun ra => ra.1 ∣ TZPS.primorial D)

def idxM1 (D Q : ℕ) : Finset (ℕ × ℕ) :=
  (majorIdx Q).filter (fun ra => Squarefree ra.1 ∧ ¬ ra.1 ∣ TZPS.primorial D)

def idxMnsqf (Q : ℕ) : Finset (ℕ × ℕ) :=
  (majorIdx Q).filter (fun ra => ¬ Squarefree ra.1)

noncomputable def minorSet (N Q : ℕ) : Set ℝ :=
  Set.Ioc ((Q : ℝ) / (N : ℝ)) (1 + (Q : ℝ) / (N : ℝ)) \
    ⋃ ra ∈ majorIdx Q, majorArc N Q ra.1 ra.2

lemma mem_majorIdx_iff {Q : ℕ} {ra : ℕ × ℕ} :
    ra ∈ majorIdx Q ↔ 1 ≤ ra.1 ∧ ra.1 ≤ Q ∧ 1 ≤ ra.2 ∧ ra.2 ≤ ra.1 ∧ Nat.Coprime ra.2 ra.1 := by
  unfold majorIdx
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, _⟩⟩, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4.trans h2⟩⟩, h4, h5⟩

lemma majorArc_halfwidth_le_half {N Q r : ℕ} (hQ : 1 ≤ Q) (hQN : 2 * Q * Q < N) (hr : 1 ≤ r) :
    (Q : ℝ) / ((r : ℝ) * (N : ℝ)) ≤ 1 / 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by nlinarith)
  rw [div_le_div_iff₀ (mul_pos hr_pos hN_pos) (by norm_num)]
  have h2Q : 2 * Q ≤ r * N := by nlinarith
  have h2QR : (2 : ℝ) * (Q : ℝ) ≤ (r : ℝ) * (N : ℝ) := by exact_mod_cast h2Q
  linarith

lemma majorArc_subset_Ioc {N Q : ℕ} (hQ : 1 ≤ Q) (hQN : 2 * Q * Q < N) {ra : ℕ × ℕ} (hra : ra ∈ majorIdx Q) :
    majorArc N Q ra.1 ra.2 ⊆ Set.Ioc ((Q : ℝ) / (N : ℝ)) (1 + (Q : ℝ) / (N : ℝ)) := by
  obtain ⟨hr1, hrQ, ha1, har, _⟩ := mem_majorIdx_iff.mp hra
  intro α hα
  unfold majorArc at hα
  rw [Set.mem_Icc] at hα
  have hr_pos : (0 : ℝ) < (ra.1 : ℝ) := by exact_mod_cast hr1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by nlinarith)
  constructor
  · have ha_ge : (1 : ℝ) / (ra.1 : ℝ) ≤ (ra.2 : ℝ) / (ra.1 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ha1) hr_pos.le
    have hgap : (Q : ℝ) / (N : ℝ) + (Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)) < 1 / (ra.1 : ℝ) := by
      have hcomb : (Q : ℝ) / (N : ℝ) + (Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)) =
          ((Q : ℝ) * ((ra.1 : ℝ) + 1)) / ((ra.1 : ℝ) * (N : ℝ)) := by
        field_simp [hr_pos.ne', hN_pos.ne']
      rw [hcomb, div_lt_div_iff₀ (mul_pos hr_pos hN_pos) hr_pos]
      have hnat : Q * (ra.1 + 1) < N := by nlinarith
      have hR : (Q : ℝ) * ((ra.1 : ℝ) + 1) < (N : ℝ) := by exact_mod_cast hnat
      nlinarith [hr_pos]
    linarith [hα.1]
  · have ha_le : (ra.2 : ℝ) / (ra.1 : ℝ) ≤ 1 := by
      rw [div_le_one hr_pos]; exact_mod_cast har
    have hq_le : (Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)) ≤ (Q : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hr_pos hN_pos) hN_pos]
      have hr1R : (1 : ℝ) ≤ (ra.1 : ℝ) := by exact_mod_cast hr1
      have hQNp : 0 ≤ (Q : ℝ) * (N : ℝ) := by positivity
      nlinarith
    linarith [hα.2]

lemma majorArc_pairwiseDisjoint {N Q : ℕ} (hQ : 1 ≤ Q) (hQN : 2 * Q * Q < N) :
    Set.PairwiseDisjoint (majorIdx Q : Set (ℕ × ℕ)) (fun ra => majorArc N Q ra.1 ra.2) := by
  intro ra1 hra1 ra2 hra2 hne
  rw [Function.onFun, Set.disjoint_left]
  intro α h1 h2
  rw [mem_majorArc_iff] at h1 h2
  obtain ⟨hr1, hr1Q, ha1, ha1r, hcop1⟩ := mem_majorIdx_iff.mp hra1
  obtain ⟨hr2, hr2Q, ha2, ha2r, hcop2⟩ := mem_majorIdx_iff.mp hra2
  have hneq_cross : (ra1.2 : ℤ) * (ra2.1 : ℤ) ≠ (ra2.2 : ℤ) * (ra1.1 : ℤ) := by
    intro heq
    have hnat : ra1.2 * ra2.1 = ra2.2 * ra1.1 := by exact_mod_cast heq
    have hd1 : ra1.1 ∣ ra2.1 := hcop1.symm.dvd_of_dvd_mul_left ⟨ra2.2, by linarith⟩
    have hd2 : ra2.1 ∣ ra1.1 := hcop2.symm.dvd_of_dvd_mul_left ⟨ra1.2, by linarith⟩
    have hr_eq : ra1.1 = ra2.1 := Nat.dvd_antisymm hd1 hd2
    have ha_eq : ra1.2 = ra2.2 := Nat.mul_right_cancel (by omega : 0 < ra2.1) (hr_eq ▸ hnat)
    exact hne (Prod.ext hr_eq ha_eq)
  have hdist_ge : (1 : ℝ) / ((ra1.1 : ℝ) * (ra2.1 : ℝ)) ≤
      |(ra1.2 : ℝ) / (ra1.1 : ℝ) - (ra2.2 : ℝ) / (ra2.1 : ℝ)| := by
    have hr1p : (0 : ℝ) < (ra1.1 : ℝ) := by exact_mod_cast hr1
    have hr2p : (0 : ℝ) < (ra2.1 : ℝ) := by exact_mod_cast hr2
    have hsub : (ra1.2 : ℝ) / (ra1.1 : ℝ) - (ra2.2 : ℝ) / (ra2.1 : ℝ) =
        (((ra1.2 : ℤ) * (ra2.1 : ℤ) - (ra2.2 : ℤ) * (ra1.1 : ℤ) : ℤ) : ℝ) / ((ra1.1 : ℝ) * (ra2.1 : ℝ)) := by
      push_cast; field_simp [hr1p.ne', hr2p.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hr1p hr2p)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hr1p hr2p).le
    have h1 : (1 : ℤ) ≤ |(ra1.2 : ℤ) * (ra2.1 : ℤ) - (ra2.2 : ℤ) * (ra1.1 : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hneq_cross)
    exact_mod_cast h1
  have htri : |(ra1.2 : ℝ) / (ra1.1 : ℝ) - (ra2.2 : ℝ) / (ra2.1 : ℝ)| ≤
      (Q : ℝ) / ((ra1.1 : ℝ) * (N : ℝ)) + (Q : ℝ) / ((ra2.1 : ℝ) * (N : ℝ)) := by
    have h := abs_sub_le ((ra1.2 : ℝ) / (ra1.1 : ℝ)) α ((ra2.2 : ℝ) / (ra2.1 : ℝ))
    rw [abs_sub_comm ((ra1.2 : ℝ) / (ra1.1 : ℝ)) α] at h
    linarith
  have hle := hdist_ge.trans htri
  have hr1p : (0 : ℝ) < (ra1.1 : ℝ) := by exact_mod_cast hr1
  have hr2p : (0 : ℝ) < (ra2.1 : ℝ) := by exact_mod_cast hr2
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by nlinarith)
  have hsum : (Q : ℝ) / ((ra1.1 : ℝ) * (N : ℝ)) + (Q : ℝ) / ((ra2.1 : ℝ) * (N : ℝ)) =
      ((Q : ℝ) * ((ra1.1 : ℝ) + (ra2.1 : ℝ))) / ((ra1.1 : ℝ) * (ra2.1 : ℝ) * (N : ℝ)) := by
    field_simp [hr1p.ne', hr2p.ne', hNp.ne']; ring
  rw [hsum, div_le_div_iff₀ (mul_pos hr1p hr2p) (mul_pos (mul_pos hr1p hr2p) hNp)] at hle
  have hN_le : (N : ℝ) ≤ (Q : ℝ) * ((ra1.1 : ℝ) + (ra2.1 : ℝ)) := by
    have hprod_p : 0 < (ra1.1 : ℝ) * (ra2.1 : ℝ) := mul_pos hr1p hr2p
    nlinarith
  have hN_gt : (Q : ℝ) * ((ra1.1 : ℝ) + (ra2.1 : ℝ)) < (N : ℝ) := by
    have hnat : Q * (ra1.1 + ra2.1) < N := by nlinarith
    exact_mod_cast hnat
  linarith

lemma measurableSet_minorSet (N Q : ℕ) : MeasurableSet (minorSet N Q) := by
  unfold minorSet
  refine measurableSet_Ioc.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc)

lemma setIntegral_Ioc_major_minor_split {D N Q : ℕ} (hQ : 1 ≤ Q) (hQN : 2 * Q * Q < N)
    {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ α in Set.Ioc ((Q : ℝ) / (N : ℝ)) (1 + (Q : ℝ) / (N : ℝ)), g α) =
      (∑ ra ∈ idxM0 D Q, ∫ α in majorArc N Q ra.1 ra.2, g α) +
      (∑ ra ∈ idxM1 D Q, ∫ α in majorArc N Q ra.1 ra.2, g α) +
      (∑ ra ∈ idxMnsqf Q, ∫ α in majorArc N Q ra.1 ra.2, g α) +
      (∫ α in minorSet N Q, g α) := by
  set I := Set.Ioc ((Q : ℝ) / (N : ℝ)) (1 + (Q : ℝ) / (N : ℝ))
  set U := ⋃ ra ∈ majorIdx Q, majorArc N Q ra.1 ra.2
  have hU_sub : U ⊆ I := Set.iUnion₂_subset fun ra hra => majorArc_subset_Ioc hQ hQN hra
  have hI_int : IntegrableOn g I volume := hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hU_int : IntegrableOn g U volume := hI_int.mono_set hU_sub
  have hm_int : IntegrableOn g (minorSet N Q) volume := hI_int.mono_set Set.diff_subset
  have hsplit : I = U ∪ minorSet N Q := (Set.union_diff_cancel hU_sub).symm
  have hdisj_Um : Disjoint U (minorSet N Q) := disjoint_sdiff_self_right
  have h1 : (∫ α in I, g α) = (∫ α in U, g α) + ∫ α in minorSet N Q, g α := by
    conv_lhs => rw [hsplit]
    exact setIntegral_union hdisj_Um (measurableSet_minorSet N Q) hU_int hm_int
  have h2 : (∫ α in U, g α) = ∑ ra ∈ majorIdx Q, ∫ α in majorArc N Q ra.1 ra.2, g α :=
    MeasureTheory.integral_biUnion_finset (majorIdx Q) (fun _ _ => measurableSet_Icc)
      (majorArc_pairwiseDisjoint hQ hQN) fun ra hra => hI_int.mono_set (majorArc_subset_Ioc hQ hQN hra)
  have hdisj01 : Disjoint (idxM0 D Q) (idxM1 D Q) := by
    rw [Finset.disjoint_left]; intro ra h0 h1
    exact (mem_filter.mp h1).2.2 (mem_filter.mp h0).2
  have hdisj01_n : Disjoint (idxM0 D Q ∪ idxM1 D Q) (idxMnsqf Q) := by
    rw [Finset.disjoint_left]; intro ra h01 hn
    have hnsqf : ¬ Squarefree ra.1 := (mem_filter.mp hn).2
    rcases mem_union.mp h01 with h0 | h1
    · exact hnsqf (squarefree_of_dvd (primorial_squarefree D) (mem_filter.mp h0).2)
    · exact hnsqf (mem_filter.mp h1).2.1
  have hunion_idx : majorIdx Q = (idxM0 D Q ∪ idxM1 D Q) ∪ idxMnsqf Q := by
    ext ra; simp only [idxM0, idxM1, idxMnsqf, mem_union, mem_filter]
    constructor
    · intro hra
      by_cases hsq : Squarefree ra.1
      · by_cases hd : ra.1 ∣ TZPS.primorial D
        · exact Or.inl (Or.inl ⟨hra, hd⟩)
        · exact Or.inl (Or.inr ⟨hra, hsq, hd⟩)
      · exact Or.inr ⟨hra, hsq⟩
    · rintro ((⟨hra, _⟩ | ⟨hra, _⟩) | ⟨hra, _⟩) <;> exact hra
  rw [h1, h2, hunion_idx, Finset.sum_union hdisj01_n, Finset.sum_union hdisj01]

lemma integral_majorArc_shift (N Q r a : ℕ) (f : ℝ → ℂ) :
    (∫ α in majorArc N Q r a, f α) =
      ∫ β in Set.Icc (-((Q : ℝ) / ((r : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((r : ℝ) * (N : ℝ))),
        f ((a : ℝ) / (r : ℝ) + β) := by
  set c : ℝ := (a : ℝ) / (r : ℝ)
  set δ : ℝ := (Q : ℝ) / ((r : ℝ) * (N : ℝ))
  have hδ : 0 ≤ δ := by positivity
  unfold majorArc
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : c - δ ≤ c + δ),
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
      intervalIntegral.integral_comp_add_left f c, sub_eq_add_neg]

lemma integral_majorArc_shift_real (N Q r a : ℕ) (f : ℝ → ℝ) :
    (∫ α in majorArc N Q r a, f α) =
      ∫ β in Set.Icc (-((Q : ℝ) / ((r : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((r : ℝ) * (N : ℝ))),
        f ((a : ℝ) / (r : ℝ) + β) := by
  set c : ℝ := (a : ℝ) / (r : ℝ)
  set δ : ℝ := (Q : ℝ) / ((r : ℝ) * (N : ℝ))
  have hδ : 0 ≤ δ := by positivity
  unfold majorArc
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : c - δ ≤ c + δ),
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
      intervalIntegral.integral_comp_add_left f c, sub_eq_add_neg]

/-! ### Part 3: Arithmetic series bounds for `M1` Bessel sum -/

lemma sum_divisors_inv_totient_primorial (D : ℕ) :
    (∑ rW ∈ (TZPS.primorial D).divisors, (1 : ℝ) / (rW.totient : ℝ)) =
      (TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ) := by
  classical
  have hind : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∑ d ∈ (∏ p ∈ S, p).divisors, (1 : ℝ) / (d.totient : ℝ)) =
        ((∏ p ∈ S, p : ℕ) : ℝ) / (((∏ p ∈ S, p).totient : ℕ) : ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert p S hpS ih =>
      intro hS
      have hpp := hS p (mem_insert_self p S)
      have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
      set m := ∏ r ∈ S, r
      have hcop : Nat.Coprime p m := Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hpp (hS' r hr)).mpr (fun heq => hpS (heq ▸ hr))
      rw [Finset.prod_insert hpS]
      have hdiv_eq : (p * m).divisors = m.divisors ∪ m.divisors.image (fun d => p * d) := by
        ext x; simp only [Nat.mem_divisors, mem_union, mem_image]
        have hm0 : m ≠ 0 := (Finset.prod_pos fun r hr => (hS' r hr).pos).ne'
        constructor
        · rintro ⟨hdvd, _⟩
          by_cases hpx : p ∣ x
          · obtain ⟨d, rfl⟩ := hpx
            have hdm : d ∣ m := (Nat.mul_dvd_mul_iff_left hpp.pos).mp hdvd
            exact Or.inr ⟨d, ⟨hdm, hm0⟩, rfl⟩
          · exact Or.inl ⟨(hpp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hdvd, hm0⟩
        · rintro (⟨hdm, _⟩ | ⟨d, ⟨hdm, _⟩, rfl⟩)
          · exact ⟨hdm.trans (dvd_mul_left m p), mul_ne_zero hpp.ne_zero hm0⟩
          · exact ⟨Nat.mul_dvd_mul_left p hdm, mul_ne_zero hpp.ne_zero hm0⟩
      have hdisj : Disjoint m.divisors (m.divisors.image (fun d => p * d)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨d, _, rfl⟩ := mem_image.mp hx2
        have hpm : p ∣ m := (dvd_mul_right p d).trans (Nat.dvd_of_mem_divisors hx1)
        exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm)
      have hinj : Set.InjOn (fun d => p * d) (m.divisors : Set ℕ) := fun _ _ _ _ h => Nat.mul_left_cancel hpp.pos h
      rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hscaled : (∑ d ∈ m.divisors, (1 : ℝ) / ((p * d).totient : ℝ)) =
          (1 / ((p - 1 : ℕ) : ℝ)) * ∑ d ∈ m.divisors, (1 : ℝ) / (d.totient : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hcop_pd : Nat.Coprime p d := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
        rw [Nat.totient_mul hcop_pd, Nat.totient_prime hpp]
        push_cast; ring
      rw [hscaled, ih hS', Nat.totient_mul hcop, Nat.totient_prime hpp]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        linarith
      have hm_tot_ne : (m.totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Finset.prod_pos fun r hr => (hS' r hr).pos)).ne'
      push_cast; rw [hp1]; field_simp [hp1_ne, hm_tot_ne]; simp only [m, Nat.cast_prod]; ring
  have hprod : ∏ p ∈ (TZPS.primorial D).primeFactors, p = TZPS.primorial D :=
    Nat.prod_primeFactors_of_squarefree (primorial_squarefree D)
  have h := hind (TZPS.primorial D).primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  rwa [hprod] at h

lemma sum_sqf_coprime_euler_tail {D Q K : ℕ} (hK : 1 ≤ K) (hD10 : 10 ≤ D) (hDK : 100 * (K * K + 1) ≤ D) :
    (∑ q ∈ (Finset.Icc 2 Q).filter (fun q => Squarefree q ∧ Nat.Coprime q (TZPS.primorial D)),
        (1 / (q.totient : ℝ)) * (∏ p ∈ q.primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2) ≤
      3000 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2 := by
  classical
  set S_perp := (Finset.Icc 2 Q).filter (fun q => Squarefree q ∧ Nat.Coprime q (TZPS.primorial D))
  set P_Q := (Finset.Ioc D Q).filter Nat.Prime
  let w : ℕ → ℝ := fun p => (19 * (K : ℝ)) ^ 2 / (((p : ℝ) - 1) * ((p : ℝ) - 2) ^ 2)
  have hw_nn : ∀ p ∈ P_Q, 0 ≤ w p := fun p hp => by
    have hpD := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by omega)
    dsimp only [w]
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  have hterm_eq : ∀ q ∈ S_perp,
      (1 / (q.totient : ℝ)) * (∏ p ∈ q.primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2 =
      ∏ p ∈ q.primeFactors, w p := fun q hq => by
    have hq' := mem_filter.mp hq
    have hsq := hq'.2.1
    have htot : (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
      have h1 : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        have hind : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := fun T => by
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert p T hpT ih =>
            intro hT
            have hpp := hT p (mem_insert_self p T)
            have hT' : ∀ r ∈ T, r.Prime := fun r hr => hT r (mem_insert_of_mem hr)
            rw [Finset.prod_insert hpT, Finset.prod_insert hpT]
            have hcop : Nat.Coprime p (∏ r ∈ T, r) := Nat.Coprime.prod_right fun r hr =>
              (Nat.coprime_primes hpp (hT' r hr)).mpr (fun h => hpT (h ▸ hr))
            rw [Nat.totient_mul hcop, Nat.totient_prime hpp, ih hT']
        exact hind q.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
      rw [h1, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [htot, ← Finset.prod_pow, one_div_mul_eq_div, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    dsimp only [w]; rw [div_pow, div_div, mul_comm (((p : ℝ) - 2) ^ 2)]
  rw [Finset.sum_congr rfl hterm_eq]
  have hmaps : S_perp.image Nat.primeFactors ⊆ P_Q.powerset.erase ∅ := by
    intro T hT
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hT
    have hq' := mem_filter.mp hq
    have hqI := mem_Icc.mp hq'.1
    have hne : q.primeFactors ≠ ∅ := by
      intro hemp
      have hq1 : q = 1 := by rw [← Nat.prod_primeFactors_of_squarefree hq'.2.1, hemp, Finset.prod_empty]
      omega
    refine mem_erase.mpr ⟨hne, mem_powerset.mpr fun p hp => ?_⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_leQ : p ≤ Q := (Nat.le_of_dvd (by omega) hp_dvd).trans hqI.2
    have hp_gtD : D < p := by
      by_contra hle
      exact hpp.not_dvd_one (hq'.2.2.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd ((prime_dvd_primorial_iff hpp).mpr (by omega)))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_gtD, hp_leQ⟩, hpp⟩
  have hinj : Set.InjOn Nat.primeFactors (S_perp : Set ℕ) := fun q1 hq1 q2 hq2 heq => by
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hq1).2.1,
        ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hq2).2.1, heq]
  have hsum_le_powerset : (∑ q ∈ S_perp, ∏ p ∈ q.primeFactors, w p) ≤
      (∏ p ∈ P_Q, (1 + w p)) - 1 := by
    rw [← Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, w p) hinj]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hmaps
      (f := fun T => ∏ p ∈ T, w p)
      (fun T hT _ => Finset.prod_nonneg fun p hp => hw_nn p (mem_powerset.mp (mem_erase.mp hT).2 hp))
    have h2 : (∑ T ∈ P_Q.powerset.erase ∅, ∏ p ∈ T, w p) = (∑ T ∈ P_Q.powerset, ∏ p ∈ T, w p) - 1 := by
      have hadd := Finset.add_sum_erase P_Q.powerset (fun T => ∏ p ∈ T, w p) (Finset.empty_mem_powerset P_Q)
      simp only [Finset.prod_empty] at hadd
      linarith
    have h3 : (∑ T ∈ P_Q.powerset, ∏ p ∈ T, w p) = ∏ p ∈ P_Q, (1 + w p) := by
      rw [Finset.prod_one_add]
    linarith
  have hprod_le_exp : (∏ p ∈ P_Q, (1 + w p)) ≤ Real.exp (∑ p ∈ P_Q, w p) := by
    rw [Real.exp_sum]
    refine prod_le_prod_nonneg (fun p hp => by linarith [hw_nn p hp]) (fun p _ => ?_)
    linarith [Real.add_one_le_exp (w p)]
  -- Bound `∑ p ∈ P_Q, w p ≤ 361 * K^2 / (D - 3)^2` by telescoping `1 / ((n-3)*(n-2))`
  have hsum_w : (∑ p ∈ P_Q, w p) ≤ 361 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2 := by
    have hD3_pos : (0 : ℝ) < (D : ℝ) - 3 := by
      have : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
      linarith
    have hpt : ∀ p ∈ P_Q, w p ≤ (361 * (K : ℝ) ^ 2 / ((D : ℝ) - 3)) *
        (1 / ((p : ℝ) - 3) - 1 / ((p : ℝ) - 2)) := fun p hp => by
      have hpD := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have hpD1 : (D : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show D + 1 ≤ p by omega)
      have h1 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
      have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have h3 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have htel : 1 / ((p : ℝ) - 3) - 1 / ((p : ℝ) - 2) = 1 / (((p : ℝ) - 3) * ((p : ℝ) - 2)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [htel]
      dsimp only [w]
      have hnum : (19 * (K : ℝ)) ^ 2 = 361 * (K : ℝ) ^ 2 := by ring
      rw [hnum, div_mul_div_comm, mul_one]
      have hden : ((D : ℝ) - 3) * (((p : ℝ) - 3) * ((p : ℝ) - 2)) ≤ ((p : ℝ) - 1) * ((p : ℝ) - 2) ^ 2 := by
        have hstep1 : ((D : ℝ) - 3) * ((p : ℝ) - 3) ≤ ((p : ℝ) - 1) * ((p : ℝ) - 2) := by nlinarith
        have hstep2 := mul_le_mul_of_nonneg_right hstep1 h2.le
        linarith [show ((D : ℝ) - 3) * ((p : ℝ) - 3) * ((p : ℝ) - 2) = ((D : ℝ) - 3) * (((p : ℝ) - 3) * ((p : ℝ) - 2)) by ring,
          show ((p : ℝ) - 1) * ((p : ℝ) - 2) * ((p : ℝ) - 2) = ((p : ℝ) - 1) * ((p : ℝ) - 2) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hD3_pos (mul_pos h1 h2)) hden
    have hsub : P_Q ⊆ Finset.Icc (D + 1) Q := fun p hp => by
      have hpI := mem_Ioc.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨by omega, hpI.2⟩
    have htel_sum : (∑ n ∈ Finset.Icc (D + 1) Q, (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2))) ≤ 1 / ((D : ℝ) - 3) := by
      by_cases hDQ : D + 1 ≤ Q
      · have heq : ∀ N : ℕ, D + 1 ≤ N →
            (∑ n ∈ Finset.Icc (D + 1) N, (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2))) =
            1 / (((D + 1 : ℕ) : ℝ) - 3) - 1 / ((N : ℝ) - 2) := by
          intro N hDN
          induction N, hDN using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            have hset : Finset.Icc (D + 1) (m + 1) = insert (m + 1) (Finset.Icc (D + 1) m) := by
              ext k; simp only [mem_Icc, mem_insert]; omega
            have hnm : m + 1 ∉ Finset.Icc (D + 1) m := by simp
            rw [hset, Finset.sum_insert hnm, ih]
            push_cast; ring
        rw [heq Q hDQ]
        have hQ2_pos : (0 : ℝ) < (Q : ℝ) - 2 := by
          have : (D + 1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hDQ
          have : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
          linarith
        have h1 : 1 / (((D + 1 : ℕ) : ℝ) - 3) ≤ 1 / ((D : ℝ) - 3) := by
          apply one_div_le_one_div_of_le hD3_pos; push_cast; linarith
        have h2 : 0 ≤ 1 / ((Q : ℝ) - 2) := by positivity
        linarith
      · rw [Finset.Icc_eq_empty hDQ, Finset.sum_empty]; positivity
    calc (∑ p ∈ P_Q, w p)
        ≤ ∑ p ∈ P_Q, (361 * (K : ℝ) ^ 2 / ((D : ℝ) - 3)) * (1 / ((p : ℝ) - 3) - 1 / ((p : ℝ) - 2)) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ n ∈ Finset.Icc (D + 1) Q, (361 * (K : ℝ) ^ 2 / ((D : ℝ) - 3)) * (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
          have hnD : D + 1 ≤ n := (mem_Icc.mp hn).1
          have hn10 : (10 : ℝ) < (n : ℝ) := by exact_mod_cast (show 10 < n by omega)
          have hsub_nn : 0 ≤ 1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
          exact mul_nonneg (by positivity) hsub_nn
      _ = (361 * (K : ℝ) ^ 2 / ((D : ℝ) - 3)) * ∑ n ∈ Finset.Icc (D + 1) Q, (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (361 * (K : ℝ) ^ 2 / ((D : ℝ) - 3)) * (1 / ((D : ℝ) - 3)) :=
          mul_le_mul_of_nonneg_left htel_sum (by positivity)
      _ = 361 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2 := by rw [div_mul_div_comm, mul_one, ← sq]
  set x := ∑ p ∈ P_Q, w p
  have hx_nn : 0 ≤ x := Finset.sum_nonneg hw_nn
  have hx_le_half : x ≤ 1 / 2 := by
    refine hsum_w.trans ?_
    have hD3_pos : (0 : ℝ) < (D : ℝ) - 3 := by
      have : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
      linarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hD3_pos) (by norm_num)]
    have hDK_r : (100 : ℝ) * ((K : ℝ) * (K : ℝ) + 1) ≤ (D : ℝ) := by exact_mod_cast hDK
    have hK1_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hD3_ge : 90 * (K : ℝ) ≤ (D : ℝ) - 3 := by nlinarith
    have hsq : (90 * (K : ℝ)) ^ 2 ≤ ((D : ℝ) - 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hD3_ge 2
    nlinarith [sq_nonneg (K : ℝ)]
  have hexp_sub : Real.exp x - 1 ≤ 2 * x := by
    have h1mx_pos : 0 < 1 - x := by linarith
    have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    rw [Real.exp_neg] at hneg
    have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
      have := inv_anti₀ h1mx_pos hneg
      rwa [inv_inv] at this
    have hfrac : (1 - x)⁻¹ - 1 ≤ 2 * x := by
      rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ h1mx_pos]
      nlinarith [hx_nn, hx_le_half]
    linarith
  have hfinal : 2 * x ≤ 3000 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2 := by
    have hD3_pos : (0 : ℝ) < (D : ℝ) - 3 := by
      have : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
      linarith
    have hnn : 0 ≤ (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2 := by positivity
    linarith [hsum_w, show 361 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2 = 361 * ((K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2) by ring,
      show 3000 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2 = 3000 * ((K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2) by ring]
  linarith

/-! ### Part 4: Modular arc estimate lemmas (`arc_diff_bound`, `M0_main_approx`, `M1_main_L2_bound`, `Minor_L2_bound`) -/

lemma arc_diff_bound {δ C_F C_S E_F E_S : ℝ} {n : ℕ}
    (hδ : 0 ≤ δ) (hCF : 0 ≤ C_F) (hCS : 0 ≤ C_S) (hEF : 0 ≤ E_F) (hES : 0 ≤ E_S)
    {F S F0 S0 : ℝ → ℂ} (hFc : Continuous F) (hSc : Continuous S) (hF0c : Continuous F0) (hS0c : Continuous S0)
    (hFbd : ∀ β ∈ Set.Icc (-δ) δ, ‖F β‖ ≤ C_F)
    (hS0bd : ∀ β ∈ Set.Icc (-δ) δ, ‖S0 β‖ ≤ C_S)
    (hFdiff : ∀ β ∈ Set.Icc (-δ) δ, ‖F β - F0 β‖ ≤ E_F)
    (hSdiff : ∀ β ∈ Set.Icc (-δ) δ, ‖S β - S0 β‖ ≤ E_S) :
    ‖∫ β in Set.Icc (-δ) δ, (F β * S β - F0 β * S0 β) * ee (-((2 * n : ℕ) : ℝ) * β)‖ ≤
      (2 * δ) * (C_F * E_S + C_S * E_F) := by
  have hint_c : IntegrableOn (fun _ : ℝ => C_F * E_S + C_S * E_F) (Set.Icc (-δ) δ) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h1 : ‖∫ β in Set.Icc (-δ) δ, (F β * S β - F0 β * S0 β) * ee (-((2 * n : ℕ) : ℝ) * β)‖ ≤
      ∫ _β in Set.Icc (-δ) δ, (C_F * E_S + C_S * E_F) := by
    refine norm_integral_le_of_norm_le hint_c ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with β hβ
    rw [norm_mul, norm_ee, mul_one]
    have hsplit : F β * S β - F0 β * S0 β = F β * (S β - S0 β) + (F β - F0 β) * S0 β := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have ha := mul_le_mul (hFbd β hβ) (hSdiff β hβ) (norm_nonneg _) hCF
    have hb := mul_le_mul (hFdiff β hβ) (hS0bd β hβ) (norm_nonneg _) hEF
    linarith
  refine h1.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : -δ ≤ δ)]
  ring

lemma M0_main_approx {D R M Q n : ℕ}
    (hM1 : 1 ≤ M) (hQ : 1 ≤ Q) (hWQ : TZPS.primorial D ≤ Q) (hQN : 2 * Q * Q < 7 * M)
    (hn1 : 2 * M ≤ n) (hn2 : n < 4 * M) :
    let W := TZPS.primorial D
    let kap := akenoKappa W R M
    ‖(∑ ra ∈ idxM0 D Q,
        ∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * ((7 * M : ℕ) : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * ((7 * M : ℕ) : ℝ))),
          ((∑ v ∈ VSet D, ee (((ra.2 : ℝ) * (v : ℝ)) / (ra.1 : ℝ))) * (kap : ℂ) * V_F M β) *
            ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S (7 * M) β) *
            ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))) -
      ((((M + 1 : ℕ) : ℝ) * kap * ((W : ℝ) / (W.totient : ℝ)) * ((VGood D n).card : ℝ) : ℝ) : ℂ)‖ ≤
      ((W : ℝ) ^ 3 * |kap| * ((7 * M : ℕ) : ℝ)) / (2 * (Q : ℝ)) := by
  intro W kap
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  -- Rewrite sum over `idxM0 D Q` as double sum over `r ∈ W.divisors` and `a ∈ (Icc 1 r).filter (Coprime · r)`
  have hsum_idx : ∀ f : ℕ × ℕ → ℂ, (∑ ra ∈ idxM0 D Q, f ra) =
      ∑ r ∈ W.divisors, ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r), f (r, a) := by
    intro f
    have hbij : (∑ ra ∈ idxM0 D Q, f ra) =
        ∑ ra ∈ W.divisors.sigma (fun r => (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r)), f (ra.1, ra.2) := by
      refine Finset.sum_bij (fun ra _ => ⟨ra.1, ra.2⟩) ?_ ?_ ?_ ?_
      · intro ra hra
        have h1 := mem_filter.mp hra
        have h2 := mem_majorIdx_iff.mp h1.1
        exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨h1.2, by omega⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨h2.2.2.1, h2.2.2.2.1⟩, h2.2.2.2.2⟩⟩
      · intro x _ y _ h
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨r, a⟩ hra
        have hs := mem_sigma.mp hra
        have hr_dvd := (Nat.mem_divisors.mp hs.1).1
        have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd hW_pos
        have hr_leW : r ≤ W := Nat.le_of_dvd hW_pos hr_dvd
        have ha_f := mem_filter.mp hs.2
        have haI := mem_Icc.mp ha_f.1
        exact ⟨(r, a), mem_filter.mpr ⟨mem_majorIdx_iff.mpr ⟨hr_pos, hr_leW.trans hWQ, haI.1, haI.2, ha_f.2⟩, hr_dvd⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_sigma]
  rw [hsum_idx]
  -- Pull out constant factors from each β integral
  have hpull : ∀ r ∈ W.divisors, ∀ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
      (∫ β in Set.Icc (-((Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ)))) ((Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ))),
        ((∑ v ∈ VSet D, ee (((a : ℝ) * (v : ℝ)) / (r : ℝ))) * (kap : ℂ) * V_F M β) *
          ((((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * V_S (7 * M) β) *
          ee (-((2 * n : ℕ) : ℝ) * ((a : ℝ) / (r : ℝ) + β))) =
      (kap : ℂ) * (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
        (∑ v ∈ VSet D, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ))) *
        (∫ β in Set.Icc (-((Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ)))) ((Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ))),
          V_F M β * V_S (7 * M) β * ee (-((2 * n : ℕ) : ℝ) * β)) := by
    intro r _ a _
    have hfun : (fun β : ℝ => ((∑ v ∈ VSet D, ee (((a : ℝ) * (v : ℝ)) / (r : ℝ))) * (kap : ℂ) * V_F M β) *
          ((((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * V_S (7 * M) β) *
          ee (-((2 * n : ℕ) : ℝ) * ((a : ℝ) / (r : ℝ) + β))) =
        fun β : ℝ => ((kap : ℂ) * (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
          (∑ v ∈ VSet D, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ)))) *
          (V_F M β * V_S (7 * M) β * ee (-((2 * n : ℕ) : ℝ) * β)) := by
      funext β
      have hee_split : ee (-((2 * n : ℕ) : ℝ) * ((a : ℝ) / (r : ℝ) + β)) =
          ee (-((2 * n : ℕ) : ℝ) * ((a : ℝ) / (r : ℝ))) * ee (-((2 * n : ℕ) : ℝ) * β) := by
        rw [← ee_add]; congr 1; ring
      have hv_shift : (∑ v ∈ VSet D, ee (((a : ℝ) * (v : ℝ)) / (r : ℝ))) *
            ee (-((2 * n : ℕ) : ℝ) * ((a : ℝ) / (r : ℝ))) =
          ∑ v ∈ VSet D, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← ee_add]; congr 1; push_cast; ring
      rw [hee_split]
      calc ((∑ v ∈ VSet D, ee (((a : ℝ) * (v : ℝ)) / (r : ℝ))) * (kap : ℂ) * V_F M β) *
              ((((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * V_S (7 * M) β) *
              (ee (-((2 * n : ℕ) : ℝ) * ((a : ℝ) / (r : ℝ))) * ee (-((2 * n : ℕ) : ℝ) * β))
          = ((kap : ℂ) * (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
              ((∑ v ∈ VSet D, ee (((a : ℝ) * (v : ℝ)) / (r : ℝ))) * ee (-((2 * n : ℕ) : ℝ) * ((a : ℝ) / (r : ℝ))))) *
              (V_F M β * V_S (7 * M) β * ee (-((2 * n : ℕ) : ℝ) * β)) := by ring
        _ = _ := by rw [hv_shift]
    rw [hfun, integral_const_mul]
  have hmain_id : ((((M + 1 : ℕ) : ℝ) * kap * ((W : ℝ) / (W.totient : ℝ)) * ((VGood D n).card : ℝ) : ℝ) : ℂ) =
      ∑ r ∈ W.divisors, ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
        (kap : ℂ) * (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
          (∑ v ∈ VSet D, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ))) * ((M + 1 : ℕ) : ℂ) := by
    have hram := ramanujan_VSet_sum D n
    have hre : ((((M + 1 : ℕ) : ℝ) * kap * ((W : ℝ) / (W.totient : ℝ)) * ((VGood D n).card : ℝ) : ℝ) : ℂ) =
        ((M + 1 : ℕ) : ℂ) * (kap : ℂ) * (((W : ℝ) / (W.totient : ℝ) * ((VGood D n).card : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hre, ← hram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun a ha => hpull r hr a ha,
      hmain_id, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hper_r : ∀ r ∈ W.divisors,
      ‖(∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
          (kap : ℂ) * (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
            (∑ v ∈ VSet D, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ))) *
            (∫ β in Set.Icc (-((Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ)))) ((Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ))),
              V_F M β * V_S (7 * M) β * ee (-((2 * n : ℕ) : ℝ) * β))) -
        (∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
          (kap : ℂ) * (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
            (∑ v ∈ VSet D, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ))) * ((M + 1 : ℕ) : ℂ))‖ ≤
        ((W : ℝ) ^ 2 * |kap| * ((7 * M : ℕ) : ℝ)) / (2 * (Q : ℝ)) := by
    intro r hr
    have hr_dvd := (Nat.mem_divisors.mp hr).1
    have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd hW_pos
    have hr_leW : r ≤ W := Nat.le_of_dvd hW_pos hr_dvd
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_a : ∀ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
        ‖(kap : ℂ) * (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
            (∑ v ∈ VSet D, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ))) *
            (∫ β in Set.Icc (-((Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ)))) ((Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ))),
              V_F M β * V_S (7 * M) β * ee (-((2 * n : ℕ) : ℝ) * β)) -
          (kap : ℂ) * (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
            (∑ v ∈ VSet D, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ))) * ((M + 1 : ℕ) : ℂ)‖ ≤
          (|kap| / (r.totient : ℝ)) * (W : ℝ) * ((r : ℝ) * ((7 * M : ℕ) : ℝ) / (2 * (Q : ℝ))) := by
      intro a _
      have hrt_pos : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr_pos
      rw [← mul_sub, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hrt_pos]
      have hmu : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
      have hV : ‖∑ v ∈ VSet D, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ))‖ ≤ (W : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        simp only [norm_ee, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast VSet_card_le D
      have hsing := singular_integral_approx hM1 hQ hr_pos (majorArc_halfwidth_le_half hQ hQN hr_pos) hn1 hn2
      have h1 : |kap| * (|(ArithmeticFunction.moebius r : ℝ)| / (r.totient : ℝ)) ≤ |kap| / (r.totient : ℝ) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg kap) hmu) (Nat.cast_nonneg _)
      have h2 := mul_le_mul h1 hV (norm_nonneg _) (div_nonneg (abs_nonneg kap) (Nat.cast_nonneg _))
      exact mul_le_mul h2 hsing (norm_nonneg _) (mul_nonneg (div_nonneg (abs_nonneg kap) (Nat.cast_nonneg _)) (Nat.cast_nonneg W))
    refine (Finset.sum_le_sum hper_a).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_tot : (((Finset.Icc 1 r).filter (fun a => Nat.Coprime a r)).card : ℝ) = (r.totient : ℝ) := by
      have h1 : ((Finset.Icc 1 r).filter (fun a => Nat.Coprime a r)).card = r.totient := by
        rw [Nat.totient_eq_card_coprime]
        refine Finset.card_bij (fun a _ => a % r) ?_ ?_ ?_
        · intro a ha
          have hf := mem_filter.mp ha
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hr_pos), ?_⟩
          rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq a r).gcd_eq]
          exact hf.2.gcd_eq_one
        · intro a1 ha1 a2 ha2 heq
          have h1 := mem_Icc.mp (mem_filter.mp ha1).1
          have h2 := mem_Icc.mp (mem_filter.mp ha2).1
          by_cases hr1 : r = 1
          · omega
          · have hlt1 : a1 < r := by
              by_contra hge; have heq1 : a1 = r := by omega
              subst heq1; have hc := (mem_filter.mp ha1).2; simp at hc; omega
            have hlt2 : a2 < r := by
              by_contra hge; have heq2 : a2 = r := by omega
              subst heq2; have hc := (mem_filter.mp ha2).2; simp at hc; omega
            rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
        · intro b hb
          have hf := mem_filter.mp hb
          have hb_lt := mem_range.mp hf.1
          by_cases hb0 : b = 0
          · subst hb0; have hc := hf.2; simp at hc; subst hc
            exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩, by simp⟩
          · exact ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hf.2.symm⟩, Nat.mod_eq_of_lt hb_lt⟩
      exact_mod_cast h1
    rw [hcard_tot]
    have hrt_ne : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
    have hcan : (r.totient : ℝ) * (|kap| / (r.totient : ℝ) * (W : ℝ) * ((r : ℝ) * ((7 * M : ℕ) : ℝ) / (2 * (Q : ℝ)))) =
        ((W : ℝ) * (r : ℝ) * |kap| * ((7 * M : ℕ) : ℝ)) / (2 * (Q : ℝ)) := by
      field_simp [hrt_ne]
    rw [hcan]
    have hrW_R : (r : ℝ) ≤ (W : ℝ) := by exact_mod_cast hr_leW
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsq : (W : ℝ) * (r : ℝ) ≤ (W : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hrW_R (Nat.cast_nonneg W)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (abs_nonneg kap)) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hper_r).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hdiv_card : (W.divisors.card : ℝ) ≤ (W : ℝ) := by
    have hsub : W.divisors ⊆ Finset.Icc 1 W := fun d hd =>
      mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hW_pos, Nat.le_of_dvd hW_pos (Nat.dvd_of_mem_divisors hd)⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hnn : 0 ≤ ((W : ℝ) ^ 2 * |kap| * ((7 * M : ℕ) : ℝ)) / (2 * (Q : ℝ)) := by positivity
  refine (mul_le_mul_of_nonneg_right hdiv_card hnn).trans_eq ?_; ring

set_option maxHeartbeats 800000 in
lemma M1_main_L2_bound {D M Q K : ℕ} {C_coeff : ℝ}
    (hK : 1 ≤ K) (hD10 : 10 ≤ D) (hDK : 100 * (K * K + 1) ≤ D)
    (hM2 : 2 ≤ M) (hQ : 1 ≤ Q) (hQN : 2 * Q * Q < 7 * M) (hC_nn : 0 ≤ C_coeff)
    (cF : ℕ × ℕ → ℂ)
    (hcF : ∀ ra ∈ idxM1 D Q,
      ‖cF ra‖ ≤ C_coeff * (∏ p ∈ (ra.1 / Nat.gcd ra.1 (TZPS.primorial D)).primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2))) :
    (∑ n ∈ Finset.Ico (2 * M) (4 * M),
      ‖∑ ra ∈ idxM1 D Q,
        ∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * ((7 * M : ℕ) : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * ((7 * M : ℕ) : ℝ))),
          (cF ra * V_F M β) * ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S (7 * M) β) *
            ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))‖ ^ 2) ≤
      400 * (M : ℝ) ^ 3 * C_coeff ^ 2 * ((TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ)) *
        (3000 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2) := by
  classical
  set N := 7 * M
  set W := TZPS.primorial D
  set Δ : ℝ := (Q : ℝ) / (N : ℝ)
  let piece : (ℕ × ℕ) → ℝ → ℂ := fun ra α =>
    Set.indicator (majorArc N Q ra.1 ra.2)
      (fun α => (cF ra * V_F M (α - (ra.2 : ℝ) / (ra.1 : ℝ))) *
        ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N (α - (ra.2 : ℝ) / (ra.1 : ℝ)))) α
  let gM1 : ℝ → ℂ := fun α => ∑ ra ∈ idxM1 D Q, piece ra α
  have hpiece_int : ∀ ra ∈ idxM1 D Q, IntegrableOn (piece ra) (Set.Ioc Δ (Δ + 1)) volume := fun ra _ => by
    have hcont : Continuous (fun α : ℝ => (cF ra * V_F M (α - (ra.2 : ℝ) / (ra.1 : ℝ))) *
        ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N (α - (ra.2 : ℝ) / (ra.1 : ℝ)))) :=
      (continuous_const.mul ((V_F_continuous M).comp (continuous_id.sub continuous_const))).mul
        (continuous_const.mul ((V_S_continuous N).comp (continuous_id.sub continuous_const)))
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Icc
  have hgM1_int : IntegrableOn gM1 (Set.Ioc Δ (Δ + 1)) volume :=
    integrable_finsetSum _ fun ra hra => hpiece_int ra hra
  have hdisj_M1 : Set.PairwiseDisjoint (idxM1 D Q : Set (ℕ × ℕ)) (fun ra => majorArc N Q ra.1 ra.2) :=
    (majorArc_pairwiseDisjoint hQ hQN).subset (Finset.filter_subset _ _)
  have hnorm_sq_eq : ∀ α : ℝ, ‖gM1 α‖ ^ 2 = ∑ ra ∈ idxM1 D Q, ‖piece ra α‖ ^ 2 := fun α => by
    dsimp only [gM1]
    by_cases hex : ∃ ra ∈ idxM1 D Q, α ∈ majorArc N Q ra.1 ra.2
    · obtain ⟨ra0, hra0, hmem0⟩ := hex
      have hzero : ∀ ra ∈ idxM1 D Q, ra ≠ ra0 → piece ra α = 0 := fun ra hra hne => by
        have hnm : α ∉ majorArc N Q ra.1 ra.2 :=
          Set.disjoint_left.mp (hdisj_M1 hra0 hra hne.symm) hmem0
        exact Set.indicator_of_notMem hnm _
      rw [Finset.sum_eq_single ra0 (fun ra hra hne => hzero ra hra hne) (fun h => absurd hra0 h),
          Finset.sum_eq_single ra0 (fun ra hra hne => by rw [hzero ra hra hne, norm_zero, zero_pow two_ne_zero])
            (fun h => absurd hra0 h)]
    · push Not at hex
      have hzero : ∀ ra ∈ idxM1 D Q, piece ra α = 0 := fun ra hra => Set.indicator_of_notMem (hex ra hra) _
      rw [Finset.sum_eq_zero hzero, norm_zero, zero_pow two_ne_zero]
      symm; exact Finset.sum_eq_zero fun ra hra => by rw [hzero ra hra, norm_zero, zero_pow two_ne_zero]
  have hpiece_sq_int : ∀ ra ∈ idxM1 D Q, IntegrableOn (fun α => ‖piece ra α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume := fun ra _ => by
    have hrew : (fun α => ‖piece ra α‖ ^ 2) =
        Set.indicator (majorArc N Q ra.1 ra.2) (fun α =>
          ‖(cF ra * V_F M (α - (ra.2 : ℝ) / (ra.1 : ℝ))) *
            ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N (α - (ra.2 : ℝ) / (ra.1 : ℝ)))‖ ^ 2) := by
      funext α; dsimp only [piece]
      by_cases h : α ∈ majorArc N Q ra.1 ra.2 <;> simp [h]
    rw [hrew]
    have hcont : Continuous (fun α : ℝ =>
        ‖(cF ra * V_F M (α - (ra.2 : ℝ) / (ra.1 : ℝ))) *
          ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N (α - (ra.2 : ℝ) / (ra.1 : ℝ)))‖ ^ 2) :=
      (((continuous_const.mul ((V_F_continuous M).comp (continuous_id.sub continuous_const))).mul
        (continuous_const.mul ((V_S_continuous N).comp (continuous_id.sub continuous_const)))).norm).pow 2
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Icc
  have hgM1_sq_int : IntegrableOn (fun α => ‖gM1 α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume := by
    have hfun : (fun α => ‖gM1 α‖ ^ 2) = fun α => ∑ ra ∈ idxM1 D Q, ‖piece ra α‖ ^ 2 := funext hnorm_sq_eq
    rw [hfun]; exact integrable_finsetSum _ fun ra hra => hpiece_sq_int ra hra
  -- Relate the Fourier coefficient of `gM1` at `2*n` to the shifted `M1` integral sum
  have hcoeff_eq : ∀ n : ℕ,
      (∑ ra ∈ idxM1 D Q,
        ∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
          (cF ra * V_F M β) * ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N β) *
            ee (-((2 * n : ℕ) : ℝ) * ((ra.2 : ℝ) / (ra.1 : ℝ) + β))) =
      ∫ α in Set.Ioc Δ (Δ + 1), gM1 α * ee (-((2 * n : ℕ) : ℝ) * α) := by
    intro n
    have hfun : (fun α : ℝ => gM1 α * ee (-((2 * n : ℕ) : ℝ) * α)) =
        fun α : ℝ => ∑ ra ∈ idxM1 D Q, piece ra α * ee (-((2 * n : ℕ) : ℝ) * α) := by
      funext α; dsimp only [gM1]; rw [Finset.sum_mul]
    rw [hfun, integral_finsetSum _ fun ra hra => by
      refine Integrable.mono' (hpiece_int ra hra).norm
        ((hpiece_int ra hra).aestronglyMeasurable.mul
          (ee_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with α _
      rw [norm_mul, norm_ee, mul_one]]
    refine Finset.sum_congr rfl fun ra hra => ?_
    have hsub : majorArc N Q ra.1 ra.2 ⊆ Set.Ioc Δ (Δ + 1) := by
      have h := majorArc_subset_Ioc hQ hQN (Finset.filter_subset _ _ hra)
      rwa [add_comm (1 : ℝ)] at h
    have hind_mul : (fun α : ℝ => piece ra α * ee (-((2 * n : ℕ) : ℝ) * α)) =
        Set.indicator (majorArc N Q ra.1 ra.2)
          (fun α => (cF ra * V_F M (α - (ra.2 : ℝ) / (ra.1 : ℝ))) *
            ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N (α - (ra.2 : ℝ) / (ra.1 : ℝ))) *
            ee (-((2 * n : ℕ) : ℝ) * α)) := by
      funext α; dsimp only [piece]
      by_cases h : α ∈ majorArc N Q ra.1 ra.2 <;> simp [h]
    have hm_arc : MeasurableSet (majorArc N Q ra.1 ra.2) := measurableSet_Icc
    rw [hind_mul, setIntegral_indicator hm_arc,
        Set.inter_eq_right.mpr hsub, integral_majorArc_shift N Q ra.1 ra.2]
    refine setIntegral_congr_fun measurableSet_Icc fun β _ => ?_
    simp only [add_sub_cancel_left]
  -- Apply Bessel on `Icc 1 (8 * M)` and pass from `n ∈ Ico (2*M) (4*M)` to `2*n ∈ Icc 1 (8*M)`
  have hbes := bessel_Ioc_shift Δ (8 * M) hgM1_int hgM1_sq_int
  have hinj_2n : Set.InjOn (fun n => 2 * n) ((Finset.Ico (2 * M) (4 * M)) : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by norm_num) h
  have hsub_2n : (Finset.Ico (2 * M) (4 * M)).image (fun n => 2 * n) ⊆ Finset.Icc 1 (8 * M) := by
    intro k hk; obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    have hnI := mem_Ico.mp hn; exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_bes : (∑ n ∈ Finset.Ico (2 * M) (4 * M),
        ‖∫ α in Set.Ioc Δ (Δ + 1), gM1 α * ee (-((2 * n : ℕ) : ℝ) * α)‖ ^ 2) ≤
      ∫ α in Set.Ioc Δ (Δ + 1), ‖gM1 α‖ ^ 2 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_2n
      (f := fun k : ℕ => ‖∫ α in Set.Ioc Δ (Δ + 1), gM1 α * ee (-(k : ℝ) * α)‖ ^ 2)
      (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_image hinj_2n] at h1
    exact h1.trans hbes
  rw [Finset.sum_congr rfl fun n _ => by rw [hcoeff_eq n]]
  refine hsum_bes.trans ?_
  -- Evaluate `∫ ‖gM1 α‖ ^ 2 = ∑ ra ∈ idxM1 D Q, ∫_{majorArc} ‖...‖^2`
  have hint_gM1 : (∫ α in Set.Ioc Δ (Δ + 1), ‖gM1 α‖ ^ 2) ≤
      400 * (M : ℝ) ^ 3 * ∑ ra ∈ idxM1 D Q, (‖cF ra‖ ^ 2 / ((ra.1.totient : ℝ) ^ 2)) := by
    have hfun : (fun α => ‖gM1 α‖ ^ 2) = fun α => ∑ ra ∈ idxM1 D Q, ‖piece ra α‖ ^ 2 := funext hnorm_sq_eq
    rw [hfun, integral_finsetSum _ fun ra hra => hpiece_sq_int ra hra, Finset.mul_sum]
    refine Finset.sum_le_sum fun ra hra => ?_
    have hsub : majorArc N Q ra.1 ra.2 ⊆ Set.Ioc Δ (Δ + 1) := by
      have h := majorArc_subset_Ioc hQ hQN (Finset.filter_subset _ _ hra)
      rwa [add_comm (1 : ℝ)] at h
    have hrew : (fun α => ‖piece ra α‖ ^ 2) =
        Set.indicator (majorArc N Q ra.1 ra.2) (fun α =>
          ‖(cF ra * V_F M (α - (ra.2 : ℝ) / (ra.1 : ℝ))) *
            ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) * V_S N (α - (ra.2 : ℝ) / (ra.1 : ℝ)))‖ ^ 2) := by
      funext α; dsimp only [piece]
      by_cases h : α ∈ majorArc N Q ra.1 ra.2 <;> simp [h]
    have hm_arc : MeasurableSet (majorArc N Q ra.1 ra.2) := measurableSet_Icc
    rw [hrew, setIntegral_indicator hm_arc,
        Set.inter_eq_right.mpr hsub, integral_majorArc_shift_real N Q ra.1 ra.2]
    have hsimp : (fun β : ℝ =>
          ‖(cF ra * V_F M ((ra.2 : ℝ) / (ra.1 : ℝ) + β - (ra.2 : ℝ) / (ra.1 : ℝ))) *
            ((((ArithmeticFunction.moebius ra.1 : ℝ) / (ra.1.totient : ℝ) : ℝ) : ℂ) *
              V_S N ((ra.2 : ℝ) / (ra.1 : ℝ) + β - (ra.2 : ℝ) / (ra.1 : ℝ)))‖ ^ 2) =
        fun β : ℝ => (‖cF ra‖ ^ 2 * ((ArithmeticFunction.moebius ra.1 : ℝ) ^ 2 / (ra.1.totient : ℝ) ^ 2)) *
          (‖V_F M β‖ ^ 2 * ‖V_S N β‖ ^ 2) := by
      funext β
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      ring
    rw [hsimp, integral_const_mul]
    have hr1 : 1 ≤ ra.1 := (mem_majorIdx_iff.mp (mem_filter.mp hra).1).1
    have hδ_le : (Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)) ≤ 1 / 2 := majorArc_halfwidth_le_half hQ hQN hr1
    have hsub_half : Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))) ⊆
        Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := Set.Icc_subset_Icc (by linarith) hδ_le
    have hcont_g : Continuous (fun β : ℝ => ‖V_F M β‖ ^ 2 * ‖V_S N β‖ ^ 2) :=
      ((V_F_continuous M).norm.pow 2).mul ((V_S_continuous N).norm.pow 2)
    have hint_le : (∫ β in Set.Icc (-((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ)))) ((Q : ℝ) / ((ra.1 : ℝ) * (N : ℝ))),
          ‖V_F M β‖ ^ 2 * ‖V_S N β‖ ^ 2) ≤ 400 * (M : ℝ) ^ 3 :=
      (setIntegral_mono_set hcont_g.integrableOn_Icc (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.Eventually.of_forall hsub_half)).trans (integral_VF_VS_sq_le hM2)
    have hmu_sq : (ArithmeticFunction.moebius ra.1 : ℝ) ^ 2 ≤ 1 := by
      have h1 : |(ArithmeticFunction.moebius ra.1 : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := ra.1)
      nlinarith [sq_abs (ArithmeticFunction.moebius ra.1 : ℝ), abs_nonneg (ArithmeticFunction.moebius ra.1 : ℝ)]
    have hcoef_le : ‖cF ra‖ ^ 2 * ((ArithmeticFunction.moebius ra.1 : ℝ) ^ 2 / (ra.1.totient : ℝ) ^ 2) ≤
        ‖cF ra‖ ^ 2 / (ra.1.totient : ℝ) ^ 2 := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖cF ra‖]) (sq_nonneg _)
    have hprod_le := mul_le_mul hcoef_le hint_le
      (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity) (by positivity)
    linarith [show ‖cF ra‖ ^ 2 / (ra.1.totient : ℝ) ^ 2 * (400 * (M : ℝ) ^ 3) =
      400 * (M : ℝ) ^ 3 * (‖cF ra‖ ^ 2 / (ra.1.totient : ℝ) ^ 2) by ring]
  refine hint_gM1.trans ?_
  -- Sum `‖cF ra‖^2 / φ(r)^2` over `ra ∈ idxM1 D Q`
  have hsum_M1 : (∑ ra ∈ idxM1 D Q, ‖cF ra‖ ^ 2 / ((ra.1.totient : ℝ) ^ 2)) ≤
      C_coeff ^ 2 * ((W : ℝ) / (W.totient : ℝ)) * (3000 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2) := by
    have hstep1 : (∑ ra ∈ idxM1 D Q, ‖cF ra‖ ^ 2 / ((ra.1.totient : ℝ) ^ 2)) ≤
        C_coeff ^ 2 * ∑ ra ∈ idxM1 D Q,
          (∏ p ∈ (ra.1 / Nat.gcd ra.1 W).primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2 / ((ra.1.totient : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ra hra => ?_
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hcF ra hra) 2
      rw [mul_pow] at hsq
      refine (div_le_div_of_nonneg_right hsq (sq_nonneg _)).trans_eq ?_; ring
    refine hstep1.trans ?_
    set R1 := (Finset.Icc 1 Q).filter (fun r => Squarefree r ∧ ¬ r ∣ W)
    have hfib : (∑ ra ∈ idxM1 D Q,
          (∏ p ∈ (ra.1 / Nat.gcd ra.1 W).primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2 / ((ra.1.totient : ℝ) ^ 2)) =
        ∑ r ∈ R1, (1 / (r.totient : ℝ)) *
          (∏ p ∈ (r / Nat.gcd r W).primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2 := by
      have hbij : (∑ ra ∈ idxM1 D Q,
            (∏ p ∈ (ra.1 / Nat.gcd ra.1 W).primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2 / ((ra.1.totient : ℝ) ^ 2)) =
          ∑ r ∈ R1, ∑ _a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
            (∏ p ∈ (r / Nat.gcd r W).primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2 / ((r.totient : ℝ) ^ 2) := by
        rw [← Finset.sum_sigma (s := R1)
          (t := fun r => (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r))
          (f := fun ra : Σ _r : ℕ, ℕ => (∏ p ∈ (ra.1 / Nat.gcd ra.1 W).primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2 / ((ra.1.totient : ℝ) ^ 2))]
        refine Finset.sum_bij (fun ra _ => ⟨ra.1, ra.2⟩) ?_ ?_ ?_ ?_
        · intro ra hra
          have hf := mem_filter.mp hra
          have hm := mem_majorIdx_iff.mp hf.1
          exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm.1, hm.2.1⟩, hf.2⟩,
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hm.2.2.1, hm.2.2.2.1⟩, hm.2.2.2.2⟩⟩
        · intro x _ y _ h
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
        · intro ⟨r, a⟩ hra
          have hs := mem_sigma.mp hra
          have hr_f := mem_filter.mp hs.1; have hrI := mem_Icc.mp hr_f.1
          have ha_f := mem_filter.mp hs.2; have haI := mem_Icc.mp ha_f.1
          exact ⟨(r, a), mem_filter.mpr ⟨mem_majorIdx_iff.mpr ⟨hrI.1, hrI.2, haI.1, haI.2, ha_f.2⟩, hr_f.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hbij]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (mem_Icc.mp (mem_filter.mp hr).1).1
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_tot : (((Finset.Icc 1 r).filter (fun a => Nat.Coprime a r)).card : ℝ) = (r.totient : ℝ) := by
        have h1 : ((Finset.Icc 1 r).filter (fun a => Nat.Coprime a r)).card = r.totient := by
          rw [Nat.totient_eq_card_coprime]
          refine Finset.card_bij (fun a _ => a % r) ?_ ?_ ?_
          · intro a ha
            have hf := mem_filter.mp ha
            refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hr1), ?_⟩
            rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq a r).gcd_eq]
            exact hf.2.gcd_eq_one
          · intro a1 ha1 a2 ha2 heq
            have h1 := mem_Icc.mp (mem_filter.mp ha1).1
            have h2 := mem_Icc.mp (mem_filter.mp ha2).1
            by_cases hr_eq1 : r = 1
            · omega
            · have hlt1 : a1 < r := by
                by_contra hge; have heq1 : a1 = r := by omega
                subst heq1; have hc := (mem_filter.mp ha1).2; simp at hc; omega
              have hlt2 : a2 < r := by
                by_contra hge; have heq2 : a2 = r := by omega
                subst heq2; have hc := (mem_filter.mp ha2).2; simp at hc; omega
              rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
          · intro b hb
            have hf := mem_filter.mp hb; have hb_lt := mem_range.mp hf.1
            by_cases hb0 : b = 0
            · subst hb0; have hc := hf.2; simp at hc; subst hc
              exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩, by simp⟩
            · exact ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hf.2.symm⟩, Nat.mod_eq_of_lt hb_lt⟩
        exact_mod_cast h1
      rw [hcard_tot]
      have hrt_ne : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr1).ne'
      field_simp [hrt_ne]
    rw [hfib]
    -- Map `r ∈ R1` injectively to `(Nat.gcd r W, r / Nat.gcd r W) ∈ W.divisors ×ˢ S_perp`
    set S_perp := (Finset.Icc 2 Q).filter (fun q => Squarefree q ∧ Nat.Coprime q W)
    let enc : ℕ → ℕ × ℕ := fun r => (Nat.gcd r W, r / Nat.gcd r W)
    have hmaps : R1.image enc ⊆ W.divisors ×ˢ S_perp := by
      intro pq hpq
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hpq
      have hr' := mem_filter.mp hr
      have hrI := mem_Icc.mp hr'.1
      have hsq := hr'.2.1
      have hnd := hr'.2.2
      have hmul : Nat.gcd r W * (r / Nat.gcd r W) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r W)
      have hsq_mul : Squarefree (Nat.gcd r W * (r / Nat.gcd r W)) := hmul.symm ▸ hsq
      obtain ⟨hcop_io, _, hsq_p⟩ := Nat.squarefree_mul_iff.mp hsq_mul
      have hcop_pW : Nat.Coprime (r / Nat.gcd r W) W := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        set p := (Nat.gcd (r / Nat.gcd r W) W).minFac
        have hpp := Nat.minFac_prime hne
        have hp_p : p ∣ r / Nat.gcd r W := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
        have hp_W : p ∣ W := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
        have hp_r : p ∣ r := hp_p.trans ⟨Nat.gcd r W, by rw [mul_comm, hmul]⟩
        exact hpp.not_dvd_one (hcop_io.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_gcd hp_r hp_W) hp_p)
      have hp_ge2 : 2 ≤ r / Nat.gcd r W := by
        have hpos : 1 ≤ r / Nat.gcd r W := Nat.pos_of_ne_zero hsq_p.ne_zero
        by_contra hlt
        have h1 : r / Nat.gcd r W = 1 := by omega
        rw [h1, mul_one] at hmul
        exact hnd (hmul ▸ Nat.gcd_dvd_right r W)
      have hp_leQ : r / Nat.gcd r W ≤ Q := (Nat.div_le_self r _).trans hrI.2
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r W, (TZPS.primorial_pos D).ne'⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_ge2, hp_leQ⟩, hsq_p, hcop_pW⟩⟩
    have hinj : Set.InjOn enc (R1 : Set ℕ) := fun r1 _ r2 _ heq => by
      have h1 : Nat.gcd r1 W = Nat.gcd r2 W := congrArg Prod.fst heq
      have h2 : r1 / Nat.gcd r1 W = r2 / Nat.gcd r2 W := congrArg Prod.snd heq
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left r1 W), ← Nat.mul_div_cancel' (Nat.gcd_dvd_left r2 W), h2, h1]
    have hrew_sum : (∑ r ∈ R1, (1 / (r.totient : ℝ)) *
          (∏ p ∈ (r / Nat.gcd r W).primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2) =
        ∑ r ∈ R1, ((1 / ((enc r).1.totient : ℝ)) *
          ((1 / ((enc r).2.totient : ℝ)) * (∏ p ∈ (enc r).2.primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsq := (mem_filter.mp hr).2.1
      have hmul : (enc r).1 * (enc r).2 = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r W)
      have hcop := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
      have htot : r.totient = (enc r).1.totient * (enc r).2.totient := by
        conv_lhs => rw [← hmul]
        exact Nat.totient_mul hcop
      rw [htot]; push_cast; ring
    rw [hrew_sum, ← Finset.sum_image hinj (f := fun pq : ℕ × ℕ =>
      (1 / (pq.1.totient : ℝ)) * ((1 / (pq.2.totient : ℝ)) * (∏ p ∈ pq.2.primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2))]
    have hle_prod := Finset.sum_le_sum_of_subset_of_nonneg hmaps
      (f := fun pq : ℕ × ℕ =>
        (1 / (pq.1.totient : ℝ)) * ((1 / (pq.2.totient : ℝ)) * (∏ p ∈ pq.2.primeFactors, 19 * (K : ℝ) / ((p : ℝ) - 2)) ^ 2))
      (fun pq _ _ => mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
        (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (sq_nonneg _)))
    rw [Finset.sum_product] at hle_prod
    dsimp only at hle_prod
    rw [← Finset.sum_mul_sum, sum_divisors_inv_totient_primorial D] at hle_prod
    have htail := sum_sqf_coprime_euler_tail (Q := Q) hK hD10 hDK
    have hcomb := hle_prod.trans (mul_le_mul_of_nonneg_left htail (div_nonneg (Nat.cast_nonneg W) (Nat.cast_nonneg _)))
    have hm := mul_le_mul_of_nonneg_left hcomb (sq_nonneg C_coeff)
    linarith [show C_coeff ^ 2 * ((W : ℝ) / (W.totient : ℝ) * (3000 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2)) =
      C_coeff ^ 2 * ((W : ℝ) / (W.totient : ℝ)) * (3000 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2) by ring]
  have hm := mul_le_mul_of_nonneg_left hsum_M1 (by positivity : 0 ≤ 400 * (M : ℝ) ^ 3)
  linarith [show 400 * (M : ℝ) ^ 3 * (C_coeff ^ 2 * ((W : ℝ) / (W.totient : ℝ)) * (3000 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2)) =
    400 * (M : ℝ) ^ 3 * C_coeff ^ 2 * ((W : ℝ) / (W.totient : ℝ)) * (3000 * (K : ℝ) ^ 2 / ((D : ℝ) - 3) ^ 2) by ring]

lemma Minor_L2_bound {D R M Q : ℕ} {S_max : ℝ}
    (hM1 : 1 ≤ M) (hS_nn : 0 ≤ S_max)
    (hS : ∀ α ∈ minorSet (7 * M) Q, ‖S_theta (7 * M) α‖ ≤ S_max) :
    (∑ n ∈ Finset.Ico (2 * M) (4 * M),
      ‖∫ α in minorSet (7 * M) Q,
        F_wSigned D R M α * S_theta (7 * M) α * ee (-((2 * n : ℕ) : ℝ) * α)‖ ^ 2) ≤
      S_max ^ 2 * ∑ m ∈ Finset.Icc M (2 * M), (wSigned D R M m) ^ 2 := by
  set N := 7 * M
  set Δ : ℝ := (Q : ℝ) / (N : ℝ)
  let gMin : ℝ → ℂ := Set.indicator (minorSet N Q) (fun α => F_wSigned D R M α * S_theta N α)
  have hcont_FS : Continuous (fun α => F_wSigned D R M α * S_theta N α) :=
    (F_wSigned_continuous D R M).mul (S_theta_continuous N)
  have hgMin_int : IntegrableOn gMin (Set.Ioc Δ (Δ + 1)) volume :=
    (hcont_FS.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (measurableSet_minorSet N Q)
  have hgMin_sq_int : IntegrableOn (fun α => ‖gMin α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume := by
    have hrew : (fun α => ‖gMin α‖ ^ 2) = Set.indicator (minorSet N Q) (fun α => ‖F_wSigned D R M α * S_theta N α‖ ^ 2) := by
      funext α; dsimp only [gMin]; by_cases h : α ∈ minorSet N Q <;> simp [h]
    rw [hrew]
    exact ((hcont_FS.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (measurableSet_minorSet N Q)
  have hcoeff : ∀ n : ℕ,
      (∫ α in minorSet N Q, F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)) =
      ∫ α in Set.Ioc Δ (Δ + 1), gMin α * ee (-((2 * n : ℕ) : ℝ) * α) := fun n => by
    have hrew : (fun α => gMin α * ee (-((2 * n : ℕ) : ℝ) * α)) =
        Set.indicator (minorSet N Q) (fun α => F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)) := by
      funext α; dsimp only [gMin]; by_cases h : α ∈ minorSet N Q <;> simp [h]
    have hmin_sub : minorSet N Q ⊆ Set.Ioc Δ (Δ + 1) := by
      have h : minorSet N Q ⊆ Set.Ioc ((Q : ℝ) / (N : ℝ)) (1 + (Q : ℝ) / (N : ℝ)) := Set.sdiff_subset
      rwa [add_comm (1 : ℝ)] at h
    rw [hrew, setIntegral_indicator (measurableSet_minorSet N Q),
        Set.inter_eq_right.mpr hmin_sub]
  have hbes := bessel_Ioc_shift Δ (8 * M) hgMin_int hgMin_sq_int
  have hinj_2n : Set.InjOn (fun n => 2 * n) ((Finset.Ico (2 * M) (4 * M)) : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by norm_num) h
  have hsub_2n : (Finset.Ico (2 * M) (4 * M)).image (fun n => 2 * n) ⊆ Finset.Icc 1 (8 * M) := by
    intro k hk; obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    have hnI := mem_Ico.mp hn; exact mem_Icc.mpr ⟨by omega, by omega⟩
  have h1 : (∑ n ∈ Finset.Ico (2 * M) (4 * M),
        ‖∫ α in minorSet N Q, F_wSigned D R M α * S_theta N α * ee (-((2 * n : ℕ) : ℝ) * α)‖ ^ 2) ≤
      ∫ α in Set.Ioc Δ (Δ + 1), ‖gMin α‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun n _ => by rw [hcoeff n]]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_2n
      (f := fun k : ℕ => ‖∫ α in Set.Ioc Δ (Δ + 1), gMin α * ee (-(k : ℝ) * α)‖ ^ 2)
      (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_image hinj_2n] at hle
    exact hle.trans hbes
  refine h1.trans ?_
  have hF2_int : IntegrableOn (fun α => S_max ^ 2 * ‖F_wSigned D R M α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume :=
    (((F_wSigned_continuous D R M).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _
  have hle_int : (∫ α in Set.Ioc Δ (Δ + 1), ‖gMin α‖ ^ 2) ≤
      ∫ α in Set.Ioc Δ (Δ + 1), S_max ^ 2 * ‖F_wSigned D R M α‖ ^ 2 := by
    refine setIntegral_mono_on hgMin_sq_int hF2_int measurableSet_Ioc fun α _ => ?_
    dsimp only [gMin]
    by_cases h : α ∈ minorSet N Q
    · rw [Set.indicator_of_mem h, norm_mul, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hS α h) 2) (sq_nonneg _)
    · rw [Set.indicator_of_notMem h, norm_zero, zero_pow two_ne_zero]; positivity
  refine hle_int.trans ?_
  rw [integral_const_mul]
  have hpar := parseval_Icc_shift Δ M (2 * M) (fun m => (wSigned D R M m : ℂ))
  have hF_eq : (fun α => ‖F_wSigned D R M α‖ ^ 2) =
      fun α => ‖∑ m ∈ Finset.Icc M (2 * M), (wSigned D R M m : ℂ) * ee ((m : ℝ) * α)‖ ^ 2 := by
    funext α; unfold F_wSigned F_wSignedOf wSigned; rfl
  rw [hF_eq, hpar]
  have hsq : (∑ m ∈ Finset.Icc M (2 * M), ‖(wSigned D R M m : ℂ)‖ ^ 2) =
      ∑ m ∈ Finset.Icc M (2 * M), (wSigned D R M m) ^ 2 :=
    Finset.sum_congr rfl fun m _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsq]

end AkenoGap
