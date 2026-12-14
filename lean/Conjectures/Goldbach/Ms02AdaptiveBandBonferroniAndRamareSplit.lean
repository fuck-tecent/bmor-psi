import Mathlib

private lemma ms02_alt_choose_sum (k r : ℕ) :
    (Finset.range (r + 1)).sum (fun j => (-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) =
      if k = 0 then 1 else (-1 : ℝ) ^ r * (Nat.choose (k - 1) r : ℝ) := by
  induction r with
  | zero =>
    by_cases hk : k = 0 <;> simp [hk]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.choose_succ_succ, Nat.cast_add]
      ring

private lemma ms02_bonferroni_indicator_le (k m : ℕ) :
    (if k = 0 then (1 : ℝ) else 0) ≤
      (Finset.Icc 0 (2 * m)).sum (fun j => (-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) := by
  have hIcc : Finset.Icc 0 (2 * m) = Finset.range (2 * m + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]
    omega
  rw [hIcc, ms02_alt_choose_sum]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, pow_mul]
    norm_num

private lemma ms02_powerset_filter_le_eq_biUnion {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) :
    s.powerset.filter (fun J => J.card ≤ r) =
      (Finset.Icc 0 r).biUnion (fun j => s.powersetCard j) := by
  ext J
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_powersetCard, zero_le, true_and]
  constructor
  · rintro ⟨hJ, hcard⟩
    exact ⟨J.card, hcard, hJ, rfl⟩
  · rintro ⟨j, hj, hJ, rfl⟩
    exact ⟨hJ, hj⟩

private lemma ms02_powerset_filter_gt_eq_biUnion {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) :
    s.powerset.filter (fun J => ¬ J.card ≤ r) =
      (Finset.Ioc r s.card).biUnion (fun j => s.powersetCard j) := by
  ext J
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ioc,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨hJ, hcard⟩
    exact ⟨J.card, ⟨by omega, Finset.card_le_card hJ⟩, hJ, rfl⟩
  · rintro ⟨j, ⟨hj, _⟩, hJ, rfl⟩
    exact ⟨hJ, by omega⟩

private lemma ms02_pairwiseDisjoint_powersetCard {α : Type*} [DecidableEq α]
    (s : Finset α) (T : Set ℕ) :
    T.PairwiseDisjoint (fun j => s.powersetCard j) := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro J hJi hJj
  rw [Finset.mem_powersetCard] at hJi hJj
  exact hij (hJi.2.symm.trans hJj.2)

private lemma ms02_sum_powerset_filter_le_neg_one_pow {α : Type*} [DecidableEq α]
    (H : Finset α) (r : ℕ) :
    (H.powerset.filter (fun J => J.card ≤ r)).sum (fun J => (-1 : ℝ) ^ J.card) =
      (Finset.Icc 0 r).sum (fun j => (-1 : ℝ) ^ j * (Nat.choose H.card j : ℝ)) := by
  rw [ms02_powerset_filter_le_eq_biUnion,
    Finset.sum_biUnion (ms02_pairwiseDisjoint_powersetCard H _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : (H.powersetCard j).sum (fun J => (-1 : ℝ) ^ J.card) =
      (H.powersetCard j).sum (fun _ => (-1 : ℝ) ^ j) := by
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [(Finset.mem_powersetCard.mp hJ).2]
  rw [hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]

private lemma ms02_card_powerset_filter_le {α : Type*} [DecidableEq α]
    (P : Finset α) (r : ℕ) :
    ((P.powerset.filter (fun J => J.card ≤ r)).card : ℝ) =
      (Finset.Icc 0 r).sum (fun j => (Nat.choose P.card j : ℝ)) := by
  rw [ms02_powerset_filter_le_eq_biUnion,
    Finset.card_biUnion (ms02_pairwiseDisjoint_powersetCard P _), Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_powersetCard]

private lemma ms02_prod_dvd_iff_forall_dvd (J : Finset ℕ) (hJ : ∀ p ∈ J, p.Prime) (n : ℕ) :
    J.prod id ∣ n ↔ ∀ p ∈ J, p ∣ n := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haP : a.Prime := hJ a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hJ p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (s.prod id) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP (hsP p hp)).mpr hne
    rw [Finset.prod_insert ha, id_eq]
    constructor
    · intro h p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact dvd_trans (dvd_mul_right p _) h
      · exact (ih hsP).mp (dvd_trans (dvd_mul_left _ a) h) p hp'
    · intro h
      have ha_dvd : a ∣ n := h a (Finset.mem_insert_self a s)
      have hs_dvd : s.prod id ∣ n := (ih hsP).mpr fun p hp => h p (Finset.mem_insert_of_mem hp)
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma ms02_prod_pos_of_prime (J : Finset ℕ) (hJ : ∀ p ∈ J, p.Prime) :
    0 < J.prod id :=
  Finset.prod_pos fun p hp => (hJ p hp).pos

private lemma ms02_card_Ioc_zero_filter_dvd (N d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc 0 N).filter (fun n => d ∣ n)).card = N / d := by
  have heq : (Finset.Ioc 0 N).filter (fun n => d ∣ n) =
      (Finset.Ioc 0 (N / d)).image (fun k => d * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp at hn0
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hnN)
    · rintro ⟨k, ⟨hk0, hkN⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd hk0, ?_⟩, dvd_mul_right d k⟩
      exact le_trans (Nat.mul_le_mul_left d hkN) (Nat.mul_div_le N d)
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Ioc,
    Nat.sub_zero]

private lemma ms02_card_Ioc_filter_dvd_sub_le (Z d : ℕ) (hd : 0 < d) :
    |(((Finset.Ioc Z (2 * Z)).filter (fun n => d ∣ n)).card : ℝ) - (Z : ℝ) / (d : ℝ)| ≤ 1 := by
  have hunion : Finset.Ioc 0 (2 * Z) = Finset.Ioc 0 Z ∪ Finset.Ioc Z (2 * Z) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ioc 0 Z) (Finset.Ioc Z (2 * Z)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  have hcard_eq :
      ((Finset.Ioc 0 Z).filter (fun n => d ∣ n)).card +
        ((Finset.Ioc Z (2 * Z)).filter (fun n => d ∣ n)).card =
      ((Finset.Ioc 0 (2 * Z)).filter (fun n => d ∣ n)).card := by
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  rw [ms02_card_Ioc_zero_filter_dvd Z d hd, ms02_card_Ioc_zero_filter_dvd (2 * Z) d hd] at hcard_eq
  have hcardR : (((Finset.Ioc Z (2 * Z)).filter (fun n => d ∣ n)).card : ℝ) =
      (((2 * Z) / d : ℕ) : ℝ) - ((Z / d : ℕ) : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hcard_eq
    push_cast at this
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmod1 : (d : ℝ) * ((Z / d : ℕ) : ℝ) + ((Z % d : ℕ) : ℝ) = (Z : ℝ) := by
    exact_mod_cast Nat.div_add_mod Z d
  have hmod2 : (d : ℝ) * (((2 * Z) / d : ℕ) : ℝ) + (((2 * Z) % d : ℕ) : ℝ) = 2 * (Z : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) (Nat.div_add_mod (2 * Z) d)
    push_cast at this
    linarith
  have hm1_nonneg : (0 : ℝ) ≤ ((Z % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm1_lt : ((Z % d : ℕ) : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt Z hd)
  have hm2_nonneg : (0 : ℝ) ≤ (((2 * Z) % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm2_lt : (((2 * Z) % d : ℕ) : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt (2 * Z) hd)
  rw [hcardR, abs_le]
  have hmul_le : (d : ℝ) * ((((2 * Z) / d : ℕ) : ℝ) - ((Z / d : ℕ) : ℝ)) - (Z : ℝ) ≤ (d : ℝ) := by
    linarith
  have hmul_ge : -(d : ℝ) ≤ (d : ℝ) * ((((2 * Z) / d : ℕ) : ℝ) - ((Z / d : ℕ) : ℝ)) - (Z : ℝ) := by
    linarith
  constructor
  · have : -(d : ℝ) ≤ (d : ℝ) * ((((2 * Z) / d : ℕ) : ℝ) - ((Z / d : ℕ) : ℝ) - (Z : ℝ) / (d : ℝ)) := by
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      calc -(d : ℝ) ≤ (d : ℝ) * ((((2 * Z) / d : ℕ) : ℝ) - ((Z / d : ℕ) : ℝ)) - (Z : ℝ) := hmul_ge
        _ = (d : ℝ) * ((((2 * Z) / d : ℕ) : ℝ) - ((Z / d : ℕ) : ℝ) - (Z : ℝ) / (d : ℝ)) := by
            field_simp [hd_ne]
    nlinarith
  · have : (d : ℝ) * ((((2 * Z) / d : ℕ) : ℝ) - ((Z / d : ℕ) : ℝ) - (Z : ℝ) / (d : ℝ)) ≤ (d : ℝ) := by
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      calc (d : ℝ) * ((((2 * Z) / d : ℕ) : ℝ) - ((Z / d : ℕ) : ℝ) - (Z : ℝ) / (d : ℝ))
          = (d : ℝ) * ((((2 * Z) / d : ℕ) : ℝ) - ((Z / d : ℕ) : ℝ)) - (Z : ℝ) := by
            field_simp [hd_ne]
        _ ≤ (d : ℝ) := hmul_le
    nlinarith

private lemma ms02_prod_one_sub_eq_sum_powerset (P : Finset ℕ) :
    P.prod (fun p => 1 - 1 / (p : ℝ)) =
      P.powerset.sum (fun J => (-1 : ℝ) ^ J.card / ((J.prod id : ℕ) : ℝ)) := by
  have h1 : P.prod (fun p => 1 - 1 / (p : ℝ)) =
      P.prod (fun p => -(1 / (p : ℝ)) + 1) := by
    refine Finset.prod_congr rfl fun p _ => by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_const_one, mul_one]
  have hneg : J.prod (fun p => -(1 / (p : ℝ))) =
      (-1 : ℝ) ^ J.card * J.prod (fun p => 1 / (p : ℝ)) := by
    have : J.prod (fun p => -(1 / (p : ℝ))) = J.prod (fun p => (-1 : ℝ) * (1 / (p : ℝ))) := by
      refine Finset.prod_congr rfl fun p _ => by ring
    rw [this, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hneg, Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
  simp only [id_eq, mul_one_div]

private lemma ms02_factorial_mul_sum_powersetCard_le {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) (hf : ∀ x ∈ P, 0 ≤ f x) (j : ℕ) :
    (Nat.factorial j : ℝ) * (P.powersetCard j).sum (fun J => J.prod f) ≤ (P.sum f) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : ((j + 1 : ℕ) : ℝ) * (P.powersetCard (j + 1)).sum (fun J => J.prod f) ≤
        (P.sum f) * (P.powersetCard j).sum (fun K => K.prod f) := by
      have hlhs : ((j + 1 : ℕ) : ℝ) * (P.powersetCard (j + 1)).sum (fun J => J.prod f) =
          ((P.powersetCard (j + 1)).sigma (fun J => J)).sum
            (fun p => f p.2 * (p.1.erase p.2).prod f) := by
        rw [Finset.mul_sum, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hcard : J.card = j + 1 := (Finset.mem_powersetCard.mp hJ).2
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun x hx => ?_
        exact (Finset.mul_prod_erase J f hx).symm
      have hbij : ((P.powersetCard (j + 1)).sigma (fun J => J)).sum
            (fun p => f p.2 * (p.1.erase p.2).prod f) =
          ((P.powersetCard j).sigma (fun K => P \ K)).sum
            (fun p => f p.2 * p.1.prod f) := by
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨J, x⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
          rcases hp with ⟨⟨hJP, hcard⟩, hxJ⟩
          refine ⟨⟨Finset.Subset.trans (Finset.erase_subset x J) hJP, ?_⟩, hJP hxJ,
            Finset.notMem_erase x J⟩
          rw [Finset.card_erase_of_mem hxJ, hcard]
          omega
        · intro ⟨J1, x1⟩ hp1 ⟨J2, x2⟩ hp2 heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨hK, rfl⟩
          simp only [Finset.mem_sigma] at hp1 hp2
          have hJ : J1 = J2 := by
            rw [← Finset.insert_erase hp1.2, ← Finset.insert_erase hp2.2, hK]
          subst hJ
          rfl
        · intro ⟨K, x⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
          rcases hp with ⟨⟨hKP, hcard⟩, hxP, hxK⟩
          refine ⟨⟨insert x K, x⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset hxP hKP, ?_⟩, Finset.mem_insert_self x K⟩
            rw [Finset.card_insert_of_notMem hxK, hcard]
          · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
            exact Finset.erase_insert hxK
        · intro ⟨J, x⟩ _
          rfl
      rw [hlhs, hbij, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun K hK => ?_
      have hKP : K ⊆ P := (Finset.mem_powersetCard.mp hK).1
      have hK_nonneg : 0 ≤ K.prod f := Finset.prod_nonneg fun y hy => hf y (hKP hy)
      calc (P \ K).sum (fun x => f x * K.prod f)
          ≤ P.sum (fun x => f x * K.prod f) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ => ?_
            exact mul_nonneg (hf x hx) hK_nonneg
        _ = (P.sum f) * K.prod f := by rw [Finset.sum_mul]
    have hS_nonneg : 0 ≤ P.sum f := Finset.sum_nonneg hf
    have hfac_nonneg : (0 : ℝ) ≤ (Nat.factorial j : ℝ) := Nat.cast_nonneg _
    calc (Nat.factorial (j + 1) : ℝ) * (P.powersetCard (j + 1)).sum (fun J => J.prod f)
        = (Nat.factorial j : ℝ) *
            (((j + 1 : ℕ) : ℝ) * (P.powersetCard (j + 1)).sum (fun J => J.prod f)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring
      _ ≤ (Nat.factorial j : ℝ) *
            ((P.sum f) * (P.powersetCard j).sum (fun K => K.prod f)) :=
          mul_le_mul_of_nonneg_left hstep hfac_nonneg
      _ = (P.sum f) *
            ((Nat.factorial j : ℝ) * (P.powersetCard j).sum (fun K => K.prod f)) := by ring
      _ ≤ (P.sum f) * (P.sum f) ^ j := mul_le_mul_of_nonneg_left ih hS_nonneg
      _ = (P.sum f) ^ (j + 1) := by rw [pow_succ']

private lemma ms02_bonferroni_part (Z m : ℕ) (P_band : Finset ℕ)
    (hP : ∀ p ∈ P_band, p.Prime) :
    let I : Finset ℕ := Finset.Ioc Z (2 * Z)
    let k_hit : ℕ → ℕ := fun n => (P_band.filter (fun p => p ∣ n)).card
    let S : ℝ := P_band.sum (fun p => 1 / (p : ℝ))
    let avoiders : Finset ℕ := I.filter (fun n => k_hit n = 0)
    (avoiders.card : ℝ) ≤
      (Z : ℝ) * (P_band.prod (fun p => 1 - 1 / (p : ℝ)) +
        (Finset.Ioc (2 * m) P_band.card).sum (fun j => S ^ j / (Nat.factorial j : ℝ))) +
      (Finset.Icc 0 (2 * m)).sum (fun j => (Nat.choose P_band.card j : ℝ)) := by
  intro I k_hit S avoiders
  have havoid_eq : (avoiders.card : ℝ) = I.sum (fun n => if k_hit n = 0 then (1 : ℝ) else 0) := by
    simp only [avoiders, Finset.sum_boole]
  have hpointwise : I.sum (fun n => if k_hit n = 0 then (1 : ℝ) else 0) ≤
      I.sum (fun n =>
        (P_band.powerset.filter (fun J => J.card ≤ 2 * m)).sum
          (fun J => if J.prod id ∣ n then (-1 : ℝ) ^ J.card else 0)) := by
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 := ms02_bonferroni_indicator_le (k_hit n) m
    have h2 := ms02_sum_powerset_filter_le_neg_one_pow (P_band.filter (fun p => p ∣ n)) (2 * m)
    have hsub : ((P_band.filter (fun p => p ∣ n)).powerset.filter (fun J => J.card ≤ 2 * m)).sum
          (fun J => (-1 : ℝ) ^ J.card) =
        (P_band.powerset.filter (fun J => J.card ≤ 2 * m)).sum
          (fun J => if J.prod id ∣ n then (-1 : ℝ) ^ J.card else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hJsub, hcard⟩
        have hJP : J ⊆ P_band := fun p hp => (Finset.mem_filter.mp (hJsub hp)).1
        have hdvd : J.prod id ∣ n := (ms02_prod_dvd_iff_forall_dvd J
          (fun p hp => hP p (hJP hp)) n).mpr fun p hp => (Finset.mem_filter.mp (hJsub hp)).2
        exact ⟨⟨hJP, hcard⟩, hdvd⟩
      · rintro ⟨⟨hJP, hcard⟩, hdvd⟩
        have hfor : ∀ p ∈ J, p ∣ n :=
          (ms02_prod_dvd_iff_forall_dvd J (fun p hp => hP p (hJP hp)) n).mp hdvd
        exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hJP hp, hfor p hp⟩, hcard⟩
    linarith
  have hswap : I.sum (fun n =>
        (P_band.powerset.filter (fun J => J.card ≤ 2 * m)).sum
          (fun J => if J.prod id ∣ n then (-1 : ℝ) ^ J.card else 0)) =
      (P_band.powerset.filter (fun J => J.card ≤ 2 * m)).sum
        (fun J => (-1 : ℝ) ^ J.card * ((I.filter (fun n => J.prod id ∣ n)).card : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have herr_bound :
      (P_band.powerset.filter (fun J => J.card ≤ 2 * m)).sum
        (fun J => (-1 : ℝ) ^ J.card * ((I.filter (fun n => J.prod id ∣ n)).card : ℝ)) ≤
      (Z : ℝ) * (P_band.powerset.filter (fun J => J.card ≤ 2 * m)).sum
          (fun J => (-1 : ℝ) ^ J.card / ((J.prod id : ℕ) : ℝ)) +
        ((P_band.powerset.filter (fun J => J.card ≤ 2 * m)).card : ℝ) := by
    have hcard_sum : ((P_band.powerset.filter (fun J => J.card ≤ 2 * m)).card : ℝ) =
        (P_band.powerset.filter (fun J => J.card ≤ 2 * m)).sum (fun _ => (1 : ℝ)) := by
      simp
    rw [hcard_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J hJ => ?_
    have hJP : J ⊆ P_band := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
    have hd_pos : 0 < J.prod id := ms02_prod_pos_of_prime J (fun p hp => hP p (hJP hp))
    have habs := ms02_card_Ioc_filter_dvd_sub_le Z (J.prod id) hd_pos
    have hsign : |(-1 : ℝ) ^ J.card *
        (((I.filter (fun n => J.prod id ∣ n)).card : ℝ) - (Z : ℝ) / ((J.prod id : ℕ) : ℝ))| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact habs
    have hle1 := (abs_le.mp hsign).2
    have hrew : (Z : ℝ) * ((-1 : ℝ) ^ J.card / ((J.prod id : ℕ) : ℝ)) =
        (-1 : ℝ) ^ J.card * ((Z : ℝ) / ((J.prod id : ℕ) : ℝ)) := by ring
    linarith
  have hmain_split :
      (P_band.powerset.filter (fun J => J.card ≤ 2 * m)).sum
          (fun J => (-1 : ℝ) ^ J.card / ((J.prod id : ℕ) : ℝ)) ≤
        P_band.prod (fun p => 1 - 1 / (p : ℝ)) +
          (Finset.Ioc (2 * m) P_band.card).sum (fun j => S ^ j / (Nat.factorial j : ℝ)) := by
    have hsum_all := Finset.sum_filter_add_sum_filter_not P_band.powerset
      (fun J => J.card ≤ 2 * m) (fun J => (-1 : ℝ) ^ J.card / ((J.prod id : ℕ) : ℝ))
    rw [← ms02_prod_one_sub_eq_sum_powerset P_band] at hsum_all
    have htail : -(P_band.powerset.filter (fun J => ¬ J.card ≤ 2 * m)).sum
          (fun J => (-1 : ℝ) ^ J.card / ((J.prod id : ℕ) : ℝ)) ≤
        (Finset.Ioc (2 * m) P_band.card).sum (fun j => S ^ j / (Nat.factorial j : ℝ)) := by
      calc -(P_band.powerset.filter (fun J => ¬ J.card ≤ 2 * m)).sum
            (fun J => (-1 : ℝ) ^ J.card / ((J.prod id : ℕ) : ℝ))
          = (P_band.powerset.filter (fun J => ¬ J.card ≤ 2 * m)).sum
              (fun J => -((-1 : ℝ) ^ J.card / ((J.prod id : ℕ) : ℝ))) := by
            rw [← Finset.sum_neg_distrib]
        _ ≤ (P_band.powerset.filter (fun J => ¬ J.card ≤ 2 * m)).sum
              (fun J => J.prod (fun p => 1 / (p : ℝ))) := by
            refine Finset.sum_le_sum fun J hJ => ?_
            have hJP : J ⊆ P_band := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
            have hd_pos : (0 : ℝ) < ((J.prod id : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (ms02_prod_pos_of_prime J (fun p hp => hP p (hJP hp)))
            have hprod : J.prod (fun p => 1 / (p : ℝ)) = 1 / ((J.prod id : ℕ) : ℝ) := by
              rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
              simp only [id_eq]
            rw [hprod]
            have hneg_le : -((-1 : ℝ) ^ J.card) ≤ 1 := by
              have : |(-1 : ℝ) ^ J.card| = 1 := by simp
              linarith [(abs_le.mp this.le).1]
            rw [← neg_div]
            exact div_le_div_of_nonneg_right hneg_le hd_pos.le
        _ = (Finset.Ioc (2 * m) P_band.card).sum
              (fun j => (P_band.powersetCard j).sum (fun J => J.prod (fun p => 1 / (p : ℝ)))) := by
            rw [ms02_powerset_filter_gt_eq_biUnion,
              Finset.sum_biUnion (ms02_pairwiseDisjoint_powersetCard P_band _)]
        _ ≤ (Finset.Ioc (2 * m) P_band.card).sum (fun j => S ^ j / (Nat.factorial j : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hfac_pos : (0 : ℝ) < (Nat.factorial j : ℝ) :=
              Nat.cast_pos.mpr (Nat.factorial_pos j)
            rw [le_div_iff₀ hfac_pos, mul_comm]
            exact ms02_factorial_mul_sum_powersetCard_le P_band (fun p => 1 / (p : ℝ))
              (fun p _ => by positivity) j
    linarith
  have hZ_nonneg : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
  calc (avoiders.card : ℝ)
      = I.sum (fun n => if k_hit n = 0 then (1 : ℝ) else 0) := havoid_eq
    _ ≤ (P_band.powerset.filter (fun J => J.card ≤ 2 * m)).sum
          (fun J => (-1 : ℝ) ^ J.card * ((I.filter (fun n => J.prod id ∣ n)).card : ℝ)) := by
        linarith
    _ ≤ (Z : ℝ) * (P_band.powerset.filter (fun J => J.card ≤ 2 * m)).sum
            (fun J => (-1 : ℝ) ^ J.card / ((J.prod id : ℕ) : ℝ)) +
          ((P_band.powerset.filter (fun J => J.card ≤ 2 * m)).card : ℝ) := herr_bound
    _ ≤ (Z : ℝ) * (P_band.prod (fun p => 1 - 1 / (p : ℝ)) +
          (Finset.Ioc (2 * m) P_band.card).sum (fun j => S ^ j / (Nat.factorial j : ℝ))) +
        (Finset.Icc 0 (2 * m)).sum (fun j => (Nat.choose P_band.card j : ℝ)) := by
        rw [ms02_card_powerset_filter_le P_band (2 * m)]
        have := mul_le_mul_of_nonneg_left hmain_split hZ_nonneg
        linarith

private lemma ms02_ramare_pointwise (P_band : Finset ℕ) (hP : ∀ p ∈ P_band, p.Prime)
    (u F : ℕ → ℂ)
    (hu_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → u (a * b) = u a * u b)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ 1 ∧ ‖F n‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    let k_hit : ℕ → ℕ := fun m => (P_band.filter (fun p => p ∣ m)).card
    let ramare : ℕ → ℂ := fun m =>
      (P_band.filter (fun p => p ∣ m)).sum
        (fun p => u p * (u (m / p) / (((1 + k_hit (m / p) : ℕ) : ℂ))))
    ‖(u n - ramare n) * F n‖ ≤
      (if k_hit n = 0 then (1 : ℝ) else 0) +
        2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ) := by
  intro k_hit ramare
  have hu_le : ‖u n‖ ≤ 1 := (hbound n hn).1
  have hF_le : ‖F n‖ ≤ 1 := (hbound n hn).2
  have hmulF : ‖(u n - ramare n) * F n‖ ≤ ‖u n - ramare n‖ := by
    rw [norm_mul]
    calc ‖u n - ramare n‖ * ‖F n‖ ≤ ‖u n - ramare n‖ * 1 :=
          mul_le_mul_of_nonneg_left hF_le (norm_nonneg _)
      _ = ‖u n - ramare n‖ := mul_one _
  have herase_sub : ∀ p ∈ P_band.filter (fun p => p ∣ n),
      (P_band.filter (fun q => q ∣ n)).erase p ⊆ P_band.filter (fun q => q ∣ n / p) := by
    intro p hp q hq
    rw [Finset.mem_erase, Finset.mem_filter] at hq
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hq.2.1, ?_⟩
    have hcop : Nat.Coprime q p := (Nat.coprime_primes (hP q hq.2.1) (hP p hp.1)).mpr hq.1
    have hq_dvd : q ∣ p * (n / p) := by
      rw [Nat.mul_div_cancel' hp.2]
      exact hq.2.2
    exact hcop.dvd_of_dvd_mul_left hq_dvd
  have hk_le : ∀ p ∈ P_band.filter (fun p => p ∣ n), k_hit n ≤ 1 + k_hit (n / p) := by
    intro p hp
    have hcard := Finset.card_le_card (herase_sub p hp)
    rw [Finset.card_erase_of_mem hp] at hcard
    change (P_band.filter (fun q => q ∣ n)).card ≤ 1 + (P_band.filter (fun q => q ∣ n / p)).card
    omega
  by_cases hk0 : k_hit n = 0
  · have hempty : P_band.filter (fun p => p ∣ n) = ∅ := Finset.card_eq_zero.mp hk0
    have hram0 : ramare n = 0 := by simp [ramare, hempty]
    simp only [hk0, ↓reduceIte]
    have hsq_nonneg : (0 : ℝ) ≤ ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ) :=
      Nat.cast_nonneg _
    calc ‖(u n - ramare n) * F n‖ ≤ ‖u n - ramare n‖ := hmulF
      _ = ‖u n‖ := by simp [hram0]
      _ ≤ 1 := hu_le
      _ ≤ 1 + 2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ) := by linarith
  · simp only [hk0, ↓reduceIte, zero_add]
    by_cases hsq0 : (P_band.filter (fun p => p ^ 2 ∣ n)).card = 0
    · have hno_sq : ∀ p ∈ P_band, ¬ p ^ 2 ∣ n := by
        intro p hp hdvd
        have hmem : p ∈ P_band.filter (fun p => p ^ 2 ∣ n) := Finset.mem_filter.mpr ⟨hp, hdvd⟩
        have hpos : 0 < (P_band.filter (fun p => p ^ 2 ∣ n)).card :=
          Finset.card_pos.mpr ⟨p, hmem⟩
        omega
      have hram_eq : ramare n = u n := by
        have hterm : ∀ p ∈ P_band.filter (fun p => p ∣ n),
            u p * (u (n / p) / (((1 + k_hit (n / p) : ℕ) : ℂ))) = u n / ((k_hit n : ℕ) : ℂ) := by
          intro p hp
          have hpP : p ∈ P_band := (Finset.mem_filter.mp hp).1
          have hpdvd : p ∣ n := (Finset.mem_filter.mp hp).2
          have hp_prime : p.Prime := hP p hpP
          have hnot_dvd : ¬ p ∣ n / p := by
            intro h
            apply hno_sq p hpP
            rw [sq]
            have h1 : p * p ∣ p * (n / p) := mul_dvd_mul_left p h
            rwa [Nat.mul_div_cancel' hpdvd] at h1
          have hcop : Nat.Coprime p (n / p) := hp_prime.coprime_iff_not_dvd.mpr hnot_dvd
          have hnp_pos : 1 ≤ n / p := by
            rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
            · have := Nat.mul_div_cancel' hpdvd
              rw [h0, mul_zero] at this
              omega
            · exact hpos
          have hu_eq : u p * u (n / p) = u n := by
            rw [← hu_mul p (n / p) hp_prime.one_lt.le hnp_pos hcop, Nat.mul_div_cancel' hpdvd]
          have hfilter_eq : P_band.filter (fun q => q ∣ n / p) =
              (P_band.filter (fun q => q ∣ n)).erase p := by
            refine Finset.Subset.antisymm ?_ (herase_sub p hp)
            intro q hq
            rw [Finset.mem_filter] at hq
            rw [Finset.mem_erase, Finset.mem_filter]
            refine ⟨?_, hq.1, dvd_trans hq.2 (Nat.div_dvd_of_dvd hpdvd)⟩
            rintro rfl
            exact hnot_dvd hq.2
          have hk_eq : 1 + k_hit (n / p) = k_hit n := by
            change 1 + (P_band.filter (fun q => q ∣ n / p)).card =
              (P_band.filter (fun q => q ∣ n)).card
            rw [hfilter_eq, Finset.card_erase_of_mem hp]
            have hpos : 0 < (P_band.filter (fun q => q ∣ n)).card := Finset.card_pos.mpr ⟨p, hp⟩
            omega
          rw [hk_eq, ← mul_div_assoc, hu_eq]
        calc ramare n = (P_band.filter (fun p => p ∣ n)).sum (fun _ => u n / ((k_hit n : ℕ) : ℂ)) :=
              Finset.sum_congr rfl hterm
          _ = ((k_hit n : ℕ) : ℂ) * (u n / ((k_hit n : ℕ) : ℂ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = u n := by
              have hkne : ((k_hit n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
              exact mul_div_cancel₀ _ hkne
      rw [hram_eq, sub_self, zero_mul, norm_zero]
      positivity
    · have hsq_ge1 : (1 : ℝ) ≤ ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ) := by
        exact_mod_cast (show 1 ≤ (P_band.filter (fun p => p ^ 2 ∣ n)).card by omega)
      have hram_le : ‖ramare n‖ ≤ 1 := by
        have hk_pos : (0 : ℝ) < (k_hit n : ℝ) := Nat.cast_pos.mpr (by omega)
        calc ‖ramare n‖
            ≤ (P_band.filter (fun p => p ∣ n)).sum
                (fun p => ‖u p * (u (n / p) / (((1 + k_hit (n / p) : ℕ) : ℂ)))‖) :=
              norm_sum_le _ _
          _ ≤ (P_band.filter (fun p => p ∣ n)).sum (fun _ => 1 / (k_hit n : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpP : p ∈ P_band := (Finset.mem_filter.mp hp).1
              have hpdvd : p ∣ n := (Finset.mem_filter.mp hp).2
              have hp1 : 1 ≤ p := (hP p hpP).one_lt.le
              have hnp1 : 1 ≤ n / p := by
                rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
                · have := Nat.mul_div_cancel' hpdvd
                  rw [h0, mul_zero] at this
                  omega
                · exact hpos
              have hup : ‖u p‖ ≤ 1 := (hbound p hp1).1
              have hunp : ‖u (n / p)‖ ≤ 1 := (hbound (n / p) hnp1).1
              have hden_le : (k_hit n : ℝ) ≤ ((1 + k_hit (n / p) : ℕ) : ℝ) :=
                Nat.cast_le.mpr (hk_le p hp)
              rw [norm_mul, norm_div, Complex.norm_natCast]
              have hdiv_le : ‖u (n / p)‖ / ((1 + k_hit (n / p) : ℕ) : ℝ) ≤ 1 / (k_hit n : ℝ) := by
                calc ‖u (n / p)‖ / ((1 + k_hit (n / p) : ℕ) : ℝ)
                    ≤ 1 / ((1 + k_hit (n / p) : ℕ) : ℝ) :=
                      div_le_div_of_nonneg_right hunp (Nat.cast_nonneg _)
                  _ ≤ 1 / (k_hit n : ℝ) :=
                      one_div_le_one_div_of_le hk_pos hden_le
              calc ‖u p‖ * (‖u (n / p)‖ / ((1 + k_hit (n / p) : ℕ) : ℝ))
                  ≤ 1 * (1 / (k_hit n : ℝ)) :=
                    mul_le_mul hup hdiv_le (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) zero_le_one
                _ = 1 / (k_hit n : ℝ) := one_mul _
          _ = (k_hit n : ℝ) * (1 / (k_hit n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := mul_one_div_cancel hk_pos.ne'
      calc ‖(u n - ramare n) * F n‖ ≤ ‖u n - ramare n‖ := hmulF
        _ ≤ ‖u n‖ + ‖ramare n‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hu_le hram_le
        _ ≤ 2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ) := by linarith

private lemma ms02_ramare_part (Z : ℕ) (P_band : Finset ℕ)
    (hZ : 1 ≤ Z) (hP : ∀ p ∈ P_band, p.Prime)
    (u F : ℕ → ℂ)
    (hu_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → u (a * b) = u a * u b)
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ 1 ∧ ‖F n‖ ≤ 1) :
    let I : Finset ℕ := Finset.Ioc Z (2 * Z)
    let k_hit : ℕ → ℕ := fun n => (P_band.filter (fun p => p ∣ n)).card
    let avoiders : Finset ℕ := I.filter (fun n => k_hit n = 0)
    let ramare : ℕ → ℂ := fun n =>
      (P_band.filter (fun p => p ∣ n)).sum
        (fun p => u p * (u (n / p) / (((1 + k_hit (n / p) : ℕ) : ℂ))))
    ‖I.sum (fun n => u n * F n) - I.sum (fun n => ramare n * F n)‖ ≤
      (avoiders.card : ℝ) +
        2 * (P_band.sum (fun p => ((I.filter (fun n => p ^ 2 ∣ n)).card : ℝ))) := by
  intro I k_hit avoiders ramare
  have hsub : I.sum (fun n => u n * F n) - I.sum (fun n => ramare n * F n) =
      I.sum (fun n => (u n - ramare n) * F n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsub]
  have hle : ‖I.sum (fun n => (u n - ramare n) * F n)‖ ≤
      I.sum (fun n =>
        (if k_hit n = 0 then (1 : ℝ) else 0) +
          2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ)) := by
    calc ‖I.sum (fun n => (u n - ramare n) * F n)‖
        ≤ I.sum (fun n => ‖(u n - ramare n) * F n‖) := norm_sum_le _ _
      _ ≤ I.sum (fun n =>
            (if k_hit n = 0 then (1 : ℝ) else 0) +
              2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := by
            have := (Finset.mem_Ioc.mp hn).1
            omega
          exact ms02_ramare_pointwise P_band hP u F hu_mul hbound n hn1
  have hrhs : I.sum (fun n =>
        (if k_hit n = 0 then (1 : ℝ) else 0) +
          2 * ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ)) =
      (avoiders.card : ℝ) +
        2 * (P_band.sum (fun p => ((I.filter (fun n => p ^ 2 ∣ n)).card : ℝ))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · simp only [avoiders, Finset.sum_boole]
    · congr 1
      have h1 : I.sum (fun n => ((P_band.filter (fun p => p ^ 2 ∣ n)).card : ℝ)) =
          I.sum (fun n => P_band.sum (fun p => if p ^ 2 ∣ n then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [Finset.sum_boole]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finset.sum_boole]
  linarith

theorem Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit : (letI := Classical.propDecidable;
∀ (Z m : ℕ) (P_band : Finset ℕ),
  1 ≤ Z → (∀ p ∈ P_band, p.Prime) →
  let I : Finset ℕ := Finset.Ioc Z (2 * Z)
  let k_hit : ℕ → ℕ := fun n => (P_band.filter (fun p => p ∣ n)).card
  let S : ℝ := P_band.sum (fun p => 1 / (p : ℝ))
  let avoiders : Finset ℕ := I.filter (fun n => k_hit n = 0)
  ((avoiders.card : ℝ) ≤
    (Z : ℝ) * (P_band.prod (fun p => 1 - 1 / (p : ℝ)) +
      (Finset.Ioc (2 * m) P_band.card).sum (fun j => S ^ j / (Nat.factorial j : ℝ))) +
    (Finset.Icc 0 (2 * m)).sum (fun j => (Nat.choose P_band.card j : ℝ))) ∧
  (∀ (u F : ℕ → ℂ),
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → u (a * b) = u a * u b) →
    (∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ 1 ∧ ‖F n‖ ≤ 1) →
    let ramare : ℕ → ℂ := fun n =>
      (P_band.filter (fun p => p ∣ n)).sum
        (fun p => u p * (u (n / p) / (((1 + k_hit (n / p) : ℕ) : ℂ))))
    ‖I.sum (fun n => u n * F n) - I.sum (fun n => ramare n * F n)‖ ≤
      (avoiders.card : ℝ) +
        2 * (P_band.sum (fun p => ((I.filter (fun n => p ^ 2 ∣ n)).card : ℝ))))) := by
  dsimp only
  intro Z m P_band hZ hP
  have h1 := ms02_bonferroni_part Z m P_band hP
  have h2 := ms02_ramare_part Z P_band hZ hP
  dsimp only at h1 h2
  constructor
  · refine le_trans (le_of_eq ?_) h1
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
    ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    refine Eq.to_iff (congrArg (fun s : Finset ℕ => s.card = 0) ?_)
    ext p
    simp only [Finset.mem_filter]
  · intro u F hu_mul hbound
    refine le_trans (le_of_eq ?_) (le_trans (h2 u F hu_mul hbound) (le_of_eq ?_))
    · apply congrArg norm
      apply congrArg (fun x => (Finset.Ioc Z (2 * Z)).sum (fun n => u n * F n) - x)
      refine Finset.sum_congr rfl fun n _ => ?_
      apply congrArg (fun x => x * F n)
      refine Finset.sum_congr (by ext p; simp only [Finset.mem_filter]) fun p _ => ?_
      apply congrArg (fun s : Finset ℕ => u p * (u (n / p) / (((1 + s.card : ℕ) : ℂ))))
      ext q
      simp only [Finset.mem_filter]
    · refine congrArg₂ (· + ·) ?_ ?_
      · apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
        ext n
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        refine Eq.to_iff (congrArg (fun s : Finset ℕ => s.card = 0) ?_)
        ext p
        simp only [Finset.mem_filter]
      · apply congrArg (fun x : ℝ => 2 * x)
        refine Finset.sum_congr rfl fun p _ => ?_
        apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
        ext n
        simp only [Finset.mem_filter]
