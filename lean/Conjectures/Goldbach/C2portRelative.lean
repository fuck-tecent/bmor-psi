import Mathlib

theorem Conjectures.Goldbach.C2portRelative : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    let B := fun (n : ℕ) (h : Polynomial K) (J : Polynomial K → Prop) (f g : Polynomial K → ℝ) => ∑ᶠ P : Polynomial K, if M n P ∧ J P then f P * g (P+h) else 0
    let L := fun F : Polynomial K => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ F=P^a then (P.natDegree : ℝ) else 0
    let T := fun (n : ℕ) (h : Polynomial K) => (Set.ncard {P : Polynomial K | M n P ∧ Irreducible P ∧ Irreducible (P+h)} : ℝ)
    ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ h : Polynomial K, h ≠ 0 → h.degree < n → ∀ s : ℝ, c ≤ s → dist (B n h (IsCoprime h) L L / (q^n*s)) ((n:ℝ)^2*T n h / (q^n*s)) < ε) := by
  intro K _ _ _ q M B L T
  classical
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hq2 : (2:ℝ) ≤ q := by
    show (2:ℝ) ≤ (Fintype.card K : ℝ)
    exact_mod_cast hq1
  have hinj : ∀ j : ℕ, Function.Injective
      (fun g : {g : Polynomial K // g.Monic ∧ g.natDegree = j} => fun i : Fin j => g.1.coeff i) := by
    intro j g1 g2 h
    apply Subtype.ext
    ext n
    rcases lt_trichotomy n j with hn | hn | hn
    · exact congrFun h ⟨n, hn⟩
    · subst hn
      have e1 := g1.2.1.coeff_natDegree
      have e2 := g2.2.1.coeff_natDegree
      rw [g1.2.2] at e1
      rw [g2.2.2] at e2
      rw [e1, e2]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [g1.2.2]; exact hn),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [g2.2.2]; exact hn)]
  have hmon : ∀ j : ℕ, Nat.card {g : Polynomial K // g.Monic ∧ g.natDegree = j} ≤ Fintype.card K ^ j := by
    intro j
    have := Nat.card_le_card_of_injective _ (hinj j)
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := K), Nat.card_eq_fintype_card (α := Fin j),
      Fintype.card_fin] at this
    exact this
  have hfin : ∀ j : ℕ, ({g : Polynomial K | g.Monic ∧ g.natDegree = j} : Set (Polynomial K)).Finite := by
    intro j
    exact Set.finite_coe_iff.mp (Finite.of_injective _ (hinj j))
  have hLuniq : ∀ (R Q1 Q2 : Polynomial K) (a1 a2 : ℕ), Q1.Monic → Irreducible Q1 → Q2.Monic →
      Irreducible Q2 → 0 < a1 → 0 < a2 → R = Q1 ^ a1 → R = Q2 ^ a2 → Q1 = Q2 := by
    intro R Q1 Q2 a1 a2 hm1 hi1 hm2 hi2 ha1 ha2 e1 e2
    have hd : Q1 ∣ Q2 ^ a2 := by
      rw [← e2, e1]
      exact dvd_pow_self Q1 ha1.ne'
    have hd2 : Q1 ∣ Q2 := hi1.prime.dvd_of_dvd_pow hd
    exact Polynomial.eq_of_monic_of_associated hm1 hm2 (hi1.associated_of_dvd hi2 hd2)
  have hLval : ∀ R : Polynomial K, (L R = 0 ∧ ¬ ∃ Q : Polynomial K, Q.Monic ∧ Irreducible Q ∧ ∃ a : ℕ, 0 < a ∧ R = Q ^ a) ∨
      ∃ Q : Polynomial K, Q.Monic ∧ Irreducible Q ∧ (∃ a : ℕ, 0 < a ∧ R = Q ^ a) ∧ L R = (Q.natDegree : ℝ) := by
    intro R
    by_cases hex : ∃ Q : Polynomial K, Q.Monic ∧ Irreducible Q ∧ ∃ a : ℕ, 0 < a ∧ R = Q ^ a
    · obtain ⟨Q, hm, hi, a, ha, e⟩ := hex
      right
      refine ⟨Q, hm, hi, ⟨a, ha, e⟩, ?_⟩
      simp only [L]
      rw [finsum_eq_single _ Q]
      · rw [if_pos ⟨hm, hi, a, ha, e⟩]
      · intro Q' hQ'
        rw [if_neg]
        rintro ⟨hm', hi', a', ha', e'⟩
        exact hQ' (hLuniq R Q' Q a' a hm' hi' hm hi ha' ha e' e)
    · left
      refine ⟨?_, hex⟩
      simp only [L]
      have hz : ∀ P : Polynomial K, (if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ R = P ^ a then (P.natDegree : ℝ) else 0) = 0 :=
        fun P => if_neg (fun hP => hex ⟨P, hP⟩)
      simp only [hz, finsum_zero]
  have hLle : ∀ (k : ℕ) (R : Polynomial K), R.Monic → R.natDegree = k → 0 ≤ L R ∧ L R ≤ k := by
    intro k R hm hk
    rcases hLval R with ⟨h0, _⟩ | ⟨Q, hQm, hQi, ⟨a, ha, e⟩, hv⟩
    · rw [h0]
      exact ⟨le_refl _, Nat.cast_nonneg _⟩
    · rw [hv]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have hdeg : R.natDegree = a * Q.natDegree := by rw [e, Polynomial.natDegree_pow]
      have : Q.natDegree ≤ k := by
        rw [← hk, hdeg]
        exact Nat.le_mul_of_pos_left _ ha
      exact_mod_cast this
  have hLirr : ∀ R : Polynomial K, R.Monic → Irreducible R → L R = R.natDegree := by
    intro R hm hi
    rcases hLval R with ⟨_, hne⟩ | ⟨Q, hQm, hQi, ⟨a, ha, e⟩, hv⟩
    · exact absurd ⟨R, hm, hi, 1, one_pos, (pow_one R).symm⟩ hne
    · rw [hv, hLuniq R Q R a 1 hQm hQi hm hi ha one_pos e (pow_one R).symm]
  have hcore : ∀ (k : ℕ) (s : Finset (Polynomial K)), (∀ P ∈ s, P.Monic ∧ P.natDegree = k) →
      ∑ P ∈ s, |L P - (if Irreducible P then (k:ℝ) else 0)| ≤ (k:ℝ) * (Real.sqrt q) ^ k := by
    intro k s hs
    have hQfin : ({Q : Polynomial K | Q.Monic ∧ Q.natDegree ≤ k / 2} : Set (Polynomial K)).Finite := by
      apply Set.Finite.subset (Set.Finite.biUnion (Set.finite_le_nat (k / 2)) (fun j _ => hfin j))
      intro Q hQ
      exact Set.mem_biUnion (x := Q.natDegree) hQ.2 ⟨hQ.1, rfl⟩
    let Bd := hQfin.toFinset.image (fun Q => Q ^ (k / Q.natDegree))
    have hpt : ∀ P ∈ s, |L P - (if Irreducible P then (k:ℝ) else 0)| ≤ if P ∈ Bd then (k:ℝ) / 2 else 0 := by
      intro P hP
      obtain ⟨hPm, hPk⟩ := hs P hP
      by_cases hirr : Irreducible P
      · rw [hLirr P hPm hirr, hPk, if_pos hirr, sub_self, abs_zero]
        split_ifs <;> positivity
      · rw [if_neg hirr, sub_zero]
        rcases hLval P with ⟨h0, _⟩ | ⟨Q, hQm, hQi, ⟨a, ha, e⟩, hv⟩
        · rw [h0, abs_zero]
          split_ifs <;> positivity
        · have hdeg : k = a * Q.natDegree := by rw [← hPk, e, Polynomial.natDegree_pow]
          have ha2 : 2 ≤ a := by
            by_contra hlt
            have ha1 : a = 1 := by omega
            rw [ha1, pow_one] at e
            exact hirr (by rw [e]; exact hQi)
          have hQpos : 0 < Q.natDegree :=
            Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hQi)
          have hkdiv : k / Q.natDegree = a := by
            rw [hdeg]
            exact Nat.mul_div_cancel a hQpos
          have h2 : 2 * Q.natDegree ≤ k := by
            rw [hdeg]
            exact Nat.mul_le_mul_right _ ha2
          have hQm' : Q.natDegree ≤ k / 2 := by omega
          have hmem : P ∈ Bd := Finset.mem_image.mpr ⟨Q, hQfin.mem_toFinset.mpr ⟨hQm, hQm'⟩, by
            show Q ^ (k / Q.natDegree) = P
            rw [hkdiv, e]⟩
          rw [if_pos hmem, hv, abs_of_nonneg (Nat.cast_nonneg _)]
          have h2' : (2:ℝ) * Q.natDegree ≤ k := by exact_mod_cast h2
          linarith
    have hsum1 : ∑ P ∈ s, |L P - (if Irreducible P then (k:ℝ) else 0)| ≤ (Bd.card : ℝ) * ((k:ℝ) / 2) := by
      calc ∑ P ∈ s, |L P - (if Irreducible P then (k:ℝ) else 0)|
          ≤ ∑ P ∈ s, (if P ∈ Bd then (k:ℝ) / 2 else 0) := Finset.sum_le_sum hpt
        _ = ∑ P ∈ s ∩ Bd, (k:ℝ) / 2 := Finset.sum_ite_mem s Bd _
        _ = ((s ∩ Bd).card : ℝ) * ((k:ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Bd.card : ℝ) * ((k:ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hQcard : hQfin.toFinset.card ≤ ∑ j ∈ Finset.range (k / 2 + 1), Fintype.card K ^ j := by
      calc hQfin.toFinset.card ≤ ((Finset.range (k / 2 + 1)).biUnion (fun j => (hfin j).toFinset)).card := by
            apply Finset.card_le_card
            intro Q hQ
            simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hQ
            rw [Finset.mem_biUnion]
            exact ⟨Q.natDegree, Finset.mem_range.mpr (by omega), (hfin _).mem_toFinset.mpr ⟨hQ.1, rfl⟩⟩
        _ ≤ ∑ j ∈ Finset.range (k / 2 + 1), (hfin j).toFinset.card := Finset.card_biUnion_le
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro j _
            rw [← Set.ncard_eq_toFinset_card _ (hfin j), ← Nat.card_coe_set_eq]
            exact hmon j
    have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), Fintype.card K ^ j) + 1 ≤ 2 * Fintype.card K ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        nlinarith [Nat.zero_le (Fintype.card K ^ m)]
    have hBdn : Bd.card ≤ 2 * Fintype.card K ^ (k / 2) :=
      le_trans Finset.card_image_le (le_trans hQcard (le_trans (Nat.le_succ _) (hgeom (k / 2))))
    have hBd : (Bd.card : ℝ) ≤ 2 * q ^ (k / 2) := by
      show (Bd.card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ (k / 2)
      exact_mod_cast hBdn
    have hsq : q ^ (k / 2) ≤ (Real.sqrt q) ^ k := by
      have h1 : (1:ℝ) ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith)
      calc q ^ (k / 2) = (Real.sqrt q) ^ (2 * (k / 2)) := by
            rw [pow_mul, Real.sq_sqrt (by linarith)]
        _ ≤ (Real.sqrt q) ^ k := pow_le_pow_right₀ h1 (Nat.mul_div_le k 2)
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    calc _ ≤ (Bd.card : ℝ) * ((k:ℝ) / 2) := hsum1
      _ ≤ (2 * q ^ (k / 2)) * ((k:ℝ) / 2) := mul_le_mul_of_nonneg_right hBd (by positivity)
      _ = (k:ℝ) * q ^ (k / 2) := by ring
      _ ≤ (k:ℝ) * (Real.sqrt q) ^ k := mul_le_mul_of_nonneg_left hsq hk0
  have hBconv : ∀ (k : ℕ) (h : Polynomial K) (J : Polynomial K → Prop) (f g : Polynomial K → ℝ),
      B k h J f g = ∑ P ∈ (hfin k).toFinset, (if J P then f P * g (P + h) else 0) := by
    intro k h J f g
    simp only [B]
    rw [finsum_eq_sum_of_support_subset _ (s := (hfin k).toFinset) ?_]
    · apply Finset.sum_congr rfl
      intro P hP
      have hMP : P.Monic ∧ P.natDegree = k := (hfin k).mem_toFinset.mp hP
      by_cases hJ : J P
      · rw [if_pos ⟨hMP, hJ⟩, if_pos hJ]
      · rw [if_neg (fun hc => hJ hc.2), if_neg hJ]
    · intro P hP
      rw [Set.Finite.coe_toFinset]
      by_contra hc
      exact hP (if_neg (fun hc2 => hc hc2.1))
  have hmask : ∀ (n : ℕ) (h : Polynomial K), 0 < n → h.degree < n → ∀ J : Polynomial K → Prop,
      (∀ P, M n P → Irreducible P → J P) → |B n h J L L - (n:ℝ) ^ 2 * T n h| ≤ 2 * ((n:ℝ) ^ 2 * (Real.sqrt q) ^ n) := by
    intro n h hn hdeg J hJirr
    have hshiftM : ∀ P : Polynomial K, P.Monic ∧ P.natDegree = n → (P + h).Monic ∧ (P + h).natDegree = n := by
      intro P hP
      have hlt : h.degree < P.degree := by
        rw [Polynomial.degree_eq_natDegree hP.1.ne_zero, hP.2]
        exact hdeg
      exact ⟨hP.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hP.2]⟩
    have hset : {P : Polynomial K | M n P ∧ Irreducible P ∧ Irreducible (P + h)} =
        ↑((hfin n).toFinset.filter (fun P => Irreducible P ∧ Irreducible (P + h))) := by
      ext P
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hfin n).mem_toFinset.mpr h1, h2, h3⟩)
      · intro hP
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hP)
        exact ⟨(hfin n).mem_toFinset.mp h1, h2, h3⟩
    have hT : (n:ℝ) ^ 2 * T n h = ∑ P ∈ (hfin n).toFinset,
        (if Irreducible P ∧ Irreducible (P + h) then (n:ℝ) ^ 2 else 0) := by
      show (n:ℝ) ^ 2 * ((Set.ncard {P : Polynomial K | M n P ∧ Irreducible P ∧ Irreducible (P + h)} : ℕ) : ℝ) = _
      rw [hset, Set.ncard_coe_finset, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [hBconv, hT, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hc1 := hcore n (hfin n).toFinset (fun P hP => (hfin n).mem_toFinset.mp hP)
    have hc2 := hcore n ((hfin n).toFinset.image (fun P => P + h)) (fun R hR => by
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hR
      exact hshiftM P ((hfin n).mem_toFinset.mp hP))
    rw [Finset.sum_image (fun P1 _ P2 _ e => add_right_cancel e)] at hc2
    calc _ ≤ ∑ P ∈ (hfin n).toFinset, ((n:ℝ) * |L P - (if Irreducible P then (n:ℝ) else 0)| +
          (n:ℝ) * |L (P + h) - (if Irreducible (P + h) then (n:ℝ) else 0)|) := by
          apply Finset.sum_le_sum
          intro P hP
          have hMP : P.Monic ∧ P.natDegree = n := (hfin n).mem_toFinset.mp hP
          have hM2 := hshiftM P hMP
          have hf2 := hLle n (P + h) hM2.1 hM2.2
          have hf' : |L (P + h)| ≤ n := by rw [abs_of_nonneg hf2.1]; exact hf2.2
          have hU : |(if Irreducible P then (n:ℝ) else 0)| ≤ n := by
            split_ifs
            · rw [abs_of_nonneg (Nat.cast_nonneg _)]
            · rw [abs_zero]; positivity
          have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg n
          by_cases hJ : J P
          · have hX : (if Irreducible P ∧ Irreducible (P + h) then (n:ℝ) ^ 2 else 0) =
                (if Irreducible P then (n:ℝ) else 0) * (if Irreducible (P + h) then (n:ℝ) else 0) := by
              by_cases h1 : Irreducible P <;> by_cases h2 : Irreducible (P + h) <;> simp [h1, h2, sq]
            rw [if_pos hJ, hX]
            have e : L P * L (P + h) - (if Irreducible P then (n:ℝ) else 0) * (if Irreducible (P + h) then (n:ℝ) else 0)
                = (L P - (if Irreducible P then (n:ℝ) else 0)) * L (P + h) +
                  (if Irreducible P then (n:ℝ) else 0) * (L (P + h) - (if Irreducible (P + h) then (n:ℝ) else 0)) := by ring
            rw [e]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have i1 : |L P - (if Irreducible P then (n:ℝ) else 0)| * |L (P + h)| ≤ (n:ℝ) * |L P - (if Irreducible P then (n:ℝ) else 0)| := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right hf' (abs_nonneg _)
            have i2 : |(if Irreducible P then (n:ℝ) else 0)| * |L (P + h) - (if Irreducible (P + h) then (n:ℝ) else 0)| ≤ (n:ℝ) * |L (P + h) - (if Irreducible (P + h) then (n:ℝ) else 0)| :=
              mul_le_mul_of_nonneg_right hU (abs_nonneg _)
            linarith
          · have hnirr : ¬ Irreducible P := fun hi => hJ (hJirr P hMP hi)
            rw [if_neg hJ, if_neg (fun hc => hnirr hc.1), sub_zero, abs_zero]
            positivity
      _ = (n:ℝ) * ∑ P ∈ (hfin n).toFinset, |L P - (if Irreducible P then (n:ℝ) else 0)| +
          (n:ℝ) * ∑ P ∈ (hfin n).toFinset, |L (P + h) - (if Irreducible (P + h) then (n:ℝ) else 0)| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (n:ℝ) * ((n:ℝ) * (Real.sqrt q) ^ n) + (n:ℝ) * ((n:ℝ) * (Real.sqrt q) ^ n) := by
          have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg n
          have j1 := mul_le_mul_of_nonneg_left hc1 hnn
          have j2 := mul_le_mul_of_nonneg_left hc2 hnn
          linarith
      _ = 2 * ((n:ℝ) ^ 2 * (Real.sqrt q) ^ n) := by ring
  intro c ε hc hε
  have hr : 1 < Real.sqrt q := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  have hev := ht.eventually (gt_mem_nhds (show (0:ℝ) < c * ε / 2 by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 1, ?_⟩
  intro n hn h hh0 hdeg s hs
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 0 < n := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn)
  have hb := hmask n h hn1 hdeg (IsCoprime h) (fun P hP hirr => by
    have hnd : h.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt hh0).mpr hdeg
    apply IsCoprime.symm
    rw [hirr.coprime_iff_not_dvd]
    intro hdvd
    have := Polynomial.natDegree_le_of_dvd hdvd hh0
    have h2 : P.natDegree = n := hP.2
    omega)
  have hNn := hN n hnN
  have hrpos : 0 < (Real.sqrt q) ^ n := pow_pos (lt_trans one_pos hr) n
  have hNn' : (n:ℝ) ^ 2 < c * ε / 2 * (Real.sqrt q) ^ n := by
    rw [div_lt_iff₀ hrpos] at hNn
    exact hNn
  have hr2 : q ^ n = (Real.sqrt q) ^ n * (Real.sqrt q) ^ n := by
    rw [← mul_pow, Real.mul_self_sqrt (by linarith)]
  have hspos : 0 < s := lt_of_lt_of_le hc hs
  have hqn : 0 < q ^ n * s := by positivity
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hqn, div_lt_iff₀ hqn]
  calc _ ≤ 2 * ((n:ℝ) ^ 2 * (Real.sqrt q) ^ n) := hb
    _ < 2 * ((c * ε / 2 * (Real.sqrt q) ^ n) * (Real.sqrt q) ^ n) := by
        have := mul_lt_mul_of_pos_right hNn' hrpos
        linarith
    _ = ε * (c * ((Real.sqrt q) ^ n * (Real.sqrt q) ^ n)) := by ring
    _ ≤ ε * (s * ((Real.sqrt q) ^ n * (Real.sqrt q) ^ n)) := by gcongr
    _ = ε * (q ^ n * s) := by rw [hr2]; ring
